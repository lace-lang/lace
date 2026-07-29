//! Public CST contracts for statement-position `while` loops.
//!
//! Lace's statement words are contextual identifier tokens. The parser claims
//! `while` for a complete loop or a malformed head that only statement grammar
//! can explain, retaining a valid loop's ordinary condition and braced body
//! without reserving the spelling from declarations, calls, local uses, or
//! assignment destinations.

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_statement_scrap_reference, DeclarationSyntax, ExpressionSyntax,
    FunctionDeclarationSyntax, ModuleSyntax, ParseError, StatementSyntax,
};

#[test]
fn while_retains_its_introducer_condition_body_and_complete_extent() {
    let text = "func repeat(condition: Bool)\n\
                {\n\
                    while condition\n\
                    {\n\
                        condition\n\
                    }\n\
                }\n";
    let module = parse_module(text);
    let [StatementSyntax::While(loop_statement)] = only_function(&module).body().statements()
    else {
        panic!("repeat should contain one structured while statement");
    };

    assert_token(loop_statement.while_token(), "while");
    assert_identifier(loop_statement.condition(), "condition");
    let [StatementSyntax::Expression(body_use)] = loop_statement.body().statements() else {
        panic!("the braced body should retain its source statement");
    };
    assert_identifier(body_use.expression(), "condition");

    let while_start = text.find("while condition").unwrap();
    let condition_start = while_start + "while ".len();
    let condition_end = condition_start + "condition".len();
    let left_brace = text[condition_end..].find('{').unwrap() + condition_end;
    let right_brace = text[..text.rfind('}').unwrap()].rfind('}').unwrap();
    assert_span(
        loop_statement.while_token().span(),
        while_start,
        while_start + 5,
    );
    assert_span(
        loop_statement.condition().span(),
        condition_start,
        condition_end,
    );
    assert_span(
        loop_statement.body().left_brace().span(),
        left_brace,
        left_brace + 1,
    );
    assert_span(
        loop_statement.body().right_brace().span(),
        right_brace,
        right_brace + 1,
    );
    assert_span(loop_statement.body().span(), left_brace, right_brace + 1);
    assert_span(loop_statement.span(), while_start, right_brace + 1);
    assert_eq!(
        StatementSyntax::While(loop_statement.clone()).span(),
        loop_statement.span()
    );
}

#[test]
fn while_bodies_nest_without_absorbing_following_statements() {
    let module = parse_module(
        "func nested(outer: Bool, inner: Bool)\n\
         {\n\
             while outer { while inner {} }\n\
             outer\n\
         }\n",
    );
    let [StatementSyntax::While(outer), StatementSyntax::Expression(after)] =
        only_function(&module).body().statements()
    else {
        panic!("the outer loop and following statement should remain distinct");
    };
    let [StatementSyntax::While(inner)] = outer.body().statements() else {
        panic!("the outer body should retain its nested loop");
    };

    assert_identifier(outer.condition(), "outer");
    assert_identifier(inner.condition(), "inner");
    assert_identifier(after.expression(), "outer");
}

#[test]
fn resolved_statement_scraps_preserve_while_source_provenance() {
    let texts = [
        "func main(condition: Bool) { <<loop body>>\n}\n",
        "<<loop body>>=\nwhile condition { <<iteration>>\n}\n",
        "<<iteration>>=\ncondition\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("main should retain its statement scrap reference");
    };
    let parsed = parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the loop definition should parse as statements");
    let [StatementSyntax::While(loop_statement)] =
        parsed.definition_bodies()[0].body().statements()
    else {
        panic!("the definition should retain one while statement");
    };
    let [StatementSyntax::ScrapReference(iteration)] = loop_statement.body().statements() else {
        panic!("the loop body should retain its nested scrap reference");
    };

    assert_eq!(
        loop_statement.span().source_id(),
        lexed[1].span().source_id()
    );
    assert_eq!(
        loop_statement.while_token().span().source_id(),
        lexed[1].span().source_id()
    );
    assert_eq!(iteration.span().source_id(), lexed[1].span().source_id());
    assert_span(
        loop_statement.span(),
        texts[1].find("while").unwrap(),
        texts[1].rfind('}').unwrap() + 1,
    );
}

#[test]
fn malformed_while_definitions_retain_statement_scrap_reference_context() {
    let texts = [
        "func main() { <<loop body>>\n}\n",
        "<<loop body>>=\nwhile {}\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("main should retain its statement scrap reference");
    };
    let error = parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect_err("the malformed loop definition should fail");
    let diagnostic = error.diagnostic();

    assert_eq!(diagnostic.message(), "expected a condition after `while`");
    assert_eq!(
        diagnostic.primary().span().source_id(),
        lexed[1].span().source_id()
    );
    let [reference_label] = diagnostic.secondary_labels() else {
        panic!("the definition error should retain one reference-site label");
    };
    assert_eq!(
        reference_label.message(),
        "scrap reference `loop body` is parsed as statements here"
    );
    assert!(diagnostic.notes().iter().any(|note| {
        note.message() == "while parsing definition of statement scrap `loop body`"
    }));
}

#[test]
fn malformed_while_parts_receive_focused_diagnostics() {
    assert_parse_error(
        "func malformed() { while {} }\n",
        "while {}",
        "{",
        "expected a condition after `while`",
        "this `while` has no condition expression",
    );
    assert_parse_error(
        "func malformed() { while let value = source {} }\n",
        "while let",
        "let",
        "binding conditions are not implemented yet",
        "this initial while subset accepts an ordinary expression condition",
    );
    assert_parse_error(
        "func malformed() { while true }\n",
        "while true }",
        "}",
        "expected a block after while condition",
        "expected `{` to begin the while body",
    );
    assert_parse_error(
        "func malformed() { while true {} else {} }\n",
        "else {}",
        "else",
        "unexpected `else` without a matching `if`",
        "this `else` does not continue a preceding conditional",
    );
    assert_parse_error(
        "func malformed() { while true { = value } }\n",
        "{ = value",
        "=",
        "expected an assignment destination",
        "this `=` has no left-hand-side expression",
    );
}

#[test]
fn contextual_while_spelling_remains_an_identifier_outside_the_statement_head() {
    let module = parse_module(
        "func while(value: Bool) -> Bool\n\
         {\n\
             var while = value\n\
             while = false\n\
             while\n\
             while(value)\n\
             while (value) {}\n\
             while let() {}\n\
             while as Bool\n\
             if while(value) {}\n\
             while while(value) {}\n\
             return while(value)\n\
         }\n",
    );
    let function = only_function(&module);
    assert_eq!(function.name().text(), "while");
    let [StatementSyntax::Binding(binding), StatementSyntax::Assignment(assignment), StatementSyntax::Expression(local_use), StatementSyntax::Expression(call_use), StatementSyntax::While(parenthesized_loop), StatementSyntax::While(let_call_loop), StatementSyntax::Expression(ascription_use), StatementSyntax::If(call_conditional), StatementSyntax::While(call_condition_loop), StatementSyntax::Return(returned)] =
        function.body().statements()
    else {
        panic!("contextual while spellings should retain their ordinary source roles");
    };

    assert_eq!(
        binding
            .pattern()
            .kind()
            .leaf_token()
            .expect("the contextual binding name is a leaf")
            .text(),
        "while"
    );
    assert_identifier(assignment.destination(), "while");
    assert_identifier(local_use.expression(), "while");
    let ExpressionSyntax::Call(call_use) = call_use.expression() else {
        panic!("statement-position while(value) should remain an ordinary call");
    };
    assert!(matches!(
        call_use.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "while"
    ));
    assert_identifier(parenthesized_loop.condition().unparenthesized(), "value");
    let ExpressionSyntax::Call(let_call_condition) = let_call_loop.condition() else {
        panic!("let() should remain an ordinary call condition");
    };
    assert!(matches!(
        let_call_condition.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "let"
    ));
    let ExpressionSyntax::TypeAscription(ascription) = ascription_use.expression() else {
        panic!("while as Bool should remain an ordinary identifier ascription");
    };
    assert_identifier(ascription.operand(), "while");
    assert_identifier(ascription.type_expression(), "Bool");
    assert_call_to(call_conditional.condition(), "while");
    assert_call_to(call_condition_loop.condition(), "while");
    let Some(ExpressionSyntax::Call(call)) = returned.expression() else {
        panic!("while(value) should remain an ordinary identifier call");
    };
    assert!(matches!(
        call.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "while"
    ));
}

fn assert_identifier(expression: &ExpressionSyntax, spelling: &str) {
    assert!(matches!(
        expression,
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == spelling
    ));
}

fn assert_call_to(expression: &ExpressionSyntax, spelling: &str) {
    let ExpressionSyntax::Call(call) = expression else {
        panic!("the expression should remain an ordinary call");
    };
    assert!(matches!(
        call.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == spelling
    ));
}

fn assert_token(token: &lace_syntax::SyntaxToken, spelling: &str) {
    assert_eq!(token.kind(), &TokenKind::Identifier);
    assert_eq!(token.text(), spelling);
}

fn assert_span(span: Span, start: usize, end: usize) {
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.end().offset(), end);
}

fn only_function(module: &ModuleSyntax) -> &FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the test module should contain one function declaration");
    };
    function
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the while syntax fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let lexed = lex_code(text);
    let chunks = chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk)
}

fn lex_code(text: &str) -> LexedCodeBlock {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("while-statement-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex")
}

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("while-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let whole_file_span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the whole test source should form a valid span");
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed.iter().map(chunk_code_block).collect::<Vec<_>>();
    let graph = resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(lexed, chunks)| DocumentCodeBlock::new(lexed, chunks)),
    )
    .expect("the statement scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the reference block should contain a module chunk"),
    )
    .expect("the reference module should parse");
    (lexed, graph, module)
}

fn assert_parse_error(text: &str, anchor: &str, token: &str, message: &str, label: &str) {
    let error = parse_module_result(text).expect_err("the malformed while should fail");
    let diagnostic = error.diagnostic();
    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), label);
    let anchor_start = text
        .find(anchor)
        .unwrap_or_else(|| panic!("fixture should contain diagnostic anchor `{anchor}`"));
    let start = anchor_start
        + anchor
            .find(token)
            .unwrap_or_else(|| panic!("anchor `{anchor}` should contain token `{token}`"));
    assert_span(diagnostic.primary().span(), start, start + token.len());
}
