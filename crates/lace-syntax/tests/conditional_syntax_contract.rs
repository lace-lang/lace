//! Public CST contracts for Boolean literals and statement conditionals.
//!
//! Boolean literal meaning is contextual: the lexer continues to produce
//! identifier-shaped word tokens, while the expression parser records `true`
//! and `false` as one source-exact literal shape. Statement-position `if`
//! similarly claims a structured chain without making `if` or `else` globally
//! reserved identifiers.

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_statement_scrap_reference, parse_statement_sequence, DeclarationSyntax,
    ExpressionSyntax, FunctionDeclarationSyntax, ModuleSyntax, ParseError, StatementSyntax,
};

#[test]
fn boolean_words_remain_identifier_shaped_but_form_literals_in_expressions() {
    let text = "func values(flag: Bool) -> Bool\n\
                {\n\
                    let saved = true\n\
                    consume(false)\n\
                    if flag { return saved }\n\
                    return true\n\
                }\n";
    let (lexed, module) = parse_module_with_tokens(text);
    let boolean_tokens = lexed
        .tokens()
        .iter()
        .filter_map(|token| {
            let info = lexed.lexeme_info(token.raw_token());
            matches!(info.text(), "true" | "false").then_some(info)
        })
        .collect::<Vec<_>>();
    assert_eq!(boolean_tokens.len(), 3);
    assert!(boolean_tokens.iter().all(|token| {
        matches!(
            token.kind(),
            lace_lex::LexemeKind::Token(TokenKind::Identifier)
        )
    }));

    let [StatementSyntax::Binding(saved), StatementSyntax::Expression(call), StatementSyntax::If(conditional), StatementSyntax::Return(returned)] =
        only_function(&module).body().statements()
    else {
        panic!("the function should retain each Boolean-bearing statement");
    };

    assert_boolean(saved.initializer(), true, "true");
    let ExpressionSyntax::Call(call) = call.expression() else {
        panic!("the expression statement should retain its call");
    };
    let [argument] = call.arguments() else {
        panic!("the call should retain its single argument");
    };
    assert_boolean(argument.expression(), false, "false");
    assert!(matches!(
        conditional.condition(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "flag"
    ));
    assert_boolean(
        returned
            .expression()
            .expect("the final return should retain its operand"),
        true,
        "true",
    );
}

#[test]
fn if_else_if_else_retains_every_token_arm_and_source_extent() {
    let text = "func choose(first: Bool, second: Bool) -> Bool\n\
                {\n\
                    if first\n\
                    {\n\
                        return true\n\
                    }\n\
                    else if second\n\
                    {\n\
                        return false\n\
                    }\n\
                    else\n\
                    {\n\
                        return true\n\
                    }\n\
                }\n";
    let module = parse_module(text);
    let [StatementSyntax::If(conditional)] = only_function(&module).body().statements() else {
        panic!("the function should contain one conditional chain");
    };

    assert_token(conditional.if_token(), "if");
    assert_identifier(conditional.condition(), "first");
    assert_eq!(conditional.then_block().statements().len(), 1);
    let [else_if] = conditional.else_if_clauses() else {
        panic!("the chain should retain one else-if clause");
    };
    assert_token(else_if.else_token(), "else");
    assert_token(else_if.if_token(), "if");
    assert_identifier(else_if.condition(), "second");
    assert_eq!(else_if.body().statements().len(), 1);
    let final_else = conditional
        .else_clause()
        .expect("the chain should retain its final else clause");
    assert_token(final_else.else_token(), "else");
    assert_eq!(final_else.body().statements().len(), 1);

    let if_start = text.find("if first").unwrap();
    let first_else = text.find("else if").unwrap();
    let second_if = first_else + "else ".len();
    let final_else_start = text.rfind("else").unwrap();
    let final_right_brace = text[..text.rfind('}').unwrap()].rfind('}').unwrap();
    let leading_condition_start = if_start + "if ".len();
    let leading_condition_end = leading_condition_start + "first".len();
    let then_left_brace = text[leading_condition_end..].find('{').unwrap() + leading_condition_end;
    let then_right_brace = text[..first_else].rfind('}').unwrap();
    let repeated_condition_start = second_if + "if ".len();
    let repeated_condition_end = repeated_condition_start + "second".len();
    let repeated_left_brace =
        text[repeated_condition_end..].find('{').unwrap() + repeated_condition_end;
    let repeated_right_brace = text[..final_else_start].rfind('}').unwrap();
    let final_left_brace = text[final_else_start..].find('{').unwrap() + final_else_start;
    assert_span(conditional.if_token().span(), if_start, if_start + 2);
    assert_span(
        conditional.condition().span(),
        leading_condition_start,
        leading_condition_end,
    );
    assert_span(
        conditional.then_block().span(),
        then_left_brace,
        then_right_brace + 1,
    );
    assert_span(else_if.else_token().span(), first_else, first_else + 4);
    assert_span(else_if.if_token().span(), second_if, second_if + 2);
    assert_span(
        else_if.condition().span(),
        repeated_condition_start,
        repeated_condition_end,
    );
    assert_span(
        else_if.body().span(),
        repeated_left_brace,
        repeated_right_brace + 1,
    );
    assert_span(else_if.span(), first_else, repeated_right_brace + 1);
    assert_span(
        final_else.else_token().span(),
        final_else_start,
        final_else_start + 4,
    );
    assert_span(
        final_else.body().span(),
        final_left_brace,
        final_right_brace + 1,
    );
    assert_span(final_else.span(), final_else_start, final_right_brace + 1);
    assert_span(conditional.span(), if_start, final_right_brace + 1);
    assert_eq!(
        conditional.span(),
        StatementSyntax::If(conditional.clone()).span()
    );
}

#[test]
fn plain_if_and_if_else_have_distinct_optional_structure() {
    let module = parse_module(
        "func branch(first: Bool, second: Bool)\n\
         {\n\
             if first { consume(true) }\n\
             if second { consume(false) } else { consume(true) }\n\
         }\n",
    );
    let [StatementSyntax::If(plain), StatementSyntax::If(with_else)] =
        only_function(&module).body().statements()
    else {
        panic!("the function should retain both conditional forms");
    };

    assert!(plain.else_if_clauses().is_empty());
    assert!(plain.else_clause().is_none());
    assert!(with_else.else_if_clauses().is_empty());
    assert!(with_else.else_clause().is_some());
}

#[test]
fn conditional_blocks_may_nest_without_flattening_the_inner_chain() {
    let module = parse_module(
        "func nested(outer: Bool, inner: Bool)\n\
         {\n\
             if outer\n\
             {\n\
                 if inner { consume(true) } else { consume(false) }\n\
             }\n\
         }\n",
    );
    let [StatementSyntax::If(outer)] = only_function(&module).body().statements() else {
        panic!("the function should retain its outer conditional");
    };
    let [StatementSyntax::If(inner)] = outer.then_block().statements() else {
        panic!("the then block should retain its nested conditional");
    };

    assert_identifier(outer.condition(), "outer");
    assert_identifier(inner.condition(), "inner");
    assert!(inner.else_clause().is_some());
}

#[test]
fn resolved_statement_scraps_preserve_conditional_tokens_and_definition_source() {
    let texts = [
        "func main(flag: Bool) { <<conditional body>>\n}\n",
        "<<conditional body>>=\nif flag { consume(true) } else { consume(false) }\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain its statement scrap reference");
    };
    let parsed = parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the conditional definition should parse as statements");
    let [StatementSyntax::If(conditional)] = parsed.definition_bodies()[0].body().statements()
    else {
        panic!("the definition should retain one conditional");
    };

    assert_eq!(conditional.span().source_id(), lexed[1].span().source_id());
    assert_eq!(
        conditional.if_token().span().source_id(),
        lexed[1].span().source_id()
    );
    assert_eq!(
        conditional
            .else_clause()
            .expect("the definition should retain its else")
            .else_token()
            .span()
            .source_id(),
        lexed[1].span().source_id()
    );

    let definition = texts[1];
    let if_start = definition.find("if flag").unwrap();
    let condition_start = if_start + "if ".len();
    let condition_end = condition_start + "flag".len();
    let then_left_brace = definition[condition_end..].find('{').unwrap() + condition_end;
    let else_start = definition.find("else").unwrap();
    let then_right_brace = definition[..else_start].rfind('}').unwrap();
    let else_left_brace = definition[else_start..].find('{').unwrap() + else_start;
    let else_right_brace = definition.rfind('}').unwrap();
    let final_else = conditional
        .else_clause()
        .expect("the definition should retain its else");
    assert_span(conditional.if_token().span(), if_start, if_start + 2);
    assert_span(
        conditional.condition().span(),
        condition_start,
        condition_end,
    );
    assert_span(
        conditional.then_block().span(),
        then_left_brace,
        then_right_brace + 1,
    );
    assert_span(final_else.else_token().span(), else_start, else_start + 4);
    assert_span(
        final_else.body().span(),
        else_left_brace,
        else_right_brace + 1,
    );
    assert_span(final_else.span(), else_start, else_right_brace + 1);
    assert_span(conditional.span(), if_start, else_right_brace + 1);
}

#[test]
fn malformed_conditional_parts_receive_focused_diagnostics() {
    assert_parse_error(
        "func malformed() { if {} }\n",
        "if {}",
        "{",
        "expected a condition after `if`",
        "this `if` has no condition expression",
    );
    assert_parse_error(
        "func malformed() { if let value = source {} }\n",
        "if let",
        "let",
        "binding conditions are not implemented yet",
        "this initial conditional subset accepts an ordinary expression condition",
    );
    assert_parse_error(
        "func malformed() { if true }\n",
        "if true }",
        "}",
        "expected a block after conditional condition",
        "expected `{` to begin the conditional body",
    );
    assert_parse_error(
        "func malformed() { else {} }\n",
        "else {}",
        "else",
        "unexpected `else` without a matching `if`",
        "this `else` does not continue a preceding conditional",
    );
    assert_parse_error(
        "func malformed() { if true {} else }\n",
        "else }",
        "}",
        "expected a block after `else`",
        "expected `{` to begin the else body",
    );
    assert_parse_error(
        "func malformed() { if true {} else if {} }\n",
        "else if {}",
        "{",
        "expected a condition after `else if`",
        "this `else if` has no condition expression",
    );
    assert_parse_error(
        "func malformed() { return if true {} }\n",
        "return if",
        "if",
        "expression-position conditionals are not implemented yet",
        "this initial conditional subset accepts `if` only as a statement",
    );
}

#[test]
fn contextual_if_and_else_spellings_remain_identifiers_when_no_construct_claims_them() {
    let module = parse_module(
        "func if(value: Int32) -> Int32\n\
         {\n\
             let else = value\n\
             else\n\
             value\n\
             return if(else)\n\
         }\n",
    );
    let function = only_function(&module);
    assert_eq!(function.name().text(), "if");
    let [StatementSyntax::Binding(binding), StatementSyntax::Expression(else_use), StatementSyntax::Expression(value_use), StatementSyntax::Return(returned)] =
        function.body().statements()
    else {
        panic!("the function should retain both contextual-name expressions");
    };
    assert_eq!(
        binding
            .pattern()
            .kind()
            .leaf_token()
            .expect("the contextual binding name is a leaf")
            .text(),
        "else"
    );
    assert_identifier(else_use.expression(), "else");
    assert_identifier(value_use.expression(), "value");
    let Some(ExpressionSyntax::Call(call)) = returned.expression() else {
        panic!("`if(...)` should remain an ordinary call in expression position");
    };
    assert!(matches!(
        call.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "if"
    ));
}

#[test]
fn else_call_after_a_conditional_is_not_claimed_as_a_clause() {
    let module = parse_module(
        "func continue_with_call(flag: Bool)\n\
         {\n\
             if flag {}\n\
             else()\n\
         }\n",
    );
    let [StatementSyntax::If(conditional), StatementSyntax::Expression(call_statement)] =
        only_function(&module).body().statements()
    else {
        panic!("the conditional and following call should remain separate statements");
    };

    assert!(conditional.else_if_clauses().is_empty());
    assert!(conditional.else_clause().is_none());
    let ExpressionSyntax::Call(call) = call_statement.expression() else {
        panic!("`else()` should remain an ordinary identifier call");
    };
    assert!(matches!(
        call.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "else"
    ));
}

#[test]
fn statement_lookahead_does_not_cross_the_requested_token_range() {
    let lexed = lex_code("else {}");
    let sequence = parse_statement_sequence(&lexed, TokenRange::new(0, 1))
        .expect("a contextual identifier at the range boundary should parse independently");
    let [StatementSyntax::Expression(statement)] = sequence.statements() else {
        panic!("the one-token range should contain one identifier expression statement");
    };

    assert_identifier(statement.expression(), "else");
}

#[test]
fn boolean_literal_spellings_are_reserved_from_user_name_positions() {
    assert_parse_error(
        "func true() {}\n",
        "func true",
        "true",
        "built-in literal `true` cannot be used as the function name",
        "choose a name other than the reserved Boolean literal",
    );
    assert_parse_error(
        "func bind() { let false = 0 }\n",
        "let false",
        "false",
        "built-in literal `false` cannot be used as the binding name",
        "choose a name other than the reserved Boolean literal",
    );
}

fn assert_boolean(expression: &ExpressionSyntax, value: bool, spelling: &str) {
    let ExpressionSyntax::BooleanLiteral(literal) = expression else {
        panic!("`{spelling}` should form a Boolean literal expression");
    };
    assert_eq!(literal.value(), value);
    assert_token(literal.token(), spelling);
    assert_eq!(literal.span(), literal.token().span());
    assert_eq!(literal.span(), expression.span());
}

fn assert_identifier(expression: &ExpressionSyntax, spelling: &str) {
    assert!(matches!(
        expression,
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
    parse_module_result(text).expect("the conditional syntax fixture should parse")
}

fn parse_module_with_tokens(text: &str) -> (LexedCodeBlock, ModuleSyntax) {
    let lexed = lex_code(text);
    let chunks = chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the conditional syntax fixture should parse");
    (lexed, module)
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
    let source_id = sources.add_source("conditional-syntax-contract.lace", text);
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
            let source_id = sources.add_source(format!("conditional-{index}.lace"), *text);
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
    .expect("the statement scrap should resolve");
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
    let error = parse_module_result(text).expect_err("the malformed conditional should fail");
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
