//! Public CST contracts for zero-element tuples and expression statements.
//!
//! `()` is tuple syntax, even though its zero-element case is also Lace's
//! unique Unit value. The CST therefore preserves both delimiters and the
//! tuple's element/separator structure without assigning semantic meaning.
//! An expression statement separately records the intent to evaluate an
//! ordinary expression without writing `let _ =`; semantic checking, rather
//! than parsing, decides whether that intent is valid for the expression type.
//!

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_statement_scrap_reference, DeclarationSyntax, ExpressionSyntax, ModuleSyntax,
    ParseError, StatementSyntax, StatementTerminatorSyntax,
};

#[test]
fn zero_element_tuple_preserves_delimiters_empty_structure_and_span() {
    let text = "func unit() { return () }\n";
    let module = parse_module(text);
    let [StatementSyntax::Return(return_statement)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain one return statement");
    };
    let Some(ExpressionSyntax::Tuple(tuple)) = return_statement.expression() else {
        panic!("the returned empty parentheses should form a tuple expression");
    };

    assert_token(tuple.left_parenthesis(), TokenKind::LeftParenthesis, "(");
    assert_token(tuple.right_parenthesis(), TokenKind::RightParenthesis, ")");
    assert!(tuple.elements().is_empty());
    assert!(tuple.comma_tokens().is_empty());

    let left_parenthesis = text.rfind('(').unwrap();
    let right_parenthesis = text.rfind(')').unwrap();
    assert_span(
        tuple.left_parenthesis().span(),
        left_parenthesis,
        left_parenthesis + 1,
    );
    assert_span(
        tuple.right_parenthesis().span(),
        right_parenthesis,
        right_parenthesis + 1,
    );
    assert_span(tuple.span(), left_parenthesis, right_parenthesis + 1);
}

#[test]
fn zero_element_tuple_uses_the_ordinary_postfix_expression_grammar() {
    let module = parse_module("func unit() { return consume(()) }\n");
    let [StatementSyntax::Return(return_statement)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain one return statement");
    };
    let Some(ExpressionSyntax::Call(call)) = return_statement.expression() else {
        panic!("the return operand should remain a call expression");
    };
    let [ExpressionSyntax::Tuple(tuple)] = call.arguments() else {
        panic!("the call should receive one zero-element tuple expression");
    };

    assert!(tuple.elements().is_empty());
    assert_eq!(tuple.left_parenthesis().text(), "(");
    assert_eq!(tuple.right_parenthesis().text(), ")");
}

#[test]
fn expression_statements_preserve_expression_intent_spans_and_terminators() {
    let text = "func perform() { action();\n()\nlet _ = value\n}\n";
    let module = parse_module(text);
    let [StatementSyntax::Expression(call_statement), StatementSyntax::Expression(unit_statement), StatementSyntax::DiscardBinding(discard)] =
        only_function(&module).body().statements()
    else {
        panic!("the body should distinguish two expressions from the explicit discard");
    };

    let ExpressionSyntax::Call(call) = call_statement.expression() else {
        panic!("the first expression statement should retain its call");
    };
    assert!(matches!(
        call.callee(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "action"
    ));
    let semicolon = call_statement
        .terminator()
        .semicolon()
        .expect("the first expression statement should retain its semicolon");
    assert_token(semicolon, TokenKind::Semicolon, ";");
    let call_start = text.find("action").unwrap();
    let semicolon_start = text.find(';').unwrap();
    assert_span(call_statement.span(), call_start, semicolon_start + 1);

    assert!(matches!(
        unit_statement.expression(),
        ExpressionSyntax::Tuple(tuple) if tuple.elements().is_empty()
    ));
    assert!(matches!(
        unit_statement.terminator(),
        StatementTerminatorSyntax::Implicit
    ));
    assert_eq!(unit_statement.span(), unit_statement.expression().span());

    assert!(matches!(
        discard.initializer(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "value"
    ));
}

#[test]
fn contextual_return_wins_before_identifier_expression_statements() {
    let module = parse_module("func control() { return()\nreturn\nreturn_value()\n}\n");
    let [StatementSyntax::Return(return_unit), StatementSyntax::Return(bare_return), StatementSyntax::Expression(return_value)] =
        only_function(&module).body().statements()
    else {
        panic!("contextual `return` should remain distinct from an ordinary identifier call");
    };

    assert!(matches!(
        return_unit.expression(),
        Some(ExpressionSyntax::Tuple(tuple)) if tuple.elements().is_empty()
    ));
    assert!(bare_return.expression().is_none());
    assert!(matches!(
        return_value.expression(),
        ExpressionSyntax::Call(call)
            if matches!(call.callee(), ExpressionSyntax::Identifier(identifier)
                if identifier.name().text() == "return_value")
    ));
}

#[test]
fn declaration_context_introducers_remain_identifier_calls_in_statements() {
    let module =
        parse_module("func contextual_calls() { func();\nalias();\ninterface();\nimplement()\n}\n");
    let statements = only_function(&module).body().statements();
    let expected_callees = ["func", "alias", "interface", "implement"];

    assert_eq!(statements.len(), expected_callees.len());
    for (statement, expected_callee) in statements.iter().zip(expected_callees) {
        let StatementSyntax::Expression(statement) = statement else {
            panic!("a declaration-context spelling should remain an expression statement here");
        };
        let ExpressionSyntax::Call(call) = statement.expression() else {
            panic!("the expression statement should retain its call expression");
        };
        let ExpressionSyntax::Identifier(callee) = call.callee() else {
            panic!("the contextual spelling should remain an identifier callee");
        };

        assert_eq!(callee.name().text(), expected_callee);
    }
}

#[test]
fn resolved_statement_scrap_definitions_preserve_expression_statements() {
    let texts = [
        "func main() { <<program body>>\n}\n",
        "<<program body>>=\nperform();\n()\n",
    ];
    let mut sources = SourceManager::new();
    let lexed_code_blocks = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("scrap-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let whole_file_span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the whole test source should form one valid span");
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex")
        })
        .collect::<Vec<LexedCodeBlock>>();
    let chunks = lexed_code_blocks
        .iter()
        .map(chunk_code_block)
        .collect::<Vec<_>>();
    let graph = resolve_scraps_in_document(
        lexed_code_blocks
            .iter()
            .zip(&chunks)
            .map(|(lexed, chunks)| DocumentCodeBlock::new(lexed, chunks)),
    )
    .expect("the statement scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed_code_blocks[0],
        chunks[0]
            .module_chunk()
            .expect("the reference block should contain a module chunk"),
    )
    .expect("the reference module should parse");
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("the function body should contain the statement scrap reference");
    };
    let parsed = parse_resolved_statement_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
        .expect("the resolved definition should parse as a statement sequence");
    let [StatementSyntax::Expression(call), StatementSyntax::Expression(unit)] =
        parsed.definition_bodies()[0].body().statements()
    else {
        panic!("the definition should retain both expression statements");
    };

    assert!(call.terminator().semicolon().is_some());
    assert!(matches!(
        unit.expression(),
        ExpressionSyntax::Tuple(tuple) if tuple.elements().is_empty()
    ));
    assert!(matches!(
        unit.terminator(),
        StatementTerminatorSyntax::Implicit
    ));
}

#[test]
fn malformed_parenthesized_forms_report_the_first_unimplemented_or_missing_part() {
    assert_parenthesized_error(
        "func malformed() { (value) }\n",
        "value",
        "non-empty parenthesized expressions are not implemented yet",
    );
    assert_parenthesized_error(
        "func malformed() { (,) }\n",
        ",",
        "non-empty parenthesized expressions are not implemented yet",
    );
    assert_parenthesized_error(
        "func malformed() { ( }\n",
        "}",
        "expected `)` to complete the zero-element tuple",
    );
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the test module should contain one function declaration");
    };

    function
}

fn assert_parenthesized_error(text: &str, unexpected: &str, expected_message: &str) {
    let error =
        parse_module_result(text).expect_err("the malformed parentheses should be rejected");
    let diagnostic = error.diagnostic();
    let unexpected_start = text.find(unexpected).unwrap();

    assert_eq!(diagnostic.message(), expected_message);
    assert_span(
        diagnostic.primary().span(),
        unexpected_start,
        unexpected_start + unexpected.len(),
    );
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the Unit statement fixture should parse as a module")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("unit-statement-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
}
