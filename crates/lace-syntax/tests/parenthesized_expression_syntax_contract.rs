//! Public CST contracts for parenthesized and tuple expressions.
//!
//! A **parenthesized expression** groups one complete expression without
//! creating a tuple or changing the grouped expression's meaning. The CST
//! therefore gives this form its own node, retaining both delimiters and the
//! nested expression rather than representing it as a one-element tuple.
//!
//! A **tuple expression** contains either zero elements or at least two
//! comma-separated elements. Its CST retains every element, delimiter, and
//! comma in source order, including the optional trailing comma of a
//! multi-element tuple. A comma after only one element is diagnosed instead of
//! changing the grouped expression into Python-style one-element tuple syntax.
//!
//! Grouping also forms a syntax boundary for declaration-backed operators.
//! An infix sequence inside parentheses remains independent, while the
//! completed parenthesized node becomes one operand of the surrounding flat
//! sequence. These contracts protect both sides of that boundary before
//! semantic precedence association assigns either sequence a meaning.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax, ParseError, StatementSyntax};

#[test]
fn parenthesized_expression_preserves_nested_expression_delimiters_and_spans() {
    let text = "func grouped() { return (value) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::Parenthesized(parenthesized) = only_return_expression(&module) else {
        panic!("the return operand should be a parenthesized expression");
    };
    let ExpressionSyntax::Identifier(value) = parenthesized.expression() else {
        panic!("the parenthesized expression should retain its identifier operand");
    };

    assert_token(
        parenthesized.left_parenthesis(),
        TokenKind::LeftParenthesis,
        "(",
    );
    assert_token(
        parenthesized.right_parenthesis(),
        TokenKind::RightParenthesis,
        ")",
    );
    assert_eq!(value.name().text(), "value");

    let left_parenthesis = text.rfind('(').unwrap();
    let value_start = text.find("value").unwrap();
    let right_parenthesis = text.rfind(')').unwrap();
    assert_span(
        parenthesized.left_parenthesis().span(),
        left_parenthesis,
        left_parenthesis + 1,
    );
    assert_span(value.span(), value_start, value_start + "value".len());
    assert_span(
        parenthesized.right_parenthesis().span(),
        right_parenthesis,
        right_parenthesis + 1,
    );
    assert_span(
        parenthesized.span(),
        left_parenthesis,
        right_parenthesis + 1,
    );
}

#[test]
fn nested_parentheses_remain_distinct_grouping_nodes() {
    let text = "func grouped() { return ((value)) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::Parenthesized(outer) = only_return_expression(&module) else {
        panic!("the return operand should preserve the outer parentheses");
    };
    let ExpressionSyntax::Parenthesized(inner) = outer.expression() else {
        panic!("the outer node should contain an independently parenthesized expression");
    };
    let ExpressionSyntax::Identifier(value) = inner.expression() else {
        panic!("the inner node should retain its identifier operand");
    };

    let outer_start = text.find("((value))").unwrap();
    let outer_end = outer_start + "((value))".len();
    assert_span(outer.span(), outer_start, outer_end);
    assert_span(inner.span(), outer_start + 1, outer_end - 1);
    assert_span(
        outer.left_parenthesis().span(),
        outer_start,
        outer_start + 1,
    );
    assert_span(
        inner.left_parenthesis().span(),
        outer_start + 1,
        outer_start + 2,
    );
    assert_span(
        inner.right_parenthesis().span(),
        outer_end - 2,
        outer_end - 1,
    );
    assert_span(outer.right_parenthesis().span(), outer_end - 1, outer_end);
    assert_eq!(value.name().text(), "value");
}

#[test]
fn parenthesized_left_operand_keeps_inner_and_outer_infix_sequences_independent() {
    let text = "func grouped() { return (1 + 2) * 3 }\n";
    let module = parse_module(text);
    let ExpressionSyntax::InfixOperatorSequence(outer_sequence) = only_return_expression(&module)
    else {
        panic!("the return operand should retain one outer infix sequence");
    };
    let [ExpressionSyntax::Parenthesized(left), ExpressionSyntax::IntegerLiteral(three)] =
        outer_sequence.operands()
    else {
        panic!("the completed parentheses should be the outer sequence's left operand");
    };
    let ExpressionSyntax::InfixOperatorSequence(inner_sequence) = left.expression() else {
        panic!("the parentheses should contain one independent infix sequence");
    };

    assert_eq!(operator_spellings(outer_sequence), ["*"]);
    assert_eq!(operator_spellings(inner_sequence), ["+"]);
    assert_eq!(three.token().text(), "3");

    let expression_start = text.find("(1 + 2) * 3").unwrap();
    let expression_end = expression_start + "(1 + 2) * 3".len();
    assert_span(outer_sequence.span(), expression_start, expression_end);
    assert_span(
        left.span(),
        expression_start,
        expression_start + "(1 + 2)".len(),
    );
    assert_span(
        inner_sequence.span(),
        expression_start + 1,
        expression_start + "(1 + 2".len(),
    );
}

#[test]
fn parenthesized_right_operand_keeps_inner_and_outer_infix_sequences_independent() {
    let text = "func grouped() { return 1 + (2 * 3) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::InfixOperatorSequence(outer_sequence) = only_return_expression(&module)
    else {
        panic!("the return operand should retain one outer infix sequence");
    };
    let [ExpressionSyntax::IntegerLiteral(one), ExpressionSyntax::Parenthesized(right)] =
        outer_sequence.operands()
    else {
        panic!("the completed parentheses should be the outer sequence's right operand");
    };
    let ExpressionSyntax::InfixOperatorSequence(inner_sequence) = right.expression() else {
        panic!("the parentheses should contain one independent infix sequence");
    };

    assert_eq!(one.token().text(), "1");
    assert_eq!(operator_spellings(outer_sequence), ["+"]);
    assert_eq!(operator_spellings(inner_sequence), ["*"]);

    let expression_start = text.find("1 + (2 * 3)").unwrap();
    let expression_end = expression_start + "1 + (2 * 3)".len();
    let parenthesized_start = text.find("(2 * 3)").unwrap();
    assert_span(outer_sequence.span(), expression_start, expression_end);
    assert_span(right.span(), parenthesized_start, expression_end);
    assert_span(
        inner_sequence.span(),
        parenthesized_start + 1,
        expression_end - 1,
    );
}

#[test]
fn empty_parentheses_remain_the_zero_element_tuple() {
    let text = "func unit() { return () }\n";
    let module = parse_module(text);
    let ExpressionSyntax::Tuple(tuple) = only_return_expression(&module) else {
        panic!("empty parentheses should remain a tuple expression");
    };

    assert!(tuple.elements().is_empty());
    assert!(tuple.comma_tokens().is_empty());
    assert_token(tuple.left_parenthesis(), TokenKind::LeftParenthesis, "(");
    assert_token(tuple.right_parenthesis(), TokenKind::RightParenthesis, ")");
}

#[test]
fn comma_separated_expressions_form_a_source_faithful_tuple() {
    let text = "func pair() { return (first, second) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::Tuple(tuple) = only_return_expression(&module) else {
        panic!("two comma-separated expressions should form a tuple");
    };
    let [ExpressionSyntax::Identifier(first), ExpressionSyntax::Identifier(second)] =
        tuple.elements()
    else {
        panic!("the tuple should retain both identifier elements in source order");
    };
    let [comma] = tuple.comma_tokens() else {
        panic!("the tuple should retain its separating comma");
    };

    let left_parenthesis = text.find("(first").unwrap();
    let first_start = text.find("first").unwrap();
    let comma_start = text.find(',').unwrap();
    let second_start = text.find("second").unwrap();
    let right_parenthesis = text.rfind(')').unwrap();
    assert_eq!(first.name().text(), "first");
    assert_eq!(second.name().text(), "second");
    assert_token(tuple.left_parenthesis(), TokenKind::LeftParenthesis, "(");
    assert_token(comma, TokenKind::Comma, ",");
    assert_token(tuple.right_parenthesis(), TokenKind::RightParenthesis, ")");
    assert_span(tuple.span(), left_parenthesis, right_parenthesis + 1);
    assert_span(first.span(), first_start, first_start + "first".len());
    assert_span(comma.span(), comma_start, comma_start + 1);
    assert_span(second.span(), second_start, second_start + "second".len());
}

#[test]
fn a_multi_element_tuple_preserves_its_trailing_comma() {
    let text = "func pair() { return (first, second,) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::Tuple(tuple) = only_return_expression(&module) else {
        panic!("a trailing comma should preserve a tuple with two elements");
    };
    let [ExpressionSyntax::Identifier(first), ExpressionSyntax::Identifier(second)] =
        tuple.elements()
    else {
        panic!("the trailing comma should not create or discard a tuple element");
    };
    let [separator, trailing_comma] = tuple.comma_tokens() else {
        panic!("the tuple should retain its separator and trailing comma");
    };

    let left_parenthesis = text.find("(first").unwrap();
    let first_start = text.find("first").unwrap();
    let separator_start = text.find(',').unwrap();
    let second_start = text.find("second").unwrap();
    let trailing_comma_start = text.rfind(',').unwrap();
    let right_parenthesis = text.rfind(')').unwrap();
    assert_eq!(first.name().text(), "first");
    assert_eq!(second.name().text(), "second");
    assert_token(tuple.left_parenthesis(), TokenKind::LeftParenthesis, "(");
    assert_token(separator, TokenKind::Comma, ",");
    assert_token(trailing_comma, TokenKind::Comma, ",");
    assert_token(tuple.right_parenthesis(), TokenKind::RightParenthesis, ")");
    assert_span(tuple.span(), left_parenthesis, right_parenthesis + 1);
    assert_span(first.span(), first_start, first_start + "first".len());
    assert_span(separator.span(), separator_start, separator_start + 1);
    assert_span(second.span(), second_start, second_start + "second".len());
    assert_span(
        trailing_comma.span(),
        trailing_comma_start,
        trailing_comma_start + 1,
    );
}

#[test]
fn tuple_commas_separate_complete_infix_expressions() {
    let text = "func pair() { return (1 + 2, 3 * 4) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::Tuple(tuple) = only_return_expression(&module) else {
        panic!("the comma-separated expressions should form a tuple");
    };
    let [ExpressionSyntax::InfixOperatorSequence(first), ExpressionSyntax::InfixOperatorSequence(second)] =
        tuple.elements()
    else {
        panic!("each tuple element should retain its complete infix sequence");
    };

    assert_eq!(operator_spellings(first), ["+"]);
    assert_eq!(operator_spellings(second), ["*"]);
    assert_span_text(first.span(), text, "1 + 2");
    assert_span_text(second.span(), text, "3 * 4");
}

#[test]
fn a_trailing_comma_cannot_create_a_one_element_tuple() {
    let text = "func malformed() { return (value,) }\n";
    let error =
        parse_module_result(text).expect_err("one-element tuple shorthand should be rejected");
    let diagnostic = error.diagnostic();
    let comma = text.find(',').unwrap();

    assert_eq!(
        diagnostic.message(),
        "a one-element tuple requires `Tuple(value)`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this trailing comma cannot form a one-element tuple"
    );
    assert_span(diagnostic.primary().span(), comma, comma + 1);
}

#[test]
fn missing_parenthesized_expression_closer_receives_a_focused_diagnostic() {
    let text = "func malformed() { return (value }\n";
    let error = parse_module_result(text)
        .expect_err("a parenthesized expression requires its closing delimiter");
    let diagnostic = error.diagnostic();
    let closing_brace = text.find('}').unwrap();

    assert_eq!(
        diagnostic.message(),
        "expected `)` to close parenthesized expression"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this parenthesized expression has no closing delimiter"
    );
    assert_span(
        diagnostic.primary().span(),
        closing_brace,
        closing_brace + 1,
    );
}

fn only_return_expression(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the test module should contain one function declaration");
    };
    let [StatementSyntax::Return(return_statement)] = function.body().statements() else {
        panic!("the test function should contain one return statement");
    };

    return_statement
        .expression()
        .expect("the test return should contain an expression")
}

fn operator_spellings(sequence: &lace_syntax::InfixOperatorSequenceExpressionSyntax) -> Vec<&str> {
    sequence
        .operators()
        .iter()
        .map(|operator| operator.text())
        .collect()
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn assert_span_text(span: Span, source: &str, expected: &str) {
    assert_eq!(
        &source[span.start().offset()..span.end().offset()],
        expected
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the parenthesized expression should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("parenthesized-expression-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
}
