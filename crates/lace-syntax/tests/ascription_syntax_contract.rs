//! Public CST contracts for contextual type-ascription expressions.
//!
//! `as` has language-defined precedence and associativity, unlike symbolic
//! operators whose declaration-driven grouping remains unresolved in the CST.
//! A dedicated node therefore owns one complete infix operand, the contextual
//! `as` token, and one postfix type expression.  These contracts keep that
//! syntax boundary explicit before semantic checking decides whether the
//! right-hand expression denotes a type or whether the conversion is valid.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax, ParseError};

#[test]
fn type_ascription_preserves_its_operand_token_destination_and_span() {
    let text = "alias Converted = value as Int\n";
    let module = parse_module(text);
    let ExpressionSyntax::TypeAscription(ascription) = only_alias_value(&module) else {
        panic!("`value as Int` should have a dedicated type-ascription node");
    };

    assert_identifier(ascription.operand(), "value");
    assert_eq!(ascription.as_token().kind(), &TokenKind::Identifier);
    assert_eq!(ascription.as_token().text(), "as");
    assert_identifier(ascription.type_expression(), "Int");

    let expression_start = text.find("value").unwrap();
    let as_start = text.find(" as ").unwrap() + 1;
    let destination_start = text.find("Int").unwrap();
    assert_span(
        ascription.operand().span(),
        expression_start,
        expression_start + 5,
    );
    assert_span(ascription.as_token().span(), as_start, as_start + 2);
    assert_span(
        ascription.type_expression().span(),
        destination_start,
        destination_start + 3,
    );
    assert_span(ascription.span(), expression_start, destination_start + 3);
    assert_eq!(only_alias_value(&module).span(), ascription.span());
}

#[test]
fn type_ascription_is_lower_precedence_than_symbolic_infix_and_accepts_a_generic_destination() {
    let text = "alias Converted = left + right as Wrapper<Int>\n";
    let module = parse_module(text);
    let ExpressionSyntax::TypeAscription(ascription) = only_alias_value(&module) else {
        panic!("the language-defined `as` operation should enclose the unresolved infix operand");
    };
    let ExpressionSyntax::InfixOperatorSequence(operand) = ascription.operand() else {
        panic!("symbolic infix syntax should remain flat beneath the lower-precedence ascription");
    };
    let [ExpressionSyntax::Identifier(left), ExpressionSyntax::Identifier(right)] =
        operand.operands()
    else {
        panic!("the ascription operand should preserve both symbolic-infix operands");
    };
    let [plus] = operand.operators() else {
        panic!("the ascription operand should preserve exactly one symbolic operator");
    };
    let ExpressionSyntax::GenericApplication(destination) = ascription.type_expression() else {
        panic!("a specialized type expression should remain a postfix generic application");
    };

    assert_eq!(left.name().text(), "left");
    assert_eq!(plus.kind(), &TokenKind::Operator);
    assert_eq!(plus.text(), "+");
    assert_eq!(right.name().text(), "right");
    assert_identifier(destination.base(), "Wrapper");
    let [argument] = destination.arguments() else {
        panic!("Wrapper should retain its single type argument");
    };
    assert_identifier(argument, "Int");

    let operand_start = text.find("left").unwrap();
    let operand_end = text.find(" as ").unwrap();
    let expression_end = text.find("Wrapper<Int>").unwrap() + "Wrapper<Int>".len();
    assert_span(operand.span(), operand_start, operand_end);
    assert_span(ascription.span(), operand_start, expression_end);
}

#[test]
fn chained_type_ascriptions_are_rejected_at_the_second_as_token() {
    let text = "alias Converted = value as Int as Wrapper<Int>\n";
    let error =
        parse_module_result(text).expect_err("type ascription is deliberately non-associative");
    let diagnostic = error.diagnostic();
    let second_as = text.rfind(" as ").unwrap() + 1;

    assert_eq!(
        diagnostic.message(),
        "chained type ascriptions are not allowed"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "a second `as` cannot follow a type ascription"
    );
    assert_span(diagnostic.primary().span(), second_as, second_as + 2);
}

#[test]
fn an_as_token_without_a_destination_reports_the_incomplete_ascription() {
    let text = "alias Converted = value as\n";
    let error = parse_module_result(text)
        .expect_err("every type ascription requires a destination expression");
    let diagnostic = error.diagnostic();
    let as_start = text.rfind("as").unwrap();

    assert_eq!(
        diagnostic.message(),
        "expected a type expression after `as`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this ascription has no destination type"
    );
    assert_span(diagnostic.primary().span(), as_start, as_start + 2);
}

fn only_alias_value(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the test module should contain one alias");
    };

    alias.value()
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named `{expected_name}`");
    };

    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the type-ascription fixture should parse as a module")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("ascription-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
}
