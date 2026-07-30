//! Public CST contracts for fixed-array bracket type syntax.
//!
//! `Array [N] T` is one source-faithful type-expression form, not a rewritten
//! generic application. The CST retains every dimension delimiter and count so
//! diagnostics and formatting can distinguish fixed dimensions from the
//! reserved unknown-count `[]` spelling. Consecutive dimensions remain in
//! reading order; semantic checking later folds them right around the element
//! type.
//!
//! `Array` is contextual. It claims bracket syntax with or without intervening
//! trivia, but remains an ordinary identifier when no `[` follows. This early
//! syntax decision prevents Python-style `Array[Element]` from becoming an
//! ordinary subscript with surprising type meaning.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax, ParseError};

#[test]
fn fixed_dimensions_retain_every_token_count_and_source_extent() {
    let text = "alias Matrix = Array [2][4] Row<Int32>\n";
    let module = parse_module(text);
    let ExpressionSyntax::ArrayType(array) = only_alias_value(&module) else {
        panic!("the alias should preserve one bracket-array type expression");
    };

    assert_token(array.array_token(), TokenKind::Identifier, "Array");
    assert_eq!(array.dimensions().len(), 2);
    let [rows, columns] = array.dimensions() else {
        panic!("the matrix should retain two dimensions");
    };
    assert_integer(rows.count().expect("the first dimension is fixed"), "2");
    assert_integer(columns.count().expect("the second dimension is fixed"), "4");
    for dimension in [rows, columns] {
        assert_token(dimension.left_bracket(), TokenKind::LeftBracket, "[");
        assert_token(dimension.right_bracket(), TokenKind::RightBracket, "]");
    }
    let ExpressionSyntax::GenericApplication(element) = array.element_type() else {
        panic!("the complete postfix element type should remain intact");
    };
    assert_identifier(element.base(), "Row");
    assert_identifier(&element.arguments()[0], "Int32");

    let array_start = text.find("Array").unwrap();
    let expression_end = text.find('\n').unwrap();
    assert_span(array.span(), array_start, expression_end);
    assert_span(
        rows.span(),
        text.find("[2]").unwrap(),
        text.find("[2]").unwrap() + 3,
    );
    assert_span(
        columns.span(),
        text.find("[4]").unwrap(),
        text.find("[4]").unwrap() + 3,
    );
}

#[test]
fn adjacency_and_trivia_select_the_same_array_type_grammar() {
    let module = parse_module(
        "alias Adjacent = Array[3] Int32\n\
         alias Spaced = Array /* dimension */ [3] Int32\n",
    );
    let [DeclarationSyntax::Alias(adjacent), DeclarationSyntax::Alias(spaced)] =
        module.declarations()
    else {
        panic!("the module should retain both aliases");
    };

    assert!(matches!(adjacent.value(), ExpressionSyntax::ArrayType(_)));
    assert!(matches!(spaced.value(), ExpressionSyntax::ArrayType(_)));
}

#[test]
fn unknown_count_dimensions_remain_source_faithful_reserved_syntax() {
    let module = parse_module("alias Deferred = Array [] Element\n");
    let ExpressionSyntax::ArrayType(array) = only_alias_value(&module) else {
        panic!("the reserved unknown-count form should still have array CST");
    };
    let [dimension] = array.dimensions() else {
        panic!("the array should retain its one unknown dimension");
    };

    assert!(dimension.count().is_none());
    assert_eq!(dimension.left_bracket().text(), "[");
    assert_eq!(dimension.right_bracket().text(), "]");
    assert_identifier(array.element_type(), "Element");
}

#[test]
fn count_and_element_expressions_respect_nested_generic_boundaries() {
    let module = parse_module("alias Wrapped = Box<Array [left + right] Row<Int32>>\n");
    let ExpressionSyntax::GenericApplication(wrapper) = only_alias_value(&module) else {
        panic!("the alias should retain its outer generic application");
    };
    let [ExpressionSyntax::ArrayType(array)] = wrapper.arguments() else {
        panic!("the wrapper should retain one bracket-array argument");
    };
    let [dimension] = array.dimensions() else {
        panic!("the array should retain one fixed dimension");
    };
    let Some(ExpressionSyntax::InfixOperatorSequence(count)) = dimension.count() else {
        panic!("the dimension should retain its complete infix count");
    };
    let ExpressionSyntax::GenericApplication(element) = array.element_type() else {
        panic!("the element should retain its nested generic application");
    };

    assert_eq!(count.operators()[0].text(), "+");
    assert_eq!(element.right_angle().text(), ">");
    assert_eq!(wrapper.right_angle().text(), ">");
    assert_eq!(
        element.right_angle().span().end(),
        wrapper.right_angle().span().start(),
        "the bracket element must leave the outer generic closer unconsumed",
    );
}

#[test]
fn array_remains_an_identifier_without_a_following_bracket() {
    let module = parse_module("alias Constructor = Array\n");
    assert_identifier(only_alias_value(&module), "Array");
}

#[test]
fn missing_element_and_python_style_forms_receive_array_specific_diagnostics() {
    let missing = parse_module_result("alias Missing = Array [3]\n")
        .expect_err("a fixed dimension requires a following element type");
    assert_eq!(
        missing.diagnostic().message(),
        "array bracket syntax requires an element type"
    );
    assert!(missing
        .diagnostic()
        .primary()
        .message()
        .contains("`Array [count] Element`"));

    let python = parse_module_result("alias Python = Array[Int]\n")
        .expect_err("Python-style Array[Element] must not be accepted");
    assert_eq!(
        python.diagnostic().message(),
        "array bracket syntax requires an element type"
    );
    assert!(python
        .diagnostic()
        .primary()
        .message()
        .contains("`Array[Element]` is not Lace array type syntax"));
}

#[test]
fn malformed_dimensions_stop_at_their_exact_unexpected_token() {
    let missing_closer = parse_module_result("alias Broken = Array [3 Int32\n")
        .expect_err("an opened dimension requires a closing bracket");
    assert_eq!(
        missing_closer.diagnostic().message(),
        "expected `]` to close an array dimension"
    );
    assert_eq!(
        missing_closer
            .diagnostic()
            .primary()
            .span()
            .start()
            .offset(),
        "alias Broken = Array [3 ".len(),
    );

    let comma = parse_module_result("alias Broken = Array [3, 4] Int32\n")
        .expect_err("one fixed dimension contains exactly one count expression");
    assert_eq!(
        comma.diagnostic().primary().span().start().offset(),
        "alias Broken = Array [3".len(),
    );
}

fn only_alias_value(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias");
    };
    alias.value()
}

fn assert_identifier(expression: &ExpressionSyntax, expected: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected identifier `{expected}`");
    };
    assert_eq!(identifier.name().text(), expected);
}

fn assert_integer(expression: &ExpressionSyntax, expected: &str) {
    let ExpressionSyntax::IntegerLiteral(literal) = expression else {
        panic!("expected integer literal `{expected}`");
    };
    assert_eq!(literal.token().text(), expected);
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, start: usize, end: usize) {
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.end().offset(), end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the array type fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("array-type-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
}
