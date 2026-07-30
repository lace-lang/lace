//! Public syntax contracts for generic declarations and applications.
//!
//! Lace deliberately uses the ordinary expression grammar wherever source
//! text is expected to denote a type or another compile-time value.  These
//! tests protect that shared grammar at the CST boundary, before semantic
//! checking decides what any expression denotes.

use lace_lex::{LexemeKind, TokenKind};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax};

#[test]
fn generic_function_parameters_preserve_typed_and_untyped_binders() {
    let module = parse_module(
        "func choose<T, N: Int, Element: Type, Constraint: Meta.Kind<Type>,>(value: T) -> Element { return value }\n",
    );
    let function = only_function(&module);
    let clause = function
        .generic_parameters()
        .expect("the generic parameter clause should be preserved");

    assert_eq!(clause.left_angle().text(), "<");
    assert_eq!(clause.right_angle().text(), ">");
    assert_eq!(clause.parameters().len(), 4);
    assert_eq!(clause.comma_tokens().len(), 4);
    assert_eq!(clause.parameters()[0].name().text(), "T");
    assert!(clause.parameters()[0].annotation().is_none());

    let integer_annotation = clause.parameters()[1]
        .annotation()
        .expect("N should retain its written annotation");
    assert_eq!(integer_annotation.colon().text(), ":");
    assert_identifier(integer_annotation.expression(), "Int");

    let type_annotation = clause.parameters()[2]
        .annotation()
        .expect("Element should retain its written annotation");
    assert_identifier(type_annotation.expression(), "Type");

    let compound_annotation = clause.parameters()[3]
        .annotation()
        .expect("Constraint should retain its compound annotation");
    let ExpressionSyntax::GenericApplication(kind_application) = compound_annotation.expression()
    else {
        panic!("the generic-parameter annotation should use ordinary postfix syntax");
    };
    let ExpressionSyntax::MemberAccess(kind_member) = kind_application.base() else {
        panic!("the annotation's generic base should preserve member access");
    };
    assert_eq!(kind_member.member().text(), "Kind");
    assert_identifier(&kind_application.arguments()[0], "Type");

    assert_identifier(
        function.parameters().parameters()[0]
            .type_expression()
            .expect("an ordinary parameter should retain its annotation"),
        "T",
    );
    assert_identifier(
        function
            .return_type()
            .expect("the function should have a result annotation")
            .type_expression(),
        "Element",
    );
}

#[test]
fn function_annotations_use_the_ordinary_postfix_expression_syntax() {
    let module = parse_module(
        "func transform(value: Schema.Types.Row<4, Int32>) -> Result<Int32>.Value { return value }\n",
    );
    let function = only_function(&module);
    let parameter_type = function.parameters().parameters()[0]
        .type_expression()
        .expect("an ordinary parameter should retain its annotation");

    let ExpressionSyntax::GenericApplication(row_application) = parameter_type else {
        panic!("the parameter annotation should be a generic application");
    };
    let ExpressionSyntax::MemberAccess(row_member) = row_application.base() else {
        panic!("the generic base should be an ordinary member-access expression");
    };
    assert_eq!(row_member.member().text(), "Row");
    assert_eq!(row_application.arguments().len(), 2);
    assert!(matches!(
        row_application.arguments()[0],
        ExpressionSyntax::IntegerLiteral(_)
    ));
    assert_identifier(&row_application.arguments()[1], "Int32");

    let ExpressionSyntax::MemberAccess(result_member) = function
        .return_type()
        .expect("the function should have a result annotation")
        .type_expression()
    else {
        panic!("the result annotation should be an ordinary member-access expression");
    };
    assert_eq!(result_member.member().text(), "Value");
    assert!(matches!(
        result_member.base(),
        ExpressionSyntax::GenericApplication(_)
    ));
}

#[test]
fn ordinary_non_generic_function_syntax_is_unchanged() {
    let module = parse_module("func add(left: Int32, right: Int32) -> Int32 { return 0 }\n");
    let function = only_function(&module);

    assert!(function.generic_parameters().is_none());
    assert_eq!(function.name().text(), "add");
    assert_eq!(function.parameters().parameters().len(), 2);
    assert_eq!(function.parameters().comma_tokens().len(), 1);
    assert_eq!(
        function.parameters().parameters()[0]
            .colon()
            .expect("an ordinary parameter should retain its colon")
            .text(),
        ":"
    );
    assert_identifier(
        function.parameters().parameters()[0]
            .type_expression()
            .expect("an ordinary parameter should retain its annotation"),
        "Int32",
    );
    assert_identifier(
        function.parameters().parameters()[1]
            .type_expression()
            .expect("an ordinary parameter should retain its annotation"),
        "Int32",
    );
    assert_identifier(
        function
            .return_type()
            .expect("the function should have a result annotation")
            .type_expression(),
        "Int32",
    );
    assert_eq!(function.body().statements().len(), 1);
}

#[test]
fn generic_application_preserves_type_value_and_empty_argument_lists() {
    let module = parse_module("alias Row = Array<4, Int32,>\nalias Unit = Tuple<>\n");
    let [DeclarationSyntax::Alias(row), DeclarationSyntax::Alias(unit)] = module.declarations()
    else {
        panic!("the module should contain the two aliases");
    };

    let ExpressionSyntax::GenericApplication(row_application) = row.value() else {
        panic!("Row should preserve a generic application");
    };
    assert_identifier(row_application.base(), "Array");
    assert_eq!(row_application.left_angle().text(), "<");
    assert_eq!(row_application.right_angle().text(), ">");
    assert_eq!(row_application.arguments().len(), 2);
    assert_eq!(row_application.comma_tokens().len(), 2);
    assert!(matches!(
        row_application.arguments()[0],
        ExpressionSyntax::IntegerLiteral(_)
    ));
    assert_identifier(&row_application.arguments()[1], "Int32");
    assert_eq!(row_application.span(), row.value().span());

    let ExpressionSyntax::GenericApplication(unit_application) = unit.value() else {
        panic!("Unit should preserve an empty generic application");
    };
    assert_identifier(unit_application.base(), "Tuple");
    assert!(unit_application.arguments().is_empty());
    assert!(unit_application.comma_tokens().is_empty());
}

#[test]
fn generic_application_preserves_a_contextual_signed_integer_argument() {
    let module = parse_module("alias Previous = Offset<-1>\n");
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias");
    };
    let ExpressionSyntax::GenericApplication(application) = alias.value() else {
        panic!("the alias should preserve a generic application");
    };
    let [ExpressionSyntax::PrefixOperator(argument)] = application.arguments() else {
        panic!("the generic argument should preserve standard prefix-minus syntax");
    };
    let ExpressionSyntax::IntegerLiteral(magnitude) = argument.operand() else {
        panic!("the signed argument should retain its unsigned magnitude token");
    };

    assert_eq!(application.left_angle().text(), "<");
    assert_eq!(argument.operator().text(), "-");
    assert_eq!(magnitude.token().text(), "1");
    assert_eq!(application.right_angle().text(), ">");
}

#[test]
fn contextual_closer_leaves_adjacent_punctuation_for_the_enclosing_construct() {
    let module = parse_module("alias Element: Factory<Type>=Int32\n");
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias");
    };
    let annotation = alias
        .annotation()
        .expect("the alias should preserve its annotation");
    let ExpressionSyntax::GenericApplication(application) = annotation.expression() else {
        panic!("the annotation should preserve a generic application");
    };

    assert_eq!(application.right_angle().text(), ">");
    assert_eq!(alias.equals().text(), "=");
    assert_eq!(
        application.right_angle().span().end(),
        alias.equals().span().start()
    );
    assert_eq!(
        application.right_angle().token_index(),
        alias.equals().token_index()
    );
    assert_eq!(application.right_angle().origin().fragment_start(), 0);
    assert_eq!(application.right_angle().origin().fragment_end(), 1);
    assert_eq!(alias.equals().origin().fragment_start(), 1);
    assert_eq!(alias.equals().origin().fragment_end(), 2);
}

#[test]
fn generic_application_and_member_access_compose_left_to_right() {
    let module = parse_module("alias F = Foo<Int32>.Bar<4>.someFunc\n");
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias");
    };

    let ExpressionSyntax::MemberAccess(some_func) = alias.value() else {
        panic!("the outer postfix operation should be member access");
    };
    assert_eq!(some_func.member().text(), "someFunc");

    let ExpressionSyntax::GenericApplication(bar_application) = some_func.base() else {
        panic!("Bar should be specialized before someFunc is selected");
    };
    assert!(matches!(
        bar_application.arguments(),
        [ExpressionSyntax::IntegerLiteral(_)]
    ));

    let ExpressionSyntax::MemberAccess(bar_member) = bar_application.base() else {
        panic!("Bar should be selected from the specialized Foo base");
    };
    assert_eq!(bar_member.dot().text(), ".");
    assert_eq!(bar_member.member().text(), "Bar");

    let ExpressionSyntax::GenericApplication(foo_application) = bar_member.base() else {
        panic!("Foo should be specialized before Bar is selected");
    };
    assert_identifier(foo_application.base(), "Foo");
    assert_identifier(&foo_application.arguments()[0], "Int32");
}

#[test]
fn adjacent_nested_closers_retain_maximal_munch_origin_and_exact_subspans() {
    let text = "alias Matrix = Array<3, Array<5, Int32>>\n";
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("nested-generics.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let raw_closer = lexed
        .tokens()
        .iter()
        .find(|token| lexed.lexeme_info(token.raw_token()).text() == ">>")
        .expect("the lexer should retain one maximal-munch closer token");
    let raw_closer_span = raw_closer.raw_token().span();
    assert!(matches!(
        lexed.lexeme_info(raw_closer.raw_token()).kind(),
        LexemeKind::Token(TokenKind::Operator)
    ));
    assert_eq!(raw_closer_span.len(), 2);

    let chunks = lace_literate::chunk_code_block(&lexed);
    let module = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect("nested generic applications should parse");
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias");
    };
    let ExpressionSyntax::GenericApplication(outer) = alias.value() else {
        panic!("the alias value should be the outer application");
    };
    let ExpressionSyntax::GenericApplication(inner) = &outer.arguments()[1] else {
        panic!("the second argument should be the inner application");
    };
    let inner_closer = inner.right_angle();
    let outer_closer = outer.right_angle();

    assert_eq!(inner_closer.text(), ">");
    assert_eq!(outer_closer.text(), ">");
    assert_eq!(inner_closer.span().len(), 1);
    assert_eq!(outer_closer.span().len(), 1);
    assert_eq!(inner_closer.span().start(), raw_closer_span.start());
    assert_eq!(inner_closer.span().end(), outer_closer.span().start());
    assert_eq!(outer_closer.span().end(), raw_closer_span.end());
    assert_eq!(inner_closer.token_index(), outer_closer.token_index());
    assert_eq!(inner_closer.origin().fragment_start(), 0);
    assert_eq!(inner_closer.origin().fragment_end(), 1);
    assert_eq!(outer_closer.origin().fragment_start(), 1);
    assert_eq!(outer_closer.origin().fragment_end(), 2);
    assert_eq!(inner.span().end(), inner_closer.span().end());
    assert_eq!(outer.span().end(), outer_closer.span().end());
}

#[test]
fn malformed_generic_lists_report_the_precise_unexpected_position() {
    assert_parse_error_at("func bad<>(value: Int32) {}\n", ">");
    assert_parse_error_at("func bad<T:>(value: T) {}\n", ">");
    assert_parse_error_at("func bad<T U>(value: T) {}\n", "U");
    assert_parse_error_at("func bad<T(value: T) {}\n", "(");
    assert_parse_error_at("alias Bad = Array<, Int32>\n", ",");
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function declaration");
    };

    function
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };

    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_parse_error_at(text: &str, unexpected: &str) {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("malformed-generic.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let error = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect_err("the malformed generic syntax should be rejected");
    let expected_start = if unexpected.is_empty() {
        text.trim_end_matches(char::is_whitespace).len()
    } else {
        text.find(unexpected)
            .expect("the unexpected spelling should occur in the test source")
    };

    assert_eq!(
        error.diagnostic().primary().span().start().offset(),
        expected_start
    );
    assert_eq!(
        error.diagnostic().primary().span().end().offset(),
        expected_start + unexpected.len()
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("generic-syntax-contract.lace", text);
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
        .expect("test source should parse as a module")
}
