//! Concrete-syntax contracts for compiler-bound Core type roles.
//!
//! A declaration such as `core(array_type) type Array<N: Int, T>;`
//! gives ordinary Core source an inspectable place to claim a compiler-known
//! structural type-family role. Parsing preserves that claim; it does not
//! authenticate the source, interpret the role, or grant the declared name
//! special meaning. These contracts therefore concentrate on a narrow,
//! lossless, bodyless CST shape which later semantic validation can combine
//! with trusted provenance.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax};

#[test]
fn a_core_type_role_preserves_its_prefix_binder_terminator_and_spans() {
    let source =
        "core /* prefix gap */ ( array_type ) type Array /* binder gap */ < N: Int, T, > ;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::CoreType(declaration)] = module.declarations() else {
        panic!("the module should retain one compiler-bound Core type claim");
    };

    assert_source_span(module.span(), source, source.trim_end());
    assert_source_span(declaration.span(), source, source.trim_end());

    let prefix = declaration.prefix();
    assert_eq!(prefix.core_token().text(), "core");
    assert_eq!(prefix.left_parenthesis().text(), "(");
    assert_eq!(prefix.role().text(), "array_type");
    assert_eq!(prefix.right_parenthesis().text(), ")");
    assert_source_span(
        prefix.span(),
        source,
        "core /* prefix gap */ ( array_type )",
    );
    assert_source_gap(
        prefix.core_token().span(),
        prefix.left_parenthesis().span(),
        source,
        " /* prefix gap */ ",
    );

    let type_claim = declaration.type_claim();
    assert_eq!(type_claim.type_token().text(), "type");
    assert_eq!(type_claim.name().text(), "Array");
    assert_eq!(type_claim.terminator().text(), ";");
    assert_source_span(
        type_claim.span(),
        source,
        "type Array /* binder gap */ < N: Int, T, > ;",
    );

    let parameters = type_claim
        .generic_parameters()
        .expect("Array should retain its written generic binder");
    assert_source_gap(
        type_claim.name().span(),
        parameters.left_angle().span(),
        source,
        " /* binder gap */ ",
    );
    assert_eq!(parameters.left_angle().text(), "<");
    assert_eq!(parameters.parameters().len(), 2);
    assert_eq!(parameters.comma_tokens().len(), 2);
    assert_eq!(parameters.right_angle().text(), ">");

    assert_eq!(parameters.parameters()[0].name().text(), "N");
    let count_annotation = parameters.parameters()[0]
        .annotation()
        .expect("the count parameter should preserve its `Int` annotation");
    assert_eq!(count_annotation.colon().text(), ":");
    assert_identifier(count_annotation.expression(), "Int");

    assert_eq!(parameters.parameters()[1].name().text(), "T");
    assert!(
        parameters.parameters()[1].annotation().is_none(),
        "the source-faithful binder should preserve the element parameter's omitted `Type` classifier"
    );
}

#[test]
fn core_type_words_remain_contextual_outside_the_module_level_claim() {
    let source = "func core(type role: type) -> type { return core(type: role) }\n\
                  core(core) type type<role>;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Function(ordinary), DeclarationSyntax::CoreType(claim)] =
        module.declarations()
    else {
        panic!("Core claim words should retain their position-specific meanings");
    };

    assert_eq!(ordinary.name().text(), "core");
    assert_eq!(
        ordinary.parameters().parameters()[0]
            .external_label()
            .expect("type should remain an ordinary external label")
            .text(),
        "type"
    );
    assert_eq!(
        ordinary.parameters().parameters()[0].internal_name().text(),
        "role"
    );
    let [lace_syntax::StatementSyntax::Return(return_statement)] = ordinary.body().statements()
    else {
        panic!("the ordinary function should retain its return statement");
    };
    let ExpressionSyntax::Call(call) = return_statement
        .expression()
        .expect("the return statement should retain its expression")
    else {
        panic!("core(type: role) inside a body should remain an ordinary call");
    };
    assert_identifier(call.callee(), "core");

    assert_eq!(claim.prefix().role().text(), "core");
    assert_eq!(claim.type_claim().name().text(), "type");
    let parameters = claim
        .type_claim()
        .generic_parameters()
        .expect("the contextual type name should retain its binder");
    assert_eq!(parameters.parameters()[0].name().text(), "role");
    assert!(parameters.parameters()[0].annotation().is_none());
}

#[test]
fn malformed_core_type_claims_fail_at_the_offending_token() {
    for (source, message, offending) in [
        (
            "core array_type) type Array<N: Int, T>;",
            "expected `(` after `core`",
            "array_type",
        ),
        (
            "core[array_type] type Array<N: Int, T>;",
            "expected `(` after `core`",
            "[",
        ),
        ("core() type Array<N: Int, T>;", "expected Core role", ")"),
        ("core(0) type Array<N: Int, T>;", "expected Core role", "0"),
        (
            "core(role type Array<N: Int, T>;",
            "expected `)` after Core role",
            "type",
        ),
        (
            "core(array_type] type Array<N: Int, T>;",
            "expected `)` after Core role",
            "]",
        ),
        (
            "core(array_type) struct Array {}",
            "expected contextual `type` after this Core prefix",
            "struct",
        ),
        (
            "core(array_type) func Array() -> Type;",
            "expected contextual `type` after this Core prefix",
            "func",
        ),
        ("core(array_type) type ;", "expected Core type name", ";"),
        (
            "core(array_type) type true;",
            "built-in literal `true` cannot be used as the Core type name",
            "true",
        ),
        (
            "core(array_type) type Array<>;",
            "expected a generic parameter",
            ">",
        ),
        (
            "core(array_type) type Array<N: Int, T;",
            "expected closing generic parameter angle",
            ";",
        ),
        (
            "core(array_type) type Array<N: Int, T> where T: Type;",
            "expected `;` after Core type declaration",
            "where",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }
}

#[test]
fn core_type_claims_require_top_level_bodyless_placement_and_a_semicolon() {
    for (source, message, offending) in [
        (
            "core(array_type) type Array<N: Int, T> {}",
            "expected `;` after Core type declaration",
            "{",
        ),
        (
            "core(array_type) type Array<N: Int, T>\nfunc next() -> Unit {}",
            "expected `;` after Core type declaration",
            "func",
        ),
        (
            "implement Unit { core(array_type) type Array<N: Int, T>; }",
            "expected a declaration",
            "core",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };
    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_source_gap(left: Span, right: Span, complete_source: &str, expected_gap: &str) {
    assert_eq!(
        &complete_source[left.end().offset()..right.start().offset()],
        expected_gap
    );
}

fn assert_source_span(span: Span, complete_source: &str, expected_text: &str) {
    let expected_start = complete_source
        .find(expected_text)
        .expect("the expected span text should occur in the complete source");
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_text.len());
}

fn assert_parse_error(source: &str, expected_message: &str, offending_text: &str) {
    let error = parse_module_result(source).expect_err("the malformed Core syntax should fail");
    assert_eq!(error.diagnostic().message(), expected_message);

    let offending_start = source
        .find(offending_text)
        .expect("the offending text should occur in the source");
    assert_eq!(
        error.diagnostic().primary().span().start().offset(),
        offending_start
    );
    assert_eq!(
        error.diagnostic().primary().span().end().offset(),
        offending_start + offending_text.len()
    );
}

fn parse_module(source: &str) -> ModuleSyntax {
    parse_module_result(source).expect("the Core type syntax contract should parse")
}

fn parse_module_result(source_text: &str) -> Result<ModuleSyntax, lace_syntax::ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("core-type-declaration-syntax-contract.lace", source_text);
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
