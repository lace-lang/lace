//! Concrete-syntax contracts for compiler-bound target-facility declarations.
//!
//! Target-owned C and POSIX facilities need inspectable source declarations,
//! but parser recognition is only a claim. These tests require distinct,
//! source-faithful shapes for scalar, pointer, and generic operation roles
//! while keeping the introducer, kind words, and role spellings contextual and
//! semantically uninterpreted.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, ModuleSyntax, TargetFacilityDeclarationKindSyntax,
    TargetFacilityDeclarationSyntax,
};

#[test]
fn scalar_and_pointer_target_roles_have_source_faithful_claims() {
    let source = "target(c_int) type Int;\n\
                  target(c_size) type Size;\n\
                  target(c_raw_pointer) type RawPtr;\n\
                  target(c_pointer) type Ptr<T>;\n\
                  target(posix_ssize) type SSize;\n\
                  target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::TargetFacility(c_int), DeclarationSyntax::TargetFacility(c_size), DeclarationSyntax::TargetFacility(c_raw_ptr), DeclarationSyntax::TargetFacility(c_ptr), DeclarationSyntax::TargetFacility(posix_ssize), DeclarationSyntax::TargetFacility(c_equal)] =
        module.declarations()
    else {
        panic!("the module should retain all six initial target-facility claims");
    };

    assert_source_span(module.span(), source, source.trim_end());
    assert_scalar_type_claim(c_int, source, "c_int", "Int");
    assert_scalar_type_claim(c_size, source, "c_size", "Size");
    assert_scalar_type_claim(c_raw_ptr, source, "c_raw_pointer", "RawPtr");
    assert_scalar_type_claim(posix_ssize, source, "posix_ssize", "SSize");

    assert_prefix(c_ptr, source, "c_pointer");
    let TargetFacilityDeclarationKindSyntax::Type(pointer) = c_ptr.kind() else {
        panic!("c_pointer should retain a target-facility type claim");
    };
    assert_eq!(pointer.type_token().text(), "type");
    assert_eq!(pointer.name().text(), "Ptr");
    let generic_parameters = pointer
        .generic_parameters()
        .expect("C.Ptr should retain its generic binder");
    assert_eq!(generic_parameters.left_angle().text(), "<");
    assert_eq!(generic_parameters.parameters().len(), 1);
    assert_eq!(generic_parameters.parameters()[0].name().text(), "T");
    assert!(generic_parameters.parameters()[0].annotation().is_none());
    assert!(generic_parameters.comma_tokens().is_empty());
    assert_eq!(generic_parameters.right_angle().text(), ">");
    assert_eq!(pointer.terminator().text(), ";");
    assert_source_span(pointer.span(), source, "type Ptr<T>;");

    assert_prefix(c_equal, source, "c_equal");
    let TargetFacilityDeclarationKindSyntax::Function(equal) = c_equal.kind() else {
        panic!("c_equal should retain a target-operation claim");
    };
    let signature = equal.signature();
    assert_eq!(signature.func_token().text(), "func");
    assert_eq!(signature.name().text(), "equal");
    assert_source_span(
        signature.span(),
        source,
        "func equal(left lhs: Int, right rhs: Int) -> Bool",
    );
    let parameters = signature.parameters();
    assert_eq!(parameters.left_parenthesis().text(), "(");
    assert_eq!(parameters.parameters().len(), 2);
    assert_eq!(parameters.comma_tokens()[0].text(), ",");
    assert_eq!(parameters.right_parenthesis().text(), ")");
    assert_eq!(
        parameters.parameters()[0]
            .external_label()
            .expect("left should be the first external label")
            .text(),
        "left"
    );
    assert_eq!(parameters.parameters()[0].internal_name().text(), "lhs");
    assert_identifier(
        parameters.parameters()[0]
            .type_expression()
            .expect("left should retain its type term"),
        "Int",
    );
    assert_eq!(
        parameters.parameters()[1]
            .external_label()
            .expect("right should be the second external label")
            .text(),
        "right"
    );
    assert_eq!(parameters.parameters()[1].internal_name().text(), "rhs");
    assert_identifier(
        parameters.parameters()[1]
            .type_expression()
            .expect("right should retain its type term"),
        "Int",
    );
    assert_eq!(signature.return_type().arrow().text(), "->");
    assert_identifier(signature.return_type().type_expression(), "Bool");
    assert_eq!(equal.terminator().text(), ";");
}

#[test]
fn generic_target_operations_preserve_the_shared_binder_and_parameter_syntax() {
    let source = "target(c_region) func region<N: Int>(from source: Array<N, Byte>) -> Unit;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::TargetFacility(declaration)] = module.declarations() else {
        panic!("the module should retain one generic target-operation claim");
    };
    assert_prefix(declaration, source, "c_region");
    let TargetFacilityDeclarationKindSyntax::Function(operation) = declaration.kind() else {
        panic!("the generic operation should retain a target-facility function claim");
    };
    let signature = operation.signature();
    assert_eq!(signature.name().text(), "region");
    let generic_parameters = signature
        .generic_parameters()
        .expect("the target operation should retain its generic binder");
    let [count] = generic_parameters.parameters() else {
        panic!("the target operation should retain exactly one generic binder");
    };
    assert_eq!(count.name().text(), "N");
    assert_identifier(
        count
            .annotation()
            .expect("the generic count should retain its classifier")
            .expression(),
        "Int",
    );
    let [parameter] = signature.parameters().parameters() else {
        panic!("the target operation should retain exactly one runtime parameter");
    };
    assert_eq!(
        parameter
            .external_label()
            .expect("the source parameter should retain its external label")
            .text(),
        "from",
    );
    assert_eq!(parameter.internal_name().text(), "source");
    assert!(matches!(
        parameter.type_expression(),
        Some(ExpressionSyntax::GenericApplication(_))
    ));
    assert_identifier(signature.return_type().type_expression(), "Unit");
    assert_eq!(operation.terminator().text(), ";");
    assert_source_span(declaration.span(), source, source.trim_end());
}

#[test]
fn token_spans_preserve_trivia_gaps_around_a_generic_target_claim() {
    let source = "target /* prefix gap */ ( c_pointer ) type Ptr /* binder gap */ < T > ;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::TargetFacility(declaration)] = module.declarations() else {
        panic!("the trivia-separated source should remain a target-facility claim");
    };
    let prefix = declaration.prefix();
    assert_source_gap(
        prefix.target_token().span(),
        prefix.left_parenthesis().span(),
        source,
        " /* prefix gap */ ",
    );
    assert_source_gap(
        prefix.left_parenthesis().span(),
        prefix.role().span(),
        source,
        " ",
    );
    assert_source_gap(
        prefix.role().span(),
        prefix.right_parenthesis().span(),
        source,
        " ",
    );

    let TargetFacilityDeclarationKindSyntax::Type(pointer) = declaration.kind() else {
        panic!("the claim should retain its generic type form");
    };
    let generic_parameters = pointer
        .generic_parameters()
        .expect("the generic binder should survive trivia");
    assert_source_gap(
        pointer.name().span(),
        generic_parameters.left_angle().span(),
        source,
        " /* binder gap */ ",
    );
    assert_source_span(declaration.span(), source, source.trim_end());
}

#[test]
fn target_facility_words_remain_contextual_identifiers() {
    let source = "func target(target type: type, type func: type) -> type { return target(target: type, type: func) }\n\
                  target(target) type type<func>;\n\
                  target(func) func target(type: type) -> type;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Function(ordinary), DeclarationSyntax::TargetFacility(target_type), DeclarationSyntax::TargetFacility(target_operation)] =
        module.declarations()
    else {
        panic!("contextual target words should retain their position-specific meanings");
    };

    assert_eq!(ordinary.name().text(), "target");
    let ordinary_parameters = ordinary.parameters().parameters();
    assert_eq!(
        ordinary_parameters[0]
            .external_label()
            .expect("target should remain an external label")
            .text(),
        "target"
    );
    assert_eq!(ordinary_parameters[0].internal_name().text(), "type");
    assert_eq!(
        ordinary_parameters[1]
            .external_label()
            .expect("type should remain an external label")
            .text(),
        "type"
    );
    assert_eq!(ordinary_parameters[1].internal_name().text(), "func");
    let [lace_syntax::StatementSyntax::Return(return_statement)] = ordinary.body().statements()
    else {
        panic!("the ordinary function should retain one return statement");
    };
    let ExpressionSyntax::Call(call) = return_statement
        .expression()
        .expect("the return statement should retain its expression")
    else {
        panic!("target(type) inside a body should remain an ordinary call");
    };
    assert_identifier(call.callee(), "target");
    assert_eq!(
        call.arguments()[0]
            .external_label()
            .expect("target should remain a call-site label")
            .text(),
        "target"
    );
    assert_eq!(
        call.arguments()[1]
            .external_label()
            .expect("type should remain a call-site label")
            .text(),
        "type"
    );

    assert_eq!(target_type.prefix().role().text(), "target");
    let TargetFacilityDeclarationKindSyntax::Type(target_type) = target_type.kind() else {
        panic!("the second declaration should be a target type claim");
    };
    assert_eq!(target_type.name().text(), "type");
    assert_eq!(
        target_type
            .generic_parameters()
            .expect("the target type should retain its binder")
            .parameters()[0]
            .name()
            .text(),
        "func"
    );

    assert_eq!(target_operation.prefix().role().text(), "func");
    let TargetFacilityDeclarationKindSyntax::Function(target_operation) = target_operation.kind()
    else {
        panic!("the third declaration should be a target operation claim");
    };
    assert_eq!(target_operation.signature().name().text(), "target");
    assert_eq!(
        target_operation.signature().parameters().parameters()[0]
            .internal_name()
            .text(),
        "type"
    );
}

#[test]
fn malformed_target_facility_heads_and_contracts_fail_at_the_offending_token() {
    for (source, message, offending) in [
        (
            "target role) type Int;",
            "expected `(` after `target`",
            "role",
        ),
        ("target[role] type Int;", "expected `(` after `target`", "["),
        ("target() type Int;", "expected target-facility role", ")"),
        ("target(0) type Int;", "expected target-facility role", "0"),
        (
            "target(role type Int;",
            "expected `)` after target-facility role",
            "type",
        ),
        (
            "target(role] type Int;",
            "expected `)` after target-facility role",
            "]",
        ),
        (
            "target(role) struct Int {}",
            "expected a target-facility declaration kind",
            "struct",
        ),
        (
            "target(role) unsafe func operation() -> Unit;",
            "expected a target-facility declaration kind",
            "unsafe",
        ),
        (
            "target(role) type ;",
            "expected target-facility type name",
            ";",
        ),
        (
            "target(role) type true;",
            "built-in literal `true` cannot be used as the target-facility type name",
            "true",
        ),
        (
            "target(c_pointer) type Ptr<>;",
            "expected a generic parameter",
            ">",
        ),
        (
            "target(c_pointer) type Ptr<T;",
            "expected closing generic parameter angle",
            ";",
        ),
        (
            "target(c_pointer) type Ptr<T> where T: Type;",
            "expected `;` after target-facility declaration",
            "where",
        ),
        ("target(role) func ;", "expected target-operation name", ";"),
        (
            "target(role) func operation;",
            "expected opening parameter parenthesis",
            ";",
        ),
        (
            "target(role) func operation() Unit;",
            "expected `->`",
            "Unit",
        ),
        (
            "target(role) func operation() -> ;",
            "expected an expression",
            ";",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }
}

#[test]
fn target_facility_forms_require_top_level_bodyless_placement_and_a_semicolon() {
    for (source, message, offending) in [
        (
            "target(role) type Int {}",
            "expected `;` after target-facility declaration",
            "{",
        ),
        (
            "target(role) func operation() -> Unit {}",
            "expected `;` after target-facility declaration",
            "{",
        ),
        (
            "target(role) type Int\nfunc next() -> Unit {}",
            "expected `;` after target-facility declaration",
            "func",
        ),
        (
            "implement Unit { target(role) type Hidden; }",
            "expected a declaration",
            "target",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }
}

fn assert_scalar_type_claim(
    declaration: &TargetFacilityDeclarationSyntax,
    source: &str,
    expected_role: &str,
    expected_name: &str,
) {
    assert_prefix(declaration, source, expected_role);
    let TargetFacilityDeclarationKindSyntax::Type(carrier) = declaration.kind() else {
        panic!("{expected_role} should retain a target-facility type claim");
    };
    assert_eq!(carrier.type_token().text(), "type");
    assert_eq!(carrier.name().text(), expected_name);
    assert!(carrier.generic_parameters().is_none());
    assert_eq!(carrier.terminator().text(), ";");
    assert_source_span(
        declaration.span(),
        source,
        &format!("target({expected_role}) type {expected_name};"),
    );
}

fn assert_prefix(declaration: &TargetFacilityDeclarationSyntax, source: &str, expected_role: &str) {
    let prefix = declaration.prefix();
    assert_eq!(prefix.target_token().text(), "target");
    assert_eq!(prefix.left_parenthesis().text(), "(");
    assert_eq!(prefix.role().text(), expected_role);
    assert_eq!(prefix.right_parenthesis().text(), ")");
    assert_source_span(prefix.span(), source, &format!("target({expected_role})"));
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
    let error =
        parse_module_result(source).expect_err("the malformed target-facility syntax should fail");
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
    parse_module_result(source).expect("the target-facility syntax contract should parse")
}

fn parse_module_result(source_text: &str) -> Result<ModuleSyntax, lace_syntax::ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("target-facility-syntax-contract.lace", source_text);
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
