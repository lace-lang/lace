//! Black-box semantic contracts for structural tuple values.
//!
//! Parenthesized tuple syntax and the named `Tuple<...>` type spelling meet at
//! one canonical identity. Checked HIR then preserves construction order and
//! positional selections directly, without borrowing nominal struct or stored-
//! field identities. These contracts observe that semantic boundary before
//! later lowering chooses any physical representation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::Diagnostic;
use lace_sema::{
    check_module, CheckedProgram, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement,
    SemanticError, TypeConvertibilityWitness,
};

const TUPLE_TYPE: &str = "Tuple<Int32, Unit, Int32>";

#[test]
fn parenthesized_and_named_forms_share_one_ordered_structural_type() {
    let source = format!(
        "func make() -> (Int32, Unit, Int32) {{\n\
             return (20, (), 3)\n\
         }}\n\
         func relay(value: {TUPLE_TYPE}) -> (Int32, Unit, Int32) {{ return value }}\n"
    );
    let checked = check(&source);
    let make = function_named(&checked, "make");
    let relay = function_named(&checked, "relay");

    assert_eq!(make.return_type(), relay.return_type());
    assert_eq!(relay.parameters()[0].checked_type(), make.return_type());
    let tuple = checked
        .types()
        .tuple_type_data(make.return_type())
        .expect("the nonempty return type should be one structural tuple");
    assert_eq!(
        tuple.elements(),
        &[
            checked.types().int32(),
            checked.types().unit(),
            checked.types().int32(),
        ],
    );

    let HIRExpression::Tuple(construction) = strip_identity_coercions(returned_expression(make))
    else {
        panic!("the parenthesized value should retain dedicated tuple construction HIR");
    };
    assert_eq!(construction.checked_type(), make.return_type());
    let [first, marker, last] = construction.elements() else {
        panic!("the checked tuple should retain its three ordered elements");
    };
    assert!(matches!(
        strip_identity_coercions(first),
        HIRExpression::IntegerLiteral(_)
    ));
    assert!(matches!(
        strip_identity_coercions(marker),
        HIRExpression::Unit(_)
    ));
    assert!(matches!(
        strip_identity_coercions(last),
        HIRExpression::IntegerLiteral(_)
    ));
    assert_eq!(first.checked_type(), checked.types().int32());
    assert_eq!(last.checked_type(), checked.types().int32());
}

#[test]
fn authenticated_named_construction_covers_zero_singleton_and_larger_products() {
    let source = "func zero() -> Tuple<> { return Tuple() }\n\
                  func one() -> Tuple<Int32> { return Tuple(20) }\n\
                  func pair() -> (Int32, Int32) { return Tuple(20, 3) }\n";
    let checked = check(source);

    let zero = strip_identity_coercions(returned_expression(function_named(&checked, "zero")));
    assert!(matches!(zero, HIRExpression::Unit(_)));
    assert_eq!(
        function_named(&checked, "zero").return_type(),
        checked.types().unit()
    );

    let HIRExpression::Tuple(one) =
        strip_identity_coercions(returned_expression(function_named(&checked, "one")))
    else {
        panic!("named singleton construction should retain tuple HIR");
    };
    assert_eq!(one.elements().len(), 1);
    assert_eq!(
        checked
            .types()
            .tuple_type_data(one.checked_type())
            .expect("the singleton is a distinct structural tuple")
            .elements(),
        &[checked.types().int32()]
    );

    let HIRExpression::Tuple(pair) =
        strip_identity_coercions(returned_expression(function_named(&checked, "pair")))
    else {
        panic!("named pair construction should retain tuple HIR");
    };
    assert_eq!(pair.elements().len(), 2);
    assert_eq!(
        pair.elements()
            .iter()
            .map(HIRExpression::checked_type)
            .collect::<Vec<_>>(),
        vec![checked.types().int32(), checked.types().int32()]
    );
}

#[test]
fn named_tuple_construction_rejects_external_argument_labels() {
    let source = "func bad(value: Int32) -> Tuple<Int32> { return Tuple(value: value) }\n";
    let error = check_error(source);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "tuple construction arguments are positional"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "remove this external label and preserve argument order"
    );
    assert_label_text(diagnostic.primary().span(), source, "value: value");
}

#[test]
fn positional_projection_retains_the_selected_ordinal_and_element_type() {
    let source = format!(
        "func first(value: {TUPLE_TYPE}) -> Int32 {{ return value.0 }}\n\
         func marker(value: {TUPLE_TYPE}) -> Unit {{ return value.1 }}\n\
         func last(value: {TUPLE_TYPE}) -> Int32 {{ return value.2 }}\n"
    );
    let checked = check(&source);

    for (name, expected_ordinal, expected_type) in [
        ("first", 0, checked.types().int32()),
        ("marker", 1, checked.types().unit()),
        ("last", 2, checked.types().int32()),
    ] {
        let HIRExpression::TupleElementProjection(projection) =
            strip_identity_coercions(returned_expression(function_named(&checked, name)))
        else {
            panic!("`{name}` should return one checked tuple-element projection");
        };
        assert_eq!(projection.ordinal(), expected_ordinal);
        assert_eq!(projection.checked_type(), expected_type);
        assert!(matches!(
            projection.base(),
            HIRExpression::ParameterReference(_)
        ));
        assert_label_text(
            projection.member_span(),
            &source,
            &expected_ordinal.to_string(),
        );
    }
}

#[test]
fn invalid_positional_members_diagnose_at_the_written_ordinal() {
    let out_of_range = format!("func bad(value: {TUPLE_TYPE}) -> Int32 {{ return value.3 }}\n");
    let error = check_error(&out_of_range);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "tuple element index 3 is out of range for 3 elements"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this tuple has elements 0 through 2"
    );
    assert_label_text(diagnostic.primary().span(), &out_of_range, "3");

    let non_tuple = "func bad(value: Int32) -> Int32 { return value.0 }\n";
    let error = check_error(non_tuple);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "positional member access requires a tuple value"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this base has non-tuple type `Int32`"
    );
    assert_label_text(diagnostic.primary().span(), non_tuple, "value");
}

#[test]
fn empty_and_huge_tuple_indices_are_language_level_range_errors() {
    let empty = "func bad(value: Unit) -> Int32 { return value.0 }\n";
    let error = check_error(empty);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "tuple element index 0 is out of range for 0 elements"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the empty tuple has no elements"
    );
    assert_label_text(diagnostic.primary().span(), empty, "0");

    let huge_ordinal = "999999999999999999999999999999999999999999999999999999999999";
    let huge =
        format!("func bad(value: {TUPLE_TYPE}) -> Int32 {{ return value.{huge_ordinal} }}\n");
    let error = check_error(&huge);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        format!("tuple element index {huge_ordinal} is out of range for 3 elements")
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this tuple has elements 0 through 2"
    );
    assert_label_text(diagnostic.primary().span(), &huge, huge_ordinal);
}

#[test]
fn unresolved_or_type_valued_children_are_diagnosed_without_partial_tuple_hir() {
    let unresolved = "func bad() { let value = ([], 1) }\n";
    let error = check_error(unresolved);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_label_text(diagnostic.primary().span(), unresolved, "[]");

    let nested_context = "func bad() -> (Int32, Int32) { return (([], 1), 2) }\n";
    let error = check_error(nested_context);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_label_text(diagnostic.primary().span(), nested_context, "[]");

    let type_valued = "func bad<T : Type>() { let value = (T, 1) }\n";
    let error = check_error(type_valued);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(
        diagnostic.message(),
        "tuple values require data-valued elements"
    );
    assert_label_text(diagnostic.primary().span(), type_valued, "T");
}

fn check(source: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module())
        .expect("the valid tuple semantic fixture should check")
}

fn check_error(source: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid tuple semantic fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one tuple defect should produce one focused diagnostic");
    };
    diagnostic
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    statement.expression()
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}

fn assert_label_text(span: lace_source::Span, source: &str, expected: &str) {
    let start = span.start().offset();
    let end = span.end().offset();
    assert_eq!(&source[start..end], expected);
}
