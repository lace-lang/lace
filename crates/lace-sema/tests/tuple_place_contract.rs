//! Public semantic contracts for structural tuple-element places.
//!
//! These fixtures exercise positional projection through local-rooted places.
//! Projection preserves the place rather than reading the tuple when an
//! assignment consumer needs storage. Each structural edge retains its exact
//! ordinal, base type, selected element type, and source evidence alongside any
//! surrounding nominal-field edges. Tuple edges do not introduce their own
//! mutability: writability flows from the root and is restricted only by an
//! immutable nominal field on the path.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::{Diagnostic, Label};
use lace_sema::{
    check_module, CheckedProgram, HIRAssignmentStatement, HIRDeclaration, HIRExpression,
    HIRFunction, HIRPlace, HIRStatement, SemanticError, TypeConvertibilityWitness,
};
use lace_source::Span;

#[test]
fn mixed_tuple_and_nominal_edges_retain_exact_writable_place_evidence() {
    let source = "struct Leaf { var value: Int32 }\n\
                  struct Envelope { var payload: Tuple<Unit, Leaf> }\n\
                  func update(input: Envelope, replacement: Int32) -> Int32 {\n\
                      var local = input\n\
                      local.payload.1.value = replacement\n\
                      local.payload.0 = ()\n\
                      return local.payload.1.value\n\
                  }\n";
    let checked = check(source);
    let function = function_named(&checked, "update");
    let value_assignment = assignment_at(function, 1);
    let unit_assignment = assignment_at(function, 2);
    let value_place = projected_destination(value_assignment);
    let [payload, element, value] = value_place.projections() else {
        panic!("the nested destination should retain field, tuple, and field edges");
    };
    let payload = payload
        .as_stored_field()
        .expect("the first edge should select Envelope.payload");
    let element = element
        .as_tuple_element()
        .expect("the middle edge should select tuple element one");
    let value = value
        .as_stored_field()
        .expect("the terminal edge should select Leaf.value");

    assert!(value_place.capabilities().is_readable());
    assert!(value_place.capabilities().is_writable());
    assert_eq!(value_place.stored_type(), checked.types().int32());
    assert_eq!(
        value_assignment.value().checked_type(),
        checked.types().int32()
    );
    assert_span_text(value_place.span(), source, "local.payload.1.value");
    assert_span_text(payload.member_span(), source, "payload");
    assert_eq!(element.ordinal(), 1);
    assert_span_text(element.member_span(), source, "1");
    assert_eq!(element.stored_type(), value.base_type());
    assert_span_text(value.member_span(), source, "value");

    let unit_place = projected_destination(unit_assignment);
    let [payload, element] = unit_place.projections() else {
        panic!("the Unit destination should retain its field and tuple edges");
    };
    assert!(payload.as_stored_field().is_some());
    let element = element
        .as_tuple_element()
        .expect("the terminal edge should select tuple element zero");
    assert_eq!(element.ordinal(), 0);
    assert_eq!(element.stored_type(), checked.types().unit());
    assert!(matches!(
        strip_identity_coercions(unit_assignment.value()),
        HIRExpression::Unit(_)
    ));
}

#[test]
fn a_tuple_element_place_supplies_the_rhs_type_without_reading_the_destination() {
    let source = "func update(input: Tuple<Int32, Unit>, replacement: Int32) -> Int32 {\n\
                      var local = input\n\
                      local.0 = replacement\n\
                      local.1 = ()\n\
                      return local.0\n\
                  }\n";
    let checked = check(source);
    let function = function_named(&checked, "update");
    for (index, ordinal, expected_type) in [
        (1, 0, checked.types().int32()),
        (2, 1, checked.types().unit()),
    ] {
        let assignment = assignment_at(function, index);
        let place = projected_destination(assignment);
        let [projection] = place.projections() else {
            panic!("a direct tuple destination should retain one structural edge");
        };
        let projection = projection
            .as_tuple_element()
            .expect("the direct destination should select a tuple element");
        assert_eq!(projection.ordinal(), ordinal);
        assert_eq!(place.stored_type(), expected_type);
        assert_eq!(assignment.value().checked_type(), expected_type);
    }
}

#[test]
fn immutable_roots_and_nominal_fields_remain_tuple_path_write_barriers() {
    let cases = [
        (
            "func bad(input: Tuple<Int32, Unit>) -> Unit { let local = input\nlocal.0 = missing_rhs\nreturn }\n",
            "cannot assign through immutable local `local`",
            "local",
            None,
        ),
        (
            "struct Envelope { let payload: Tuple<Int32, Unit> }\nfunc bad(input: Envelope) -> Unit { var local = input\nlocal.payload.0 = missing_rhs\nreturn }\n",
            "cannot assign through immutable field `payload`",
            "payload",
            Some("payload"),
        ),
    ];

    for (source, message, primary, secondary) in cases {
        let error = check_error(source);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.message(), message);
        assert_label_text(diagnostic.primary(), source, primary);
        match secondary {
            Some(expected) => {
                let [label] = diagnostic.secondary_labels() else {
                    panic!("an immutable field should identify its declaration");
                };
                assert_label_text(label, source, expected);
            }
            None => assert!(diagnostic.secondary_labels().is_empty()),
        }
    }
}

#[test]
fn value_bases_and_wrong_replacements_receive_focused_assignment_diagnostics() {
    let value_bases = [
        "func bad(input: Tuple<Int32, Unit>) -> Unit { input.0 = missing_rhs\nreturn }\n",
        "func make() -> Tuple<Int32, Unit> { return (0, ()) }\nfunc bad() -> Unit { make().0 = missing_rhs\nreturn }\n",
    ];
    for source in value_bases {
        let error = check_error(source);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(
            diagnostic.message(),
            "assignment destination must be a writable place"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this aggregate projection starts from a value rather than a place"
        );
    }

    let wrong_type =
        "func bad(input: Tuple<Int32, Unit>) -> Unit { var local = input\nlocal.0 = ()\nreturn }\n";
    let error = check_error(wrong_type);
    let diagnostic = only_diagnostic(&error);
    assert_eq!(diagnostic.message(), "expected `Int32`, found `Unit`");
    assert_label_text(diagnostic.primary(), wrong_type, "()");
}

fn projected_destination(assignment: &HIRAssignmentStatement) -> &lace_sema::HIRProjectedPlace {
    let HIRPlace::Projected(place) = assignment.destination() else {
        panic!("the assignment destination should retain an aggregate path");
    };
    place
}

fn assignment_at(function: &HIRFunction, index: usize) -> &HIRAssignmentStatement {
    let Some(HIRStatement::Assignment(assignment)) = function.body().statements().get(index) else {
        panic!("statement {index} should be an assignment");
    };
    assignment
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

fn check(source: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module())
        .expect("the valid tuple-place fixture should check")
}

fn check_error(source: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid tuple-place fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one tuple-place defect should produce one focused diagnostic");
    };
    diagnostic
}

fn assert_span_text(span: Span, source: &str, expected: &str) {
    let start = span.start().offset();
    let end = span.end().offset();
    assert_eq!(&source[start..end], expected);
}

fn assert_label_text(label: &Label, source: &str, expected: &str) {
    assert_span_text(label.span(), source, expected);
}
