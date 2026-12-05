//! Semantic contracts for local tuple destructuring.
//!
//! A tuple pattern decomposes one checked initializer by element ordinal.
//! Named leaves introduce local places in source order, each with its own
//! identity and its element's canonical type. Wildcards introduce no places.
//!
//! Nested patterns follow the same scope and mutability rules as flat patterns.
//! Diagnostics label the offending subpattern, ascription, or name.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{
    check_module, dump_hir_program, CheckedProgram, HIRBindingPattern, HIRDeclaration,
    HIRExpression, HIRFunction, HIRStatement, LocalBindingMutability, SemanticError,
};
use lace_source::Span;

#[test]
fn tuple_binding_publishes_typed_source_order_names_and_discards_wildcards() {
    let source = "func unpack(value: Tuple<Int32, Unit, Int32>) -> Int32 {\n\
                      let (left, _, right): Tuple<Int32, Unit, Int32> = value\n\
                      return right\n\
                  }\n";
    let checked = check(source);
    let function = function_named(&checked, "unpack");
    let [HIRStatement::Binding(binding), HIRStatement::Return(returned)] =
        function.body().statements()
    else {
        panic!("unpack should retain its binding and return")
    };
    let HIRBindingPattern::Tuple(tuple) = binding.pattern() else {
        panic!("the checked binding should retain one tuple pattern")
    };
    let [HIRBindingPattern::Named(left), HIRBindingPattern::Wildcard { .. }, HIRBindingPattern::Named(right)] =
        tuple.elements()
    else {
        panic!("the tuple pattern should preserve named and wildcard leaves")
    };

    assert_eq!(tuple.checked_type(), binding.initializer().checked_type());
    assert_eq!(
        binding.pattern().span().start().offset(),
        source.find("(left").unwrap()
    );
    assert_eq!(
        binding.pattern().span().end().offset(),
        source.find(" = value").unwrap(),
        "the checked pattern span includes its whole-pattern ascription"
    );
    assert_eq!(left.name(), "left");
    assert_eq!(left.stored_type(), checked.types().int32());
    assert_eq!(left.id().ordinal(), 0);
    assert_eq!(right.name(), "right");
    assert_eq!(right.stored_type(), checked.types().int32());
    assert_eq!(right.id().ordinal(), 1);
    assert_eq!(left.id().owner(), function.declaration());
    assert_eq!(right.id().owner(), function.declaration());
    assert_eq!(left.mutability(), LocalBindingMutability::Immutable);
    assert_eq!(right.mutability(), LocalBindingMutability::Immutable);
    let hir_dump = dump_hir_program(&checked);
    assert!(
        hir_dump.contains(
            "binding tuple : Tuple<Int32, Unit, Int32>\n\
             \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}let left local#0 : Int32\n\
             \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}binding _\n\
             \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}let right local#1 : Int32\n\
             \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}\u{20}initializer"
        ),
        "the HIR dump should separate tuple structure from the initializer:\n{hir_dump}"
    );

    let HIRExpression::PlaceRead(read) = strip_identity_coercion(returned.expression()) else {
        panic!("the return should read the right-hand local place")
    };
    assert_eq!(
        read.place()
            .as_local()
            .expect("right should be an unprojected local")
            .binding(),
        right.id()
    );
}

#[test]
fn mutable_tuple_leaves_are_independent_local_places() {
    let checked = check(
        "func mutate(value: Tuple<Int32, Int32>) -> Int32 {\n\
             var (left, right) = value\n\
             left = right\n\
             return left\n\
         }\n",
    );
    let function = function_named(&checked, "mutate");
    let HIRStatement::Binding(binding) = &function.body().statements()[0] else {
        panic!("mutate should begin with its tuple binding")
    };
    let HIRBindingPattern::Tuple(tuple) = binding.pattern() else {
        panic!("the checked binding should retain one tuple pattern")
    };
    let [HIRBindingPattern::Named(left), HIRBindingPattern::Named(right)] = tuple.elements() else {
        panic!("the tuple should introduce both mutable leaves")
    };

    assert_eq!(left.mutability(), LocalBindingMutability::Mutable);
    assert_eq!(right.mutability(), LocalBindingMutability::Mutable);
    assert!(left.capabilities().is_writable());
    assert!(right.capabilities().is_writable());
    assert_ne!(left.id(), right.id());
}

#[test]
fn one_pattern_introduces_all_names_only_after_its_initializer() {
    let source = "func invalid() -> Int32 {\n\
                      let (left, right) = (left, right)\n\
                      return 0\n\
                  }\n";
    let module = StandardKernelModule::parse(file!(), source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("neither tuple leaf should be visible in its initializer");

    assert_eq!(error.diagnostics().len(), 2);
    for (diagnostic, name) in error.diagnostics().iter().zip(["left", "right"]) {
        assert_eq!(
            diagnostic.message(),
            format!("use of local binding `{name}` before its introduction")
        );
    }
}

#[test]
fn failed_initializers_publish_ordered_recovery_for_every_named_leaf() {
    let source = "func invalid() -> Int32 {\n\
                      let (number, flag): Tuple<Int32, Bool> = missing\n\
                      let _: Int32 = number\n\
                      let _: Bool = flag\n\
                      return number\n\
                  }\n";
    let module = StandardKernelModule::parse(file!(), source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the missing initializer should remain the only source error");
    let [diagnostic] = error.diagnostics() else {
        panic!("ordered typed recovery should prevent later name and type cascades")
    };

    assert_eq!(diagnostic.message(), "unknown name `missing`");
    assert!(
        error.diagnostics().iter().all(|diagnostic| {
            !diagnostic.message().contains("unknown name `number`")
                && !diagnostic.message().contains("unknown name `flag`")
                && !diagnostic.message().contains("cannot convert")
        }),
        "each leaf should publish its own source-order tuple element type"
    );
}

#[test]
fn tuple_shape_and_same_pattern_duplicate_failures_are_focused() {
    assert_error(
        "func invalid() { let (left, right) = 1 }\n",
        "tuple binding pattern requires a tuple initializer",
    );
    assert_error(
        "func invalid(value: Tuple<Int32, Int32, Int32>) { let (left, right) = value }\n",
        "tuple binding pattern has the wrong number of elements",
    );
    assert_error(
        "func invalid(value: Tuple<Int32, Int32>) { let (value, value) = value }\n",
        "duplicate local binding `value`",
    );
}

#[test]
fn tuple_duplicates_retain_the_actual_active_binding_as_their_origin() {
    let source = "func invalid(value: Tuple<Int32, Int32>) {\n\
                      let left = 0\n\
                      let (left, left) = value\n\
                  }\n";
    let module = StandardKernelModule::parse(file!(), source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("both tuple leaves repeat the active local");
    let [first_duplicate, second_duplicate] = error.diagnostics() else {
        panic!("each repeated tuple leaf should receive one diagnostic")
    };
    let active_name_start = source.find("left = 0").unwrap();

    for diagnostic in [first_duplicate, second_duplicate] {
        assert_eq!(diagnostic.message(), "duplicate local binding `left`");
        let [origin] = diagnostic.secondary_labels() else {
            panic!("each duplicate should identify the active declaration")
        };
        assert_eq!(origin.message(), "first bound here");
        assert_eq!(origin.span().start().offset(), active_name_start);
        assert_eq!(
            origin.span().end().offset(),
            active_name_start + "left".len()
        );
    }
}

#[test]
fn whole_ascription_types_nested_leaves_in_source_order() {
    let checked = check(
        "func unpack() -> Int32 {\n\
             let (flag, (left, _, right)): Tuple<Bool, Tuple<Int32, Unit, Int32>> = (true, (7, (), 11))\n\
             return right\n\
         }\n",
    );
    let function = function_named(&checked, "unpack");
    let HIRStatement::Binding(binding) = &function.body().statements()[0] else {
        panic!("unpack should begin with its nested tuple binding")
    };
    let locals = binding.pattern().introduced_locals();
    let [flag, left, right] = locals.as_slice() else {
        panic!("the nested pattern should introduce exactly its three named leaves")
    };

    assert_eq!(flag.name(), "flag");
    assert_eq!(flag.stored_type(), checked.types().bool_type());
    assert_eq!(left.name(), "left");
    assert_eq!(left.stored_type(), checked.types().int32());
    assert_eq!(right.name(), "right");
    assert_eq!(right.stored_type(), checked.types().int32());
}

#[test]
fn nested_tuple_shape_errors_label_the_inner_pattern() {
    assert_focused_error(
        "func invalid(value: Tuple<Tuple<Int32, Int32, Int32>, Int32>) {\n\
             let ((left, right), tail) = value\n\
         }\n",
        "tuple binding pattern has the wrong number of elements",
        "(left, right)",
    );
    assert_focused_error(
        "func invalid(value: Tuple<Int32, Int32>) {\n\
             let ((left, right), tail) = value\n\
         }\n",
        "tuple binding pattern requires a tuple-valued element",
        "(left, right)",
    );
}

#[test]
fn duplicate_names_across_nested_branches_label_both_leaves() {
    let source = "func invalid(value: Tuple<Tuple<Int32, Unit>, Tuple<Unit, Int32>>) {\n\
                      let ((repeated, _), (_, repeated)) = value\n\
                  }\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("one repeated name should produce one diagnostic")
    };

    assert_eq!(diagnostic.message(), "duplicate local binding `repeated`");
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("repeated").unwrap(),
        "repeated".len(),
    );
    let [origin] = diagnostic.secondary_labels() else {
        panic!("the diagnostic should identify the first leaf")
    };
    assert_eq!(origin.message(), "first bound here");
    assert_source_extent(
        origin.span(),
        source.find("repeated").unwrap(),
        "repeated".len(),
    );
}

#[test]
fn nested_tuple_names_enter_scope_after_the_initializer() {
    let source = "func invalid() {\n\
                      let ((left, _), right) = ((left, ()), right)\n\
                      let _ = left\n\
                      let _ = right\n\
                  }\n";
    let error = check_error(source);
    let [left_use, right_use] = error.diagnostics() else {
        panic!("both initializer uses should be diagnosed without cascading to later uses")
    };

    let initializer = "((left, ()), right)";
    let initializer_start = source.find(initializer).unwrap();
    for (diagnostic, name) in [(left_use, "left"), (right_use, "right")] {
        assert_eq!(
            diagnostic.message(),
            format!("use of local binding `{name}` before its introduction")
        );
        assert_source_extent(
            diagnostic.primary().span(),
            initializer_start + initializer.find(name).unwrap(),
            name.len(),
        );
    }
}

#[test]
fn nested_let_leaves_are_read_only() {
    let source = "func invalid(value: Tuple<Tuple<Int32, Unit>, Int32>) {\n\
                      let ((left, _), tail) = value\n\
                      left = tail\n\
                  }\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("assigning to a nested `let` leaf should produce one diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "cannot assign to immutable local `left`"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("left = tail").unwrap(),
        "left".len(),
    );
}

#[test]
fn tuple_element_ascriptions_are_rejected_at_any_depth() {
    assert_error(
        "func invalid(value: Tuple<Int32, Int32>) { let (a: Int32, b) = value }\n",
        "tuple-element type ascriptions are not implemented yet",
    );
    assert_focused_error(
        "func invalid(value: Tuple<Tuple<Int32, Unit>, Int32>) {\n\
             let ((left, _): Tuple<Int32, Unit>, tail) = value\n\
         }\n",
        "tuple-element type ascriptions are not implemented yet",
        ": Tuple<Int32, Unit>",
    );
    assert_focused_error(
        "func invalid(value: Tuple<Tuple<Int32, Unit>, Int32>) {\n\
             let ((left: Int32, _), tail) = value\n\
         }\n",
        "tuple-element type ascriptions are not implemented yet",
        ": Int32",
    );
}

fn assert_error(source: &str, expected_message: &str) {
    let error = check_error(source);
    assert!(
        error
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message() == expected_message),
        "expected `{expected_message}`, found {:#?}",
        error.diagnostics()
    );
}

fn assert_focused_error(source: &str, expected_message: &str, primary_text: &str) {
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("expected one diagnostic for this source, found {error:#?}")
    };
    assert_eq!(diagnostic.message(), expected_message);
    assert_source_extent(
        diagnostic.primary().span(),
        source.find(primary_text).unwrap(),
        primary_text.len(),
    );
}

fn assert_source_extent(span: Span, expected_start: usize, expected_length: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_length);
}

fn check_error(source: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module()).expect_err("source should be rejected")
}

fn strip_identity_coercion(expression: &HIRExpression) -> &HIRExpression {
    match expression {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        _ => expression,
    }
}

fn check(source: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module()).expect("source should check")
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
        .find(|function| function.name() == expected_name)
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}
