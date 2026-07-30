//! Black-box semantic contracts for direct synchronous `inout` calls.
//!
//! A direct `inout` parameter is part of callable identity and requires an
//! explicit marker at every call. Checking retains the exact writable place;
//! it neither reads the place nor inserts a value conversion. Generic
//! inference therefore treats the argument type as an equality constraint,
//! while overload matching can distinguish value and `inout` operation
//! families before conversion ranking.
//!
//! Exclusive access begins as each argument is prepared from left to right and
//! ends when the synchronous call returns. Different unique roots prove
//! spatial disjointness directly; fixed-Array projections may additionally use
//! unequal compile-time indices. Any other potentially overlapping place, or a
//! later argument access to an earlier active place, is rejected. The inventory
//! is call-local, so sequential calls may reuse the same place.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{
    check_module, CheckedProgram, HIRCallArgument, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRPlaceRootIdentity, HIRStatement, ParameterPassingMode,
    SemanticError,
};

// ## Exact Place Retention

#[test]
fn an_inout_parameter_is_a_writable_place_and_the_call_retains_its_root() {
    let source = "func set(value: inout Int32) -> Unit {\n\
                      value = 7\n\
                      return\n\
                  }\n\
                  func caller() -> Int32 {\n\
                      var value: Int32 = 1\n\
                      set(inout value)\n\
                      return value\n\
                  }\n";
    let checked = check(source);
    let set = ordinary_function_named(&checked, "set");
    let [parameter] = set.parameters() else {
        panic!("set should retain its one parameter");
    };
    assert_eq!(parameter.passing_mode(), ParameterPassingMode::Inout);
    let [HIRStatement::Assignment(assignment), HIRStatement::Return(_)] = set.body().statements()
    else {
        panic!("set should write its parameter and return");
    };
    assert_eq!(
        assignment
            .destination()
            .root_inout_parameter()
            .expect("the assignment should remain rooted in the inout parameter")
            .declaration(),
        parameter.declaration(),
    );

    let caller = ordinary_function_named(&checked, "caller");
    let [HIRStatement::Binding(binding), HIRStatement::Expression(statement), HIRStatement::Return(_)] =
        caller.body().statements()
    else {
        panic!("caller should bind, call, and return");
    };
    let call = as_call(statement.expression());
    let [HIRCallArgument::Inout(argument)] = call.arguments() else {
        panic!("the call should retain one inout place operand");
    };
    assert_eq!(
        argument.place().root_identity(),
        HIRPlaceRootIdentity::Local(
            binding
                .pattern()
                .introduced_local()
                .expect("the binding should introduce value")
                .id(),
        ),
    );
    assert_eq!(span_text(argument.marker_span(), source), "inout");
}

#[test]
fn generic_inference_uses_exact_inout_type_identity() {
    let checked = check(
        "func assign<T>(destination: inout T, source: T) -> Unit {\n\
             destination = source\n\
             return\n\
         }\n\
         func caller() -> Int32 {\n\
             var value: Int32 = 1\n\
             assign(inout value, 9)\n\
             return value\n\
         }\n",
    );
    let call = expression_call_at(ordinary_function_named(&checked, "caller"), 1);
    let [HIRCallArgument::Inout(destination), HIRCallArgument::Value(source)] = call.arguments()
    else {
        panic!("generic assign should retain an inout place and a value");
    };

    assert_eq!(destination.place().stored_type(), checked.types().int32());
    assert_eq!(source.checked_type(), checked.types().int32());
}

#[test]
fn an_aggregate_projection_keeps_its_inout_parameter_root() {
    let checked = check(
        "struct Pair { var left: Int32\n var right: Int32 }\n\
         func set_left(pair: inout Pair) -> Unit {\n\
             pair.left = 7\n\
             return\n\
         }\n\
         func caller(input: Pair) -> Int32 {\n\
             var pair = input\n\
             set_left(inout pair)\n\
             return pair.left\n\
         }\n",
    );
    let set_left = ordinary_function_named(&checked, "set_left");
    let [HIRStatement::Assignment(assignment), HIRStatement::Return(_)] =
        set_left.body().statements()
    else {
        panic!("set_left should update one field and return");
    };
    assert!(
        assignment.destination().root_inout_parameter().is_some(),
        "projecting a field must not erase the caller-owned root",
    );
}

#[test]
fn a_wrapper_may_forward_two_distinct_inout_parameter_roots() {
    let checked = check(
        "func swap(left: inout Int32, right: inout Int32) -> Unit { return }\n\
         func relay(left: inout Int32, right: inout Int32) -> Unit {\n\
             swap(inout left, inout right)\n\
             return\n\
         }\n",
    );
    let relay = ordinary_function_named(&checked, "relay");
    let call = expression_call_at(relay, 0);
    let [HIRCallArgument::Inout(left), HIRCallArgument::Inout(right)] = call.arguments() else {
        panic!("relay should forward two inout parameter places");
    };

    assert_ne!(
        left.place().root_identity(),
        right.place().root_identity(),
        "different incoming borrow parameters are unique roots",
    );
    assert!(matches!(
        left.place().root_identity(),
        HIRPlaceRootIdentity::InoutParameter(_),
    ));
    assert!(matches!(
        right.place().root_identity(),
        HIRPlaceRootIdentity::InoutParameter(_),
    ));
}

#[test]
fn value_and_inout_overloads_are_distinct_and_marker_selected() {
    let checked = check(
        "func inspect(value: Int32) -> Int32 { return 1 }\n\
         func inspect(value: inout Int32) -> Int32 { return value }\n\
         func caller() -> Int32 {\n\
             var value: Int32 = 4\n\
             return inspect(inout value)\n\
         }\n",
    );
    let call = returned_call(ordinary_function_named(&checked, "caller"));
    let [HIRCallArgument::Inout(_)] = call.arguments() else {
        panic!("the explicit marker should select the inout overload");
    };
    let signature = checked
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function)
                if function.declaration_content() == call.callee().content() =>
            {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .expect("the selected inspect declaration should remain in HIR");
    assert_eq!(
        signature.parameters()[0].passing_mode(),
        ParameterPassingMode::Inout,
    );
}

// ## Call-Site Contract Diagnostics

#[test]
fn the_marker_must_exactly_match_the_selected_parameter_mode() {
    for (source, expected) in [
        (
            "func take(value: inout Int32) -> Unit { return }\n\
             func bad() -> Unit { var value: Int32 = 0\n take(value)\n return }\n",
            "missing `inout` argument marker",
        ),
        (
            "func take(value: Int32) -> Unit { return }\n\
             func bad() -> Unit { var value: Int32 = 0\n take(inout value)\n return }\n",
            "unexpected `inout` argument marker",
        ),
    ] {
        assert_diagnostic_contains(&check_error(source), expected);
    }
}

#[test]
fn marker_mismatch_diagnostics_retain_the_decisive_source_extent() {
    let missing_source = "func take(value: inout Int32) -> Unit { return }\n\
                          func bad() -> Unit {\n\
                              var value: Int32 = 0\n\
                              take(value)\n\
                              return\n\
                          }\n";
    let missing = check_error(missing_source);
    let missing = missing
        .diagnostics()
        .iter()
        .find(|diagnostic| diagnostic.message() == "missing `inout` argument marker")
        .expect("missing-marker checking should retain its focused diagnostic");
    assert_eq!(span_text(missing.primary().span(), missing_source), "value");

    let unexpected_source = "func take(value: Int32) -> Unit { return }\n\
                             func bad() -> Unit {\n\
                                 var value: Int32 = 0\n\
                                 take(inout value)\n\
                                 return\n\
                             }\n";
    let unexpected = check_error(unexpected_source);
    let unexpected = unexpected
        .diagnostics()
        .iter()
        .find(|diagnostic| diagnostic.message() == "unexpected `inout` argument marker")
        .expect("unexpected-marker checking should retain its focused diagnostic");
    assert_eq!(
        span_text(unexpected.primary().span(), unexpected_source),
        "inout",
    );
}

#[test]
fn inout_rejects_values_read_only_places_and_implicit_conversions() {
    for (source, expected) in [
        (
            "func take(value: inout Int32) -> Unit { return }\n\
             func bad() -> Unit { take(inout 1)\n return }\n",
            "must designate a writable place",
        ),
        (
            "func take(value: inout Int32) -> Unit { return }\n\
             func bad() -> Unit { let value: Int32 = 1\n take(inout value)\n return }\n",
            "must be writable",
        ),
        (
            "func take(value: inout Int32) -> Unit { return }\n\
             func bad() -> Unit { var value: Int = 1\n take(inout value)\n return }\n",
            "type must exactly match",
        ),
    ] {
        assert_diagnostic_contains(&check_error(source), expected);
    }
}

#[test]
fn a_poisoned_inout_operand_does_not_cascade_into_a_place_diagnostic() {
    for source in [
        "func take(value: inout Int32) -> Unit { return }\n\
         func bad() -> Unit { take(inout unknown)\n return }\n",
        "func take(value: inout Int32) -> Unit { return }\n\
         func take<T>(value: inout T) -> Unit { return }\n\
         func bad() -> Unit { take(inout unknown)\n return }\n",
    ] {
        let error = check_error(source);
        assert_eq!(
            error.diagnostics().len(),
            1,
            "a poisoned operand should retain only its originating diagnostic: {:#?}",
            error.diagnostics(),
        );
        assert_diagnostic_contains(&error, "unknown name `unknown`");
    }
}

// ## Synchronous Exclusivity

#[test]
fn two_different_unique_roots_are_admitted_but_one_shared_root_is_rejected() {
    check(
        "func swap(left: inout Int32, right: inout Int32) -> Unit { return }\n\
         func good() -> Unit {\n\
             var left: Int32 = 1\n\
             var right: Int32 = 2\n\
             swap(inout left, inout right)\n\
             return\n\
         }\n",
    );

    let error = check_error(
        "func swap(left: inout Int32, right: inout Int32) -> Unit { return }\n\
         func bad() -> Unit {\n\
             var value: Int32 = 1\n\
             swap(inout value, inout value)\n\
             return\n\
         }\n",
    );
    assert_diagnostic_contains(&error, "not proven disjoint");
}

#[test]
fn a_later_value_argument_may_not_access_an_active_inout_root() {
    let error = check_error(
        "func update(destination: inout Int32, source: Int32) -> Unit { return }\n\
         func bad() -> Unit {\n\
             var value: Int32 = 1\n\
             update(inout value, value)\n\
             return\n\
         }\n",
    );

    assert_diagnostic_contains(&error, "later argument conflicts");
}

#[test]
fn a_nested_later_value_expression_may_not_access_an_active_inout_root() {
    let error = check_error(
        "func inspect(value: Int32) -> Int32 { return value }\n\
         func update(destination: inout Int32, source: Int32) -> Unit { return }\n\
         func bad() -> Unit {\n\
             var value: Int32 = 1\n\
             update(inout value, inspect(value))\n\
             return\n\
         }\n",
    );

    assert_diagnostic_contains(&error, "later argument conflicts");
}

#[test]
fn sequential_calls_may_reuse_the_same_place() {
    check(
        "func touch(value: inout Int32) -> Unit { return }\n\
         func good() -> Unit {\n\
             var value: Int32 = 1\n\
             touch(inout value)\n\
             touch(inout value)\n\
             return\n\
         }\n",
    );
}

// ## Deliberately Narrow Declaration Surface

#[test]
fn receivers_requirements_and_implementation_members_reject_inout_for_now() {
    for (source, expected) in [
        (
            "func mutate(this: inout Int32) -> Unit { return }\n",
            "a `this` parameter cannot use the `inout` mode",
        ),
        (
            "interface Mutable {\n\
                 func mutate(value: inout Int32) -> Unit\n\
             }\n",
            "interface requirement declarations do not support `inout`",
        ),
        (
            "struct Box {}\n\
             implement Box {\n\
                 func mutate(value: inout Int32) -> Unit { return }\n\
             }\n",
            "implementation member declarations do not support `inout`",
        ),
        (
            "precedence Addition { associativity: left }\n\
             infix operator %% : Addition\n\
             infix func %%(left: inout Int32, right: Int32) -> Int32 { return left }\n",
            "operator functions do not support `inout`",
        ),
        (
            "foreign(\"C\", symbol: \"mutate\") unsafe func mutate(value: inout Int32);\n",
            "foreign function declarations do not support `inout`",
        ),
    ] {
        assert_diagnostic_contains(&check_error(source), expected);
    }
}

// ## Public-Boundary Helpers

fn check(source: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module())
        .expect("the valid direct-inout fixture should check")
}

fn check_error(source: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), source);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid direct-inout fixture should be diagnosed")
}

fn assert_diagnostic_contains(error: &SemanticError, expected: &str) {
    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message().contains(expected)
                || diagnostic.primary().message().contains(expected)
                || diagnostic
                    .secondary_labels()
                    .iter()
                    .any(|label| label.message().contains(expected))
        }),
        "expected a diagnostic containing {expected:?}, got {:#?}",
        error.diagnostics(),
    );
}

fn ordinary_function_named<'program>(
    program: &'program CheckedProgram,
    expected: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain ordinary function {expected:?}"))
}

fn expression_call_at(function: &HIRFunction, ordinal: usize) -> &HIRCallExpression {
    let HIRStatement::Expression(statement) = &function.body().statements()[ordinal] else {
        panic!("statement {ordinal} should be an expression statement");
    };
    as_call(statement.expression())
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let HIRStatement::Return(statement) = function
        .body()
        .statements()
        .last()
        .expect("the fixture should return")
    else {
        panic!("the fixture should end in a return");
    };
    as_call(strip_identity_coercions(statement.expression()))
}

fn as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture expression should be a direct call");
    };
    call
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        expression = coercion.operand();
    }
    expression
}

fn span_text(span: lace_source::Span, source: &str) -> &str {
    &source[span.start().offset()..span.end().offset()]
}
