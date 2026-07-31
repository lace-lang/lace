//! Black-box contracts for fixed-array values and their structural count.
//!
//! Bracket literals elaborate through the exact compiler-authenticated
//! `Core.Array` family. Context fixes both cardinality and element type, while
//! a context-free nonempty literal independently synthesizes every child and
//! requires one canonical data type. Checked HIR preserves source evaluation
//! order, retains `.count`'s base, and records an index selection's complete
//! Array/count/element/index and bounds evidence. No semantic step expands an
//! array into fields or chooses a physical layout.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, check_semantic_program, CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, HIRArrayBoundsEvidence, HIRCallExpression,
    HIRDeclaration, HIRExpression, HIRFunction, HIRPlaceProjection, HIRStatement,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticError, SemanticProgramCheckError, SemanticProgramInput,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn nonempty_literals_infer_one_compact_array_type_without_peer_context() {
    let checked = check(
        "func infer() -> Unit {\n\
             let value = [1, 2]\n\
             return\n\
         }\n",
    );
    let HIRExpression::Array(array) =
        strip_identity_coercions(binding_initializer(function_named(&checked, "infer"), 0))
    else {
        panic!("a nonempty literal should publish dedicated Array HIR");
    };

    assert_array_type(&checked, array.checked_type(), 2, checked.types().int());
    assert_eq!(array.elements().len(), 2);
    assert!(array
        .elements()
        .iter()
        .all(|element| element.checked_type() == checked.types().int()));
}

#[test]
fn nested_literals_preserve_source_order_and_recursive_array_identity() {
    let checked = check(
        "func matrix() -> Unit {\n\
             let value = [[1, 2], [3, 4]]\n\
             return\n\
         }\n",
    );
    let HIRExpression::Array(outer) =
        strip_identity_coercions(binding_initializer(function_named(&checked, "matrix"), 0))
    else {
        panic!("the matrix should retain an outer Array node");
    };
    let [first, second] = outer.elements() else {
        panic!("the outer literal should retain both rows");
    };
    let (HIRExpression::Array(first), HIRExpression::Array(second)) = (
        strip_identity_coercions(first),
        strip_identity_coercions(second),
    ) else {
        panic!("both rows should retain inner Array nodes");
    };

    assert_eq!(first.checked_type(), second.checked_type());
    assert_array_type(&checked, first.checked_type(), 2, checked.types().int());
    assert_array_type(&checked, outer.checked_type(), 2, first.checked_type());
}

#[test]
fn a_context_free_array_literal_infers_one_compound_generic_argument() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Unit {\n\
             let _ = identity([1, 2])\n\
             return\n\
         }\n",
    );
    let call = expression_as_call(binding_initializer(function_named(&checked, "caller"), 0));
    let inferred = only_inferred_type_argument(&checked, call);
    let [argument] = call.arguments() else {
        panic!("identity should retain its one selected argument");
    };
    let HIRExpression::Array(argument) = argument.value() else {
        panic!("selected contextual materialization should retain Array HIR");
    };

    assert_array_type(&checked, inferred, 2, checked.types().int());
    assert_eq!(argument.checked_type(), inferred);
    assert_eq!(call.checked_type(), inferred);
}

#[test]
fn expected_result_evidence_precedes_default_derived_array_inference() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Array<1, Int32> { return identity([1]) }\n",
    );
    let call = expression_as_call(returned_expression(function_named(&checked, "caller")));
    let inferred = only_inferred_type_argument(&checked, call);
    let [argument] = call.arguments() else {
        panic!("identity should retain its one selected argument");
    };
    let HIRExpression::Array(argument) = strip_identity_coercions(argument.value()) else {
        panic!("result-guided materialization should retain Array HIR");
    };

    assert_array_type(&checked, inferred, 1, checked.types().int32());
    assert_eq!(argument.checked_type(), inferred);
    assert_eq!(
        argument.elements()[0].checked_type(),
        checked.types().int32()
    );
    assert_eq!(call.checked_type(), inferred);
}

#[test]
fn nondefault_structural_evidence_precedes_default_fallback_in_either_argument_order() {
    for arguments in ["[narrow_value], [1]", "[1], [narrow_value]"] {
        let checked = check(&format!(
            "func combine<T>(left: T, right: T) -> Int32 {{ return 0 }}\n\
             func caller(narrow_value: Int32) -> Unit {{\n\
                 let _ = combine({arguments})\n\
                 return\n\
             }}\n",
        ));
        let call = expression_as_call(binding_initializer(function_named(&checked, "caller"), 0));
        let inferred = only_inferred_type_argument(&checked, call);
        let [left, right] = call.arguments() else {
            panic!("combine should retain both selected arguments");
        };

        assert_array_type(&checked, inferred, 1, checked.types().int32());
        for argument in [left, right] {
            let HIRExpression::Array(array) = strip_identity_coercions(argument.value()) else {
                panic!("both selected arguments should retain Array HIR");
            };
            assert_eq!(array.checked_type(), inferred);
            assert_eq!(array.elements()[0].checked_type(), checked.types().int32());
        }
        assert_eq!(call.checked_type(), checked.types().int32());
    }
}

#[test]
fn default_derived_array_evidence_remains_the_fixed_result_fallback() {
    let checked = check(
        "func consume<T>(value: T) -> Int32 { return 0 }\n\
         func caller() -> Int32 { return consume([1]) }\n",
    );
    let call = expression_as_call(returned_expression(function_named(&checked, "caller")));
    let inferred = only_inferred_type_argument(&checked, call);
    let [argument] = call.arguments() else {
        panic!("consume should retain its one selected argument");
    };
    let HIRExpression::Array(argument) = strip_identity_coercions(argument.value()) else {
        panic!("fallback materialization should retain Array HIR");
    };

    assert_array_type(&checked, inferred, 1, checked.types().int());
    assert_eq!(argument.checked_type(), inferred);
    assert_eq!(argument.elements()[0].checked_type(), checked.types().int());
    assert_eq!(call.checked_type(), checked.types().int32());
}

#[test]
fn nested_structural_literals_infer_one_recursive_generic_identity() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Unit {\n\
             let _ = identity([(1, true), (2, false)])\n\
             return\n\
         }\n",
    );
    let call = expression_as_call(binding_initializer(function_named(&checked, "caller"), 0));
    let inferred = only_inferred_type_argument(&checked, call);
    let outer = checked
        .types()
        .array_type_data(inferred)
        .expect("the inferred generic argument should retain outer Array identity");
    let element = checked
        .types()
        .tuple_type_data(outer.element())
        .expect("the inferred Array element should retain nested tuple identity");
    let [argument] = call.arguments() else {
        panic!("identity should retain its one selected argument");
    };
    let HIRExpression::Array(argument) = argument.value() else {
        panic!("selected contextual materialization should retain outer Array HIR");
    };

    assert_eq!(normal_count(outer.count()), 2);
    assert_eq!(
        element.elements(),
        &[checked.types().int(), checked.types().bool_type()],
    );
    assert_eq!(argument.checked_type(), inferred);
    assert!(argument
        .elements()
        .iter()
        .all(|element| matches!(element, HIRExpression::Tuple(_))));
}

#[test]
fn contextual_literals_check_exact_count_and_each_element_type() {
    let checked = check(
        "func pair() -> Array<2, Int32> { return [20, 3] }\n\
         func empty() -> Array<0, Int32> { return [] }\n",
    );

    let HIRExpression::Array(pair) =
        strip_identity_coercions(returned_expression(function_named(&checked, "pair")))
    else {
        panic!("the contextual pair should retain Array construction HIR");
    };
    assert_array_type(&checked, pair.checked_type(), 2, checked.types().int32());
    assert!(pair
        .elements()
        .iter()
        .all(|element| element.checked_type() == checked.types().int32()));

    let HIRExpression::Array(empty) =
        strip_identity_coercions(returned_expression(function_named(&checked, "empty")))
    else {
        panic!("context should complete an empty Array literal");
    };
    assert_array_type(&checked, empty.checked_type(), 0, checked.types().int32());
    assert!(empty.elements().is_empty());
}

#[test]
fn repeated_arrays_retain_one_checked_element_and_one_compile_time_count() {
    let checked = check(
        "func zero() -> Array<0, Int32> { return [1; 0] }\n\
         func one() -> Array<1, Int32> { return [2; 1] }\n\
         func large() -> Array<256, Int> { return [3; 256] }\n\
         func nested() -> Array<3, Array<2, Int>> { return [[4; 2]; 3] }\n\
         func generic<N: Int>(value: Int32) -> Array<N, Int32> { return [value; N] }\n",
    );

    for (name, count, element_type) in [
        ("zero", 0, checked.types().int32()),
        ("one", 1, checked.types().int32()),
        ("large", 256, checked.types().int()),
    ] {
        let HIRExpression::RepeatedArray(array) =
            strip_identity_coercions(returned_expression(function_named(&checked, name)))
        else {
            panic!("`{name}` should retain dedicated repeated-Array HIR");
        };
        assert_array_type(&checked, array.checked_type(), count, element_type);
        assert_eq!(normal_count(array.count()), count);
        assert_eq!(array.element().checked_type(), element_type);
    }

    let HIRExpression::RepeatedArray(outer) =
        strip_identity_coercions(returned_expression(function_named(&checked, "nested")))
    else {
        panic!("the nested fixture should retain the outer repeated-Array operation");
    };
    let HIRExpression::RepeatedArray(inner) = strip_identity_coercions(outer.element()) else {
        panic!("the copied element should retain its own repeated-Array operation");
    };
    assert_eq!(normal_count(outer.count()), 3);
    assert_eq!(normal_count(inner.count()), 2);

    let HIRExpression::RepeatedArray(generic) =
        strip_identity_coercions(returned_expression(function_named(&checked, "generic")))
    else {
        panic!("a rigid count should retain repeated-Array HIR");
    };
    assert!(matches!(generic.count(), CompileTimeNormalForm::Neutral(_)));
}

#[test]
fn repeated_array_counts_and_copyability_are_checked_before_hir_publication() {
    for (source, expected_message) in [
        (
            "func bad() -> Array<2, Int> { return [0; 3] }\n",
            "repeated Array count does not match its destination",
        ),
        (
            "func bad() -> Array<1, Int> { return [0; -1] }\n",
            "Core.Array count must be non-negative",
        ),
        (
            "func bad(count: Int) -> Array<1, Int> { return [0; count] }\n",
            "Core.Array count must be a compile-time `Int`",
        ),
        (
            "func bad<T: Type>(value: T) -> Array<1, T> { return [value; 1] }\n",
            "repeated Array elements must be copyable",
        ),
    ] {
        let error = check_error(source);
        let [diagnostic] = error.diagnostics() else {
            panic!("one invalid repeated Array should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

#[test]
fn repeated_array_copyability_follows_instantiated_nominal_payloads() {
    let checked = check(
        "struct Box<Value> { let value: Value }\n\
         enum Optional<Value> { case Some(Value); case None }\n\
         enum Impossible {}\n\
         enum Selective<Value, Hidden> {\n\
             case Present(Value)\n\
             case Impossible(Impossible, Hidden)\n\
         }\n\
         func boxes(value: Box<Int32>) -> Array<2, Box<Int32>> { return [value; 2] }\n\
         func bytes(value: Byte) -> Array<2, Byte> { return [value; 2] }\n\
         func nested_boxes(value: Box<Box<Int32>>) -> Array<2, Box<Box<Int32>>> {\n\
             return [value; 2]\n\
         }\n\
         func options(value: Optional<Int32>) -> Array<2, Optional<Int32>> {\n\
             return [value; 2]\n\
         }\n\
         func selective<Hidden: Type>(\n\
             value: Selective<Int32, Hidden>\n\
         ) -> Array<2, Selective<Int32, Hidden>> {\n\
             return [value; 2]\n\
         }\n",
    );
    for name in ["boxes", "bytes", "nested_boxes", "options", "selective"] {
        let HIRExpression::RepeatedArray(array) =
            strip_identity_coercions(returned_expression(function_named(&checked, name)))
        else {
            panic!("`{name}` should publish repeated-Array HIR");
        };
        assert_eq!(normal_count(array.count()), 2);
        assert_eq!(
            array.element().checked_type(),
            checked
                .types()
                .array_type_data(array.checked_type())
                .expect("the result should retain authenticated Array structure")
                .element(),
        );
    }

    for source in [
        "struct Box<Value> { let value: Value }\n\
         func bad<Value: Type>(value: Box<Value>) -> Array<2, Box<Value>> {\n\
             return [value; 2]\n\
         }\n",
        "enum Optional<Value> { case Some(Value); case None }\n\
         func bad<Value: Type>(value: Optional<Value>) -> Array<2, Optional<Value>> {\n\
             return [value; 2]\n\
         }\n",
        "struct Recursive<Value> { let next: Recursive<Value> }\n\
         func bad(value: Recursive<Int32>) -> Array<2, Recursive<Int32>> {\n\
             return [value; 2]\n\
         }\n",
        "enum List<Value> { case Cons(Value, List<Value>); case Nil }\n\
         func bad(value: List<Int32>) -> Array<2, List<Int32>> {\n\
             return [value; 2]\n\
         }\n",
        "struct Expanding<Value> { let next: Expanding<(Value, Value)> }\n\
         func bad(value: Expanding<Int32>) -> Array<2, Expanding<Int32>> {\n\
             return [value; 2]\n\
         }\n",
        "enum Expand<Value> { case Stop; case Next(Expand<(Value, Unit)>) }\n\
         func bad(value: Expand<Int32>) -> Array<2, Expand<Int32>> {\n\
             return [value; 2]\n\
         }\n",
    ] {
        let error = check_error(source);
        let [diagnostic] = error.diagnostics() else {
            panic!("one unproved nominal payload should produce one focused diagnostic");
        };
        assert_eq!(
            diagnostic.message(),
            "repeated Array elements must be copyable",
        );
    }
}

#[test]
fn singleton_and_generic_element_literals_preserve_their_context() {
    let checked = check(
        "func singleton(value: Int32) -> Array<1, Int32> { return [value] }\n\
         func pair<T: Type>(left: T, right: T) -> Array<2, T> {\n\
             return [left, right]\n\
         }\n",
    );

    let HIRExpression::Array(singleton) =
        strip_identity_coercions(returned_expression(function_named(&checked, "singleton")))
    else {
        panic!("a singleton should retain one Array construction");
    };
    assert_array_type(
        &checked,
        singleton.checked_type(),
        1,
        checked.types().int32(),
    );
    assert_eq!(singleton.elements().len(), 1);

    let HIRExpression::Array(pair) =
        strip_identity_coercions(returned_expression(function_named(&checked, "pair")))
    else {
        panic!("a generic-element literal should retain one Array construction");
    };
    let array = checked
        .types()
        .array_type_data(pair.checked_type())
        .expect("the generic result should retain authenticated Array identity");
    assert_eq!(normal_count(array.count()), 2);
    assert_eq!(pair.elements().len(), 2);
    assert!(pair
        .elements()
        .iter()
        .all(|element| element.checked_type() == array.element()));
}

#[test]
fn count_projection_retains_its_evaluated_base_and_compile_time_count() {
    let checked = check(
        "struct Counter { let count: Int32 }\n\
         func nominal_count(value: Counter) -> Int32 { return value.count }\n\
         func identity(value: Array<2, Int32>) -> Array<2, Int32> { return value }\n\
         func parameter_count(value: Array<4, Int32>) -> Int { return value.count }\n\
         func local_count() -> Int {\n\
             let values: Array<2, Int> = [1, 2]\n\
             return values.count\n\
         }\n\
         func literal_count() -> Int { return [1, 2].count }\n\
         func call_count() -> Int { return identity([1, 2]).count }\n\
         func generic_count<N: Int, T: Type>(value: Array<N, T>) -> Int {\n\
             return value.count\n\
         }\n",
    );

    let HIRExpression::ArrayCount(parameter_count) = strip_identity_coercions(returned_expression(
        function_named(&checked, "parameter_count"),
    )) else {
        panic!("an Array parameter should admit structural count projection");
    };
    assert_eq!(normal_count(parameter_count.count()), 4);
    assert_eq!(parameter_count.checked_type(), checked.types().int());
    assert_eq!(parameter_count.member_span().len(), "count".len());
    assert!(matches!(
        parameter_count.base().as_value(),
        Some(HIRExpression::ParameterReference(_))
    ));

    let HIRExpression::ArrayCount(local_count) =
        strip_identity_coercions(returned_expression(function_named(&checked, "local_count")))
    else {
        panic!("a local Array place should admit structural count projection");
    };
    assert!(
        local_count.base().as_place().is_some(),
        "counting a local place must not manufacture an aggregate read",
    );

    let HIRExpression::ArrayCount(literal_count) = strip_identity_coercions(returned_expression(
        function_named(&checked, "literal_count"),
    )) else {
        panic!("an Array literal count should retain a projection node");
    };
    assert_eq!(normal_count(literal_count.count()), 2);
    assert!(matches!(
        literal_count.base().as_value(),
        Some(HIRExpression::Array(_))
    ));

    let HIRExpression::ArrayCount(call_count) =
        strip_identity_coercions(returned_expression(function_named(&checked, "call_count")))
    else {
        panic!("a call-result count should retain one projection node");
    };
    assert!(matches!(
        call_count.base().as_value(),
        Some(HIRExpression::Call(_))
    ));

    let HIRExpression::ArrayCount(generic_count) = strip_identity_coercions(returned_expression(
        function_named(&checked, "generic_count"),
    )) else {
        panic!("a rigid-count Array should retain structural count projection");
    };
    assert!(matches!(
        generic_count.count(),
        CompileTimeNormalForm::Neutral(_)
    ));

    assert!(matches!(
        strip_identity_coercions(returned_expression(function_named(
            &checked,
            "nominal_count",
        ))),
        HIRExpression::StoredFieldProjection(_),
    ));
}

#[test]
fn indexing_retains_value_or_place_base_and_complete_bounds_evidence() {
    let checked = check(
        "func literal() -> Int { return [10, 20][1] }\n\
         func local(index: Int) -> Int32 {\n\
             let values: Array<3, Int32> = [1, 2, 3]\n\
             return values[index]\n\
         }\n\
         func parameter(values: Array<4, Int32>, index: Int) -> Int32 {\n\
             return values[index]\n\
         }\n\
         func generic<N: Int, T: Type>(values: Array<N, T>, index: Int) -> T {\n\
             return values[index]\n\
         }\n\
         func generic_known<N: Int, I: Int, T: Type>(values: Array<N, T>) -> T {\n\
             return values[I]\n\
         }\n",
    );

    let HIRExpression::ArrayIndex(literal) =
        strip_identity_coercions(returned_expression(function_named(&checked, "literal")))
    else {
        panic!("a known literal access should retain Array-index HIR");
    };
    assert!(matches!(literal.base(), HIRExpression::Array(_)));
    assert_eq!(normal_count(literal.count()), 2);
    assert_eq!(
        normalized_int_value(literal.normalized_known_index()),
        Some(1),
    );
    assert_eq!(
        literal.bounds_evidence(),
        HIRArrayBoundsEvidence::KnownInBounds,
    );
    assert_eq!(literal.checked_type(), checked.types().int());

    let HIRExpression::PlaceRead(local) =
        strip_identity_coercions(returned_expression(function_named(&checked, "local")))
    else {
        panic!("a local Array access should read one projected place");
    };
    let [HIRPlaceProjection::ArrayElement(local)] = local.place().projections() else {
        panic!("the local read should retain one Array element edge");
    };
    assert_eq!(normal_count(local.count()), 3);
    assert!(local.normalized_known_index().is_none());
    assert_eq!(
        local.bounds_evidence(),
        HIRArrayBoundsEvidence::RuntimeGuardRequired,
    );
    assert_eq!(local.index().checked_type(), checked.types().int());
    assert_eq!(local.element_type(), checked.types().int32());

    let HIRExpression::ArrayIndex(parameter) =
        strip_identity_coercions(returned_expression(function_named(&checked, "parameter")))
    else {
        panic!("an Array parameter access should retain its value base");
    };
    assert!(matches!(
        parameter.base(),
        HIRExpression::ParameterReference(_)
    ));
    assert_eq!(
        parameter.bounds_evidence(),
        HIRArrayBoundsEvidence::RuntimeGuardRequired,
    );

    let HIRExpression::ArrayIndex(generic) =
        strip_identity_coercions(returned_expression(function_named(&checked, "generic")))
    else {
        panic!("a rigid-count access should remain available for specialization");
    };
    assert!(matches!(generic.count(), CompileTimeNormalForm::Neutral(_)));
    assert_eq!(
        generic.bounds_evidence(),
        HIRArrayBoundsEvidence::DeferredToSpecialization,
    );

    let HIRExpression::ArrayIndex(generic_known) = strip_identity_coercions(returned_expression(
        function_named(&checked, "generic_known"),
    )) else {
        panic!("a rigid index should retain a specialization-time selection");
    };
    assert!(matches!(
        generic_known.normalized_known_index(),
        Some(CompileTimeNormalForm::Neutral(_))
    ));
    assert_eq!(
        generic_known.bounds_evidence(),
        HIRArrayBoundsEvidence::DeferredToSpecialization,
    );
}

#[test]
fn necessarily_invalid_array_indices_are_source_errors() {
    for (source, expected_message, expected_label) in [
        (
            "func bad(values: Array<3, Int32>) -> Int32 { return values[-1] }\n",
            "array index -1 is out of range for 3 elements",
            "valid indices are 0 through 2",
        ),
        (
            "func bad(values: Array<3, Int32>) -> Int32 { return values[3] }\n",
            "array index 3 is out of range for 3 elements",
            "valid indices are 0 through 2",
        ),
        (
            "func bad(values: Array<0, Int32>, index: Int) -> Int32 { return values[index] }\n",
            "cannot index an empty Array",
            "this Array has no elements",
        ),
        (
            "func bad<N: Int>(values: Array<N, Int32>) -> Int32 { return values[-1] }\n",
            "array index -1 is necessarily out of range",
            "an Array index cannot be negative",
        ),
    ] {
        let error = check_error(source);
        let [diagnostic] = error.diagnostics() else {
            panic!("one necessarily invalid index should produce one diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
        assert_eq!(diagnostic.primary().message(), expected_label);
    }
}

#[test]
fn unreachable_index_operations_do_not_trigger_static_bounds_diagnostics() {
    let checked = check(
        "enum Empty {}\n\
         func unreachable(values: Array<0, Int32>, impossible: Empty) -> Int32 {\n\
             return values[match impossible {}]\n\
         }\n",
    );
    let HIRExpression::ArrayIndex(index) =
        strip_identity_coercions(returned_expression(function_named(&checked, "unreachable")))
    else {
        panic!("the unreachable selection should retain its checked source structure");
    };
    assert_eq!(
        index.bounds_evidence(),
        HIRArrayBoundsEvidence::RuntimeGuardRequired,
        "the vacuous runtime obligation is never emitted after the index diverges",
    );
    assert!(!function_named(&checked, "unreachable")
        .body()
        .control_flow_summary()
        .has_normal_continuation());
}

#[test]
fn array_index_shape_and_type_failures_are_focused() {
    for (source, expected_message) in [
        (
            "func bad(values: Array<2, Int32>) -> Int32 { return values[] }\n",
            "fixed Array indexing requires exactly one index",
        ),
        (
            "func bad(values: Array<2, Int32>) -> Int32 { return values[0, 1] }\n",
            "fixed Array indexing requires exactly one index",
        ),
        (
            "func bad(value: Int32) -> Int32 { return value[0] }\n",
            "fixed Array indexing requires an Array value",
        ),
        (
            "func bad(values: Array<2, Int32>) -> Int32 { return values[true] }\n",
            "expected `Int`, found `Bool`",
        ),
        (
            "func bad(values: Array<2, Int32>) -> Int32 { return values[index: 0] }\n",
            "fixed Array indexing does not accept argument labels",
        ),
    ] {
        let error = check_error(source);
        let [diagnostic] = error.diagnostics() else {
            panic!("one invalid fixed Array subscript should produce one diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

#[test]
fn overload_applicability_uses_literal_cardinality_and_contextual_elements() {
    let checked = check(
        "func choose(value: Array<3, Int32>) -> Int32 { return 3 }\n\
         func choose(value: Array<2, Int32>) -> Int32 { return 2 }\n\
         func use() -> Int32 { return choose([20, 3]) }\n",
    );
    let HIRExpression::Call(call) =
        strip_identity_coercions(returned_expression(function_named(&checked, "use")))
    else {
        panic!("the cardinality-compatible overload should be selected");
    };
    let [call_argument] = call.arguments() else {
        panic!("the selected call should materialize its contextual Array argument");
    };
    let HIRExpression::Array(argument) = call_argument.value() else {
        panic!("the selected call should materialize its contextual Array argument");
    };

    assert_eq!(call.callee_name(), "choose");
    assert_array_type(
        &checked,
        argument.checked_type(),
        2,
        checked.types().int32(),
    );
}

#[test]
fn a_nonarray_destination_converts_an_independently_synthesized_array() {
    let checked = check(
        "implement ImplicitlyConvertibleTo<Unit> for Array<1, Int> {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func adapted() -> Unit { return [1] }\n",
    );
    let HIRExpression::Coercion(conversion) =
        returned_expression(function_named(&checked, "adapted"))
    else {
        panic!("the non-Array return context should retain user-defined conversion HIR");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = conversion.witness() else {
        panic!("the synthesized Array should use the visible user-defined conversion");
    };
    let HIRExpression::Array(array) = strip_identity_coercions(conversion.operand()) else {
        panic!("whole-value conversion should wrap the independently synthesized Array");
    };

    assert_array_type(&checked, array.checked_type(), 1, checked.types().int());
    assert_eq!(witness.source_type(), array.checked_type());
    assert_eq!(witness.destination_type(), checked.types().unit());
    assert_eq!(conversion.checked_type(), checked.types().unit());
    assert!(checked
        .protocols()
        .witness(witness.conformance_witness())
        .is_some());
}

#[test]
fn a_call_candidate_converts_its_compound_array_result() {
    let checked = check(
        "implement ImplicitlyConvertibleTo<Unit> for Array<1, Int> {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func produce() -> Array<1, Int> { return [1] }\n\
         func adapted() -> Unit { return produce() }\n",
    );
    let HIRExpression::Coercion(conversion) =
        returned_expression(function_named(&checked, "adapted"))
    else {
        panic!("the call result should retain its whole-value conversion");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = conversion.witness() else {
        panic!("the compound call result should use the visible declared conversion");
    };
    let HIRExpression::Call(call) = conversion.operand() else {
        panic!("the selected call should remain the conversion operand");
    };

    assert_eq!(call.callee_name(), "produce");
    assert_array_type(&checked, call.checked_type(), 1, checked.types().int());
    assert_eq!(witness.source_type(), call.checked_type());
    assert_eq!(witness.destination_type(), checked.types().unit());
    assert_eq!(conversion.checked_type(), checked.types().unit());
    assert!(checked
        .protocols()
        .witness(witness.conformance_witness())
        .is_some());
}

#[test]
fn overload_candidates_synthesize_then_convert_array_and_tuple_arguments() {
    let overloads = [
        "func adapt<T>(anchor: T, array: T, tuple: T) -> Int32 { return 0 }\n\
         func adapt(anchor: Bool, array: Bool, tuple: Bool) -> Int32 { return 0 }\n",
        "func adapt(anchor: Bool, array: Bool, tuple: Bool) -> Int32 { return 0 }\n\
         func adapt<T>(anchor: T, array: T, tuple: T) -> Int32 { return 0 }\n",
    ];

    for declarations in overloads {
        let checked = check(&format!(
            "implement ImplicitlyConvertibleTo<Unit> for Array<1, Int> {{\n\
                 func convert_implicitly(this) -> Unit {{}}\n\
             }}\n\
             implement ImplicitlyConvertibleTo<Unit> for Tuple<Int, Bool> {{\n\
                 func convert_implicitly(this) -> Unit {{}}\n\
             }}\n\
             {declarations}\
             func caller() -> Int32 {{ return adapt((), [1], (1, true)) }}\n",
        ));
        let call = expression_as_call(returned_expression(function_named(&checked, "caller")));
        let inferred = only_inferred_type_argument(&checked, call);
        let [_, array, tuple] = call.arguments() else {
            panic!("the selected adapt call should retain all three arguments");
        };
        let array = user_defined_conversion_operand(
            array.value(),
            checked.types().unit(),
            "the Array argument should synthesize before whole-value conversion",
        );
        let tuple = user_defined_conversion_operand(
            tuple.value(),
            checked.types().unit(),
            "the tuple argument should synthesize before whole-value conversion",
        );
        let HIRExpression::Array(array) = strip_identity_coercions(array) else {
            panic!("the Array conversion should wrap the synthesized Array value");
        };
        let HIRExpression::Tuple(tuple) = strip_identity_coercions(tuple) else {
            panic!("the tuple conversion should wrap the synthesized tuple value");
        };

        assert_eq!(inferred, checked.types().unit());
        assert_array_type(&checked, array.checked_type(), 1, checked.types().int());
        assert_eq!(
            checked
                .types()
                .tuple_type_data(tuple.checked_type())
                .expect("the converted tuple should retain structural identity")
                .elements(),
            &[checked.types().int(), checked.types().bool_type()],
        );
        assert_eq!(
            checked.protocols().witness_count(),
            2,
            "only the two conversions selected into checked HIR should publish witnesses",
        );
    }
}

#[test]
fn a_structural_argument_before_its_generic_anchor_still_synthesizes_then_converts() {
    let checked = check(
        "implement ImplicitlyConvertibleTo<Unit> for Array<1, Int> {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func adapt<T>(array: T, anchor: T) -> Int32 { return 0 }\n\
         func adapt(array: Bool, anchor: Bool) -> Int32 { return 0 }\n\
         func caller() -> Int32 { return adapt([1], ()) }\n",
    );
    let call = expression_as_call(returned_expression(function_named(&checked, "caller")));
    let inferred = only_inferred_type_argument(&checked, call);
    let [array, anchor] = call.arguments() else {
        panic!("the selected adapt call should retain both arguments");
    };
    let array = user_defined_conversion_operand(
        array.value(),
        checked.types().unit(),
        "the leading Array should synthesize before whole-value conversion",
    );
    let HIRExpression::Array(array) = strip_identity_coercions(array) else {
        panic!("the conversion should wrap the independently synthesized Array");
    };

    assert_eq!(inferred, checked.types().unit());
    assert_array_type(&checked, array.checked_type(), 1, checked.types().int());
    assert_eq!(anchor.checked_type(), checked.types().unit());
    assert_eq!(
        checked.protocols().witness_count(),
        1,
        "only the selected Array conversion should publish a witness",
    );
}

#[test]
fn exact_array_identity_beats_a_conversion_candidate_without_publishing_the_loser() {
    let overloads = [
        "func choose(value: Array<1, Int>) -> Int32 { return 1 }\n\
         func choose(value: Unit) -> Int32 { return 0 }\n",
        "func choose(value: Unit) -> Int32 { return 0 }\n\
         func choose(value: Array<1, Int>) -> Int32 { return 1 }\n",
    ];

    for declarations in overloads {
        let checked = check(&format!(
            "implement ImplicitlyConvertibleTo<Unit> for Array<1, Int> {{\n\
                 func convert_implicitly(this) -> Unit {{}}\n\
             }}\n\
             {declarations}\
             func caller() -> Int32 {{ return choose([1]) }}\n",
        ));
        let call = expression_as_call(returned_expression(function_named(&checked, "caller")));
        let [argument] = call.arguments() else {
            panic!("the selected choose call should retain one argument");
        };
        let HIRExpression::Array(array) = argument.value() else {
            panic!("identity should select contextual Array materialization");
        };
        let selected = function_with_array_parameter(&checked, "choose");

        assert_eq!(call.callee(), selected.declaration());
        assert_array_type(&checked, array.checked_type(), 1, checked.types().int());
        assert_eq!(
            checked.protocols().witness_count(),
            0,
            "the rejected conversion candidate must not publish its prepared witness",
        );
    }
}

#[test]
fn non_array_destinations_follow_context_free_synthesis_and_recover_once() {
    let mismatch = check_error("func bad() -> Unit { return [1] }\n");
    let [diagnostic] = mismatch.diagnostics() else {
        panic!("one synthesized Array mismatch should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "expected `Unit`, found `Core.Array<1, Int>`"
    );

    let nested = check_error("func bad() -> Unit { return [[]] }\n");
    let [diagnostic] = nested.diagnostics() else {
        panic!("a nested unresolved literal should recover exactly once without panicking");
    };
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
}

#[test]
fn wrong_or_unprovable_contextual_counts_are_source_diagnostics() {
    for source in [
        "func wrong() -> Array<2, Int32> { return [1] }\n",
        "func wrong() -> Array<2, Int32> { return [1, 2, 3] }\n",
        "func wrong() -> Array<0, Int32> { return [1] }\n",
    ] {
        let wrong = check_error(source);
        let [diagnostic] = wrong.diagnostics() else {
            panic!("one cardinality mismatch should produce one diagnostic");
        };
        assert_eq!(
            diagnostic.message(),
            "array literal has the wrong number of elements"
        );
        assert!(diagnostic.primary().message().contains("expected"));
    }

    let symbolic = check_error("func symbolic<N: Int>() -> Array<N, Int32> { return [] }\n");
    let [diagnostic] = symbolic.diagnostics() else {
        panic!("one unproved symbolic count should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "array literal count cannot be proven equal to this symbolic Array count"
    );
}

#[test]
fn context_free_elements_are_synthesized_independently() {
    let source = "func mixed() -> Unit {\n    let value = [1, true]\n    return\n}\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("one heterogeneous literal should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot infer one element type for this array literal"
    );
    assert!(diagnostic
        .primary()
        .message()
        .contains("synthesizes as `Bool`, not `Int`"));
    assert_eq!(diagnostic.secondary_labels().len(), 1);
}

#[test]
fn an_empty_literal_supplies_no_generic_argument_and_adds_no_array_cascade() {
    let source = "func identity<T>(value: T) -> T { return value }\n\
                  func caller() -> Unit {\n\
                      let _ = identity([])\n\
                      return\n\
                  }\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("one context-free empty argument should produce one inference diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot infer generic argument `T` for `identity`",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this call provides no evidence that determines `T`",
    );
}

#[test]
fn heterogeneous_candidate_synthesis_never_uses_the_first_peer_as_context() {
    for literal in ["[narrow_value, 0]", "[0, narrow_value]"] {
        let error = check_error(&format!(
            "func identity<T>(value: T) -> T {{ return value }}\n\
             func caller(narrow_value: Int32) -> Unit {{\n\
                 let _ = identity({literal})\n\
                 return\n\
             }}\n",
        ));
        let [diagnostic] = error.diagnostics() else {
            panic!("one heterogeneous candidate argument should produce one diagnostic");
        };

        assert_eq!(
            diagnostic.message(),
            "cannot infer one element type for this array literal",
        );
        assert_eq!(diagnostic.secondary_labels().len(), 1);
    }
}

#[test]
fn non_data_and_unresolved_nested_elements_fail_without_array_cascades() {
    let non_data = check_error("func bad<T: Type>() -> Unit { let value = [T]\n return }\n");
    let [diagnostic] = non_data.diagnostics() else {
        panic!("one type-valued element should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "array literals require data-valued elements"
    );

    let nested = check_error("func bad() -> Unit { let value = [[], [1]]\n return }\n");
    let [diagnostic] = nested.diagnostics() else {
        panic!("only the genuinely context-free empty child should be diagnosed");
    };
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
}

#[test]
fn literals_require_exact_core_authority_without_panicking() {
    let module = StandardKernelModule::parse(
        file!(),
        "func missing_core() -> Unit {\n    let value = [1]\n    return\n}\n",
    );
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a literal cannot invent an Array family");
    let [diagnostic] = error.diagnostics() else {
        panic!("missing Core authority should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "array literals require the authenticated Core.Array family"
    );
}

fn check(source: &str) -> CheckedProgram {
    check_result(source).expect("the valid Array semantic fixture should check")
}

fn check_error(source: &str) -> SemanticError {
    let SemanticProgramCheckError::Semantic(error) =
        check_result(source).expect_err("the invalid Array fixture should be diagnosed")
    else {
        panic!("the Array fixture should have a well-formed module inventory");
    };
    error
}

fn check_result(source: &str) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let primary = parse_plain_module(&mut sources, "array-values.lace", source)
        .expect("the Array contract source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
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
            HIRDeclaration::Generic(generic) if generic.name() == expected_name => {
                let HIRDeclaration::Function(function) = generic.inner_declaration() else {
                    panic!("the generic Array fixture should wrap one function");
                };
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let mut returns = function
        .body()
        .statements()
        .iter()
        .filter_map(|statement| match statement {
            HIRStatement::Return(statement) => Some(statement.expression()),
            _ => None,
        });
    let expression = returns
        .next()
        .expect("the fixture function should contain one return statement");
    assert!(
        returns.next().is_none(),
        "the fixture function should contain exactly one return statement",
    );
    expression
}

fn binding_initializer(function: &HIRFunction, index: usize) -> &HIRExpression {
    let Some(HIRStatement::Binding(binding)) = function.body().statements().get(index) else {
        panic!("the fixture should contain binding statement {index}");
    };
    binding.initializer()
}

fn expression_as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(expression) else {
        panic!("the checked expression should contain the selected call");
    };
    call
}

fn selected_frame<'program>(
    program: &'program CheckedProgram,
    call: &HIRCallExpression,
) -> &'program lace_sema::SubstitutionEnvironment {
    program
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected callee should retain a valid environment")
}

fn only_inferred_type_argument(
    program: &CheckedProgram,
    call: &HIRCallExpression,
) -> CheckedTypeTerm {
    let frame = selected_frame(program, call);
    assert!(
        frame.generic().is_some(),
        "the selected structural-literal candidate should be generic",
    );
    let [argument] = frame.arguments() else {
        panic!("the selected generic should infer one type argument");
    };

    program
        .types()
        .project_type_normal_form(argument)
        .expect("the inferred normal form should denote one canonical type")
}

fn user_defined_conversion_operand<'expression>(
    expression: &'expression HIRExpression,
    expected_destination: CheckedTypeTerm,
    failure: &str,
) -> &'expression HIRExpression {
    let HIRExpression::Coercion(conversion) = expression else {
        panic!("{failure}");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = conversion.witness() else {
        panic!("{failure}");
    };

    assert_eq!(witness.source_type(), conversion.operand().checked_type());
    assert_eq!(witness.destination_type(), expected_destination);
    assert_eq!(conversion.checked_type(), expected_destination);
    conversion.operand()
}

fn function_with_array_parameter<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function)
                if function.name() == name
                    && matches!(
                        function.parameters(),
                        [parameter]
                            if program
                                .types()
                                .array_type_data(parameter.checked_type())
                                .is_some()
                    ) =>
            {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("`{name}` should have one Array-parameter overload"))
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

fn assert_array_type(
    program: &CheckedProgram,
    checked_type: lace_sema::CheckedTypeTerm,
    expected_count: usize,
    expected_element: lace_sema::CheckedTypeTerm,
) {
    let array = program
        .types()
        .array_type_data(checked_type)
        .expect("the checked type should be one authenticated Array application");
    assert_eq!(normal_count(array.count()), expected_count);
    assert_eq!(array.element(), expected_element);
}

fn normal_count(normal: &CompileTimeNormalForm) -> usize {
    let CompileTimeNormalForm::Concrete(value) = normal else {
        panic!("the fixture should retain a concrete Array count");
    };
    let (_, _, value) = value
        .as_signed_integer()
        .expect("the concrete Array count should be an Int value");
    usize::try_from(value).expect("the fixture count should be nonnegative")
}

fn normalized_int_value(normal: Option<&CompileTimeNormalForm>) -> Option<i128> {
    let CompileTimeNormalForm::Concrete(value) = normal? else {
        return None;
    };
    value.as_signed_integer().map(|(_, _, value)| value)
}
