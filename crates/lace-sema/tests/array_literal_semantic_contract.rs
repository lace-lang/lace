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
    check_module, check_semantic_program, CheckedProgram, CompileTimeNormalForm,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, HIRArrayBoundsEvidence, HIRDeclaration,
    HIRExpression, HIRFunction, HIRPlaceProjection, HIRStatement, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    SemanticError, SemanticProgramCheckError, SemanticProgramInput, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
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
