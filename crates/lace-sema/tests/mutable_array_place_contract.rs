//! Black-box semantic contracts for mutable fixed-Array element places.
//!
//! Indexing a local- or direct-`inout`-rooted Array preserves one owned place
//! projection instead of loading the aggregate. That projection carries the
//! exact Array and element types, one checked target-`Int` expression, its
//! normalized constant when available, and independent bounds evidence.
//! Assignment and direct calls can consequently prepare the index once before
//! a replacement or later argument and leave lowering no semantic decisions to
//! reconstruct.
//!
//! Simultaneous mutable arguments retain a proof against every earlier
//! mutable argument. Different unique roots are disjoint directly. Two paths
//! under one root are admitted by this increment only when an equal projection
//! prefix reaches one common Array and unequal compile-time constant indices
//! prove its element places disjoint. Equal and dynamic indices remain
//! conservatively rejected. This proof depends only on logical element
//! identity, so it applies to Unit elements without a physical-address claim.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, dump_hir_program, CheckedProgram, CompileTimeNormalForm,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, HIRArrayBoundsEvidence, HIRCallArgument,
    HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRInoutDisjointnessEvidence,
    HIRPlace, HIRPlaceProjection, HIRStatement, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput, SemanticError,
    SemanticProgramCheckError, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

// ## Owned Projection Meaning

#[test]
fn assignment_retains_one_checked_dynamic_index_before_its_replacement() {
    let source = "func replacement() -> Int32 { return 9 }\n\
                  func update(index: Int) -> Int32 {\n\
                      var values: Array<3, Int32> = [1, 2, 3]\n\
                      values[index] = replacement()\n\
                      return values[index]\n\
                  }\n";
    let checked = check(source);
    let update = ordinary_function_named(&checked, "update");
    let [HIRStatement::Binding(binding), HIRStatement::Assignment(assignment), HIRStatement::Return(returned)] =
        update.body().statements()
    else {
        panic!("update should bind, assign, and return");
    };

    let HIRPlace::Projected(destination) = assignment.destination() else {
        panic!("Array assignment should retain a projected destination");
    };
    assert_eq!(
        destination.root_local().binding(),
        binding
            .pattern()
            .introduced_local()
            .expect("values should introduce one place")
            .id(),
    );
    let [HIRPlaceProjection::ArrayElement(selection)] = destination.projections() else {
        panic!("the destination should retain exactly one Array edge");
    };
    assert_eq!(
        selection.array_type(),
        binding
            .pattern()
            .introduced_local()
            .expect("values should introduce one place")
            .stored_type(),
    );
    assert_eq!(selection.element_type(), checked.types().int32());
    assert_eq!(
        selection.bounds_evidence(),
        HIRArrayBoundsEvidence::RuntimeGuardRequired,
    );
    assert!(selection.normalized_known_index().is_none());
    assert!(matches!(
        strip_identity_coercions(selection.index()),
        HIRExpression::ParameterReference(_),
    ));
    assert_eq!(span_text(selection.span(), source), "values[index]");
    assert!(matches!(
        strip_identity_coercions(assignment.value()),
        HIRExpression::Call(_),
    ));

    let HIRExpression::PlaceRead(read) = strip_identity_coercions(returned.expression()) else {
        panic!("ordinary indexing of a local Array should read its projected place");
    };
    assert!(matches!(
        read.place().projections(),
        [HIRPlaceProjection::ArrayElement(_)],
    ));
}

#[test]
fn array_edges_compose_with_fields_and_inout_parameter_roots() {
    let checked = check(
        "struct Cell { var value: Int32 }\n\
         struct Buffer { var cells: Array<2, Cell> }\n\
         func update(buffer: inout Buffer, replacement: Int32) -> Unit {\n\
             buffer.cells[1].value = replacement\n\
             return\n\
         }\n",
    );
    let update = ordinary_function_named(&checked, "update");
    let [HIRStatement::Assignment(assignment), HIRStatement::Return(_)] =
        update.body().statements()
    else {
        panic!("update should assign one nested element field and return");
    };
    let HIRPlace::Projected(destination) = assignment.destination() else {
        panic!("the mixed path should remain one projected place");
    };
    assert!(destination.root_inout_parameter().is_some());
    let [field, HIRPlaceProjection::ArrayElement(element), leaf] = destination.projections() else {
        panic!("the path should retain field, Array, and field edges");
    };
    assert!(field.as_stored_field().is_some());
    assert!(leaf.as_stored_field().is_some());
    assert_eq!(
        normalized_int_value(element.normalized_known_index()),
        Some(1),
    );
    assert_eq!(
        element.bounds_evidence(),
        HIRArrayBoundsEvidence::KnownInBounds,
    );
    assert_eq!(destination.stored_type(), checked.types().int32());
}

#[test]
fn an_array_index_operand_rejects_call_argument_markers() {
    let source = "func bad(index: Int) -> Int32 {\n\
                      let values: Array<2, Int32> = [1, 2]\n\
                      return values[inout index]\n\
                  }\n";
    let error = check_error(source);
    let diagnostic = error
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic
                .message()
                .contains("does not accept a parameter-passing marker")
        })
        .expect("the marker should receive one focused diagnostic");
    assert_eq!(span_text(diagnostic.primary().span(), source), "inout");
}

// ## Assignment Rejection And Ordering

#[test]
fn array_assignment_rejects_static_bounds_failures_and_nonwritable_bases() {
    for (source, expected) in [
        (
            "func bad() -> Unit {\n\
                 var values: Array<2, Int32> = [1, 2]\n\
                 values[2] = 3\n\
                 return\n\
             }\n",
            "array index 2 is out of range",
        ),
        (
            "func bad() -> Unit {\n\
                 let values: Array<2, Int32> = [1, 2]\n\
                 values[0] = 3\n\
                 return\n\
             }\n",
            "cannot assign through immutable local",
        ),
        (
            "func bad(values: Array<2, Int32>) -> Unit {\n\
                 values[0] = 3\n\
                 return\n\
             }\n",
            "starts from a value rather than a place",
        ),
    ] {
        assert_diagnostic_contains(&check_error(source), expected);
    }
}

#[test]
fn destination_and_replacement_calls_each_have_one_owned_evaluation_site() {
    let checked = check(
        "func choose_index() -> Int { return 1 }\n\
         func choose_value() -> Int32 { return 7 }\n\
         func update() -> Int32 {\n\
             var values: Array<2, Int32> = [1, 2]\n\
             values[choose_index()] = choose_value()\n\
             return values[1]\n\
         }\n",
    );
    let update = ordinary_function_named(&checked, "update");
    let HIRStatement::Assignment(assignment) = &update.body().statements()[1] else {
        panic!("the middle statement should be assignment");
    };
    let HIRPlace::Projected(destination) = assignment.destination() else {
        panic!("the destination should retain its Array projection");
    };
    let [HIRPlaceProjection::ArrayElement(selection)] = destination.projections() else {
        panic!("the destination should retain one Array edge");
    };
    assert_eq!(
        as_call(selection.index()).callee().content(),
        ordinary_function_named(&checked, "choose_index").declaration_content(),
    );
    assert_eq!(
        as_call(assignment.value()).callee().content(),
        ordinary_function_named(&checked, "choose_value").declaration_content(),
    );
}

#[test]
fn destination_preparation_controls_statement_flow_and_is_visible_in_hir_dump() {
    let checked = check(
        "enum Impossible {}\n\
         func choose_index(value: Impossible) -> Int { return match value {} }\n\
         func replacement() -> Int32 { return 7 }\n\
         func update(value: Impossible) -> Unit {\n\
             var values: Array<2, Int32> = [1, 2]\n\
             values[choose_index(value)] = replacement()\n\
         }\n",
    );
    let update = ordinary_function_named(&checked, "update");
    let HIRStatement::Assignment(assignment) = &update.body().statements()[1] else {
        panic!("the middle statement should be assignment");
    };
    assert!(
        !assignment.control_flow_summary().has_normal_continuation(),
        "a noncontinuing destination index prevents the assignment from continuing",
    );

    let dump = dump_hir_program(&checked);
    let preparation = dump
        .find("prepare array projection 0 count 2 known None bounds RuntimeGuardRequired")
        .expect("the HIR dump should expose the dynamic Array-place preparation");
    let replacement = dump
        .find("call replacement : Int32")
        .expect("the HIR dump should expose the checked replacement");
    assert!(
        preparation < replacement,
        "the dump should preserve destination-before-replacement evaluation order:\n{dump}",
    );
}

// ## Pairwise Call-Local Exclusivity

#[test]
fn unequal_constant_elements_retain_pairwise_proofs_for_three_arguments() {
    let checked = check(
        "func rotate(first: inout Int32, second: inout Int32, third: inout Int32) -> Unit {\n\
             return\n\
         }\n\
         func use(values: inout Array<3, Int32>) -> Unit {\n\
             rotate(inout values[0], inout values[1], inout values[2])\n\
             return\n\
         }\n",
    );
    let call = expression_call_at(ordinary_function_named(&checked, "use"), 0);
    let [HIRCallArgument::Inout(first), HIRCallArgument::Inout(second), HIRCallArgument::Inout(third)] =
        call.arguments()
    else {
        panic!("rotate should retain three mutable place arguments");
    };
    assert_eq!(first.disjointness().len(), 0);
    assert_eq!(second.disjointness().len(), 1);
    assert_eq!(third.disjointness().len(), 2);
    for evidence in second.disjointness().iter().chain(third.disjointness()) {
        let HIRInoutDisjointnessEvidence::UnequalArrayElementIndices {
            projection_ordinal, ..
        } = evidence
        else {
            panic!("same-root Array arguments require unequal-index evidence");
        };
        assert_eq!(*projection_ordinal, 0);
    }
    assert!(
        dump_hir_program(&checked).contains("UnequalArrayElementIndices"),
        "the public HIR dump should expose retained pairwise proof identity",
    );
}

#[test]
fn unequal_unit_elements_are_disjoint_without_physical_identity_evidence() {
    let checked = check(
        "func swap<T>(left: inout T, right: inout T) -> Unit { return }\n\
         func use(units: inout Array<2, Unit>) -> Unit {\n\
             swap(inout units[0], inout units[1])\n\
             return\n\
         }\n",
    );
    let call = expression_call_at(ordinary_function_named(&checked, "use"), 0);
    let [HIRCallArgument::Inout(_), HIRCallArgument::Inout(right)] = call.arguments() else {
        panic!("generic swap should retain two Unit element places");
    };
    assert!(matches!(
        right.disjointness(),
        [HIRInoutDisjointnessEvidence::UnequalArrayElementIndices { .. }],
    ));
}

#[test]
fn equal_or_unproved_same_root_indices_are_rejected() {
    for source in [
        "func swap(left: inout Int32, right: inout Int32) -> Unit { return }\n\
         func bad(values: inout Array<3, Int32>) -> Unit {\n\
             swap(inout values[1], inout values[1])\n\
             return\n\
         }\n",
        "func swap(left: inout Int32, right: inout Int32) -> Unit { return }\n\
         func bad(values: inout Array<3, Int32>, i: Int, j: Int) -> Unit {\n\
             swap(inout values[i], inout values[j])\n\
             return\n\
         }\n",
    ] {
        assert_diagnostic_contains(&check_error(source), "not proven disjoint");
    }
}

#[test]
fn index_evaluation_and_later_value_reads_observe_active_element_places() {
    check(
        "func update(destination: inout Int32, source: Int32) -> Unit { return }\n\
         func good(values: inout Array<3, Int32>) -> Unit {\n\
             update(inout values[0], values[1])\n\
             return\n\
         }\n",
    );

    for source in [
        "func update(destination: inout Int32, source: Int32) -> Unit { return }\n\
         func bad(values: inout Array<3, Int32>) -> Unit {\n\
             update(inout values[0], values[0])\n\
             return\n\
         }\n",
        "func swap(left: inout Int, right: inout Int) -> Unit { return }\n\
         func bad(values: inout Array<3, Int>) -> Unit {\n\
             swap(inout values[0], inout values[values[0]])\n\
             return\n\
         }\n",
    ] {
        assert_diagnostic_contains(&check_error(source), "later argument conflicts");
    }
}

#[test]
fn generic_overload_materialization_and_sequential_calls_share_the_policy() {
    check(
        "func touch<T>(value: inout T) -> Unit { return }\n\
         func use(values: inout Array<2, Int32>) -> Unit {\n\
             touch(inout values[0])\n\
             touch(inout values[0])\n\
             return\n\
         }\n",
    );
}

// ## Public-Boundary Helpers

fn check(source: &str) -> CheckedProgram {
    check_result(source).expect("the valid mutable-Array fixture should check")
}

fn check_error(source: &str) -> SemanticError {
    let SemanticProgramCheckError::Semantic(error) =
        check_result(source).expect_err("the invalid mutable-Array fixture should be diagnosed")
    else {
        panic!("the mutable-Array fixture should have a well-formed module inventory");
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
    let primary = parse_plain_module(&mut sources, "mutable-array-places.lace", source)
        .expect("the mutable-Array contract source should parse");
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
        .unwrap_or_else(|| panic!("expected ordinary function `{expected}`"))
}

fn expression_call_at(function: &HIRFunction, statement_ordinal: usize) -> &HIRCallExpression {
    let HIRStatement::Expression(statement) = &function.body().statements()[statement_ordinal]
    else {
        panic!("the selected statement should be an expression");
    };
    as_call(statement.expression())
}

fn as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(expression) else {
        panic!("the expression should be a direct call");
    };
    call
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        expression = coercion.operand();
    }
    expression
}

fn normalized_int_value(normal: Option<&CompileTimeNormalForm>) -> Option<i128> {
    let CompileTimeNormalForm::Concrete(value) = normal? else {
        return None;
    };
    value.as_signed_integer().map(|(_, _, value)| value)
}

fn span_text(span: lace_source::Span, source: &str) -> &str {
    &source[span.start().offset()..span.end().offset()]
}
