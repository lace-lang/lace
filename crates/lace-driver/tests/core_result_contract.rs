//! Native closure contracts for ordinary `Core.Result` applications.
//!
//! The source language gives every closed Result application one nominal
//! identity and one complete source-case inventory. Inhabitation can then make
//! two, one, or zero of those cases possible at runtime without renumbering a
//! surviving case or equating the nominal value with its payload. The driver
//! must preserve that distinction through planning and monomorphic LIR before
//! asking the backend to choose a private carrier.
//!
//! These tests compile the same public fixture through three driver boundaries.
//! The object proof inspects logical inventories and specialization pruning.
//! The LLVM proof observes the uninhabited path without constraining how the
//! backend branches over inhabited cases, represents their carrier, or declares
//! its own implementation facilities. The final hosted proof runs both ordinary
//! alternatives and explicit match-based propagation. Every boundary also
//! proves that this target-independent data activates no runtime contract,
//! external symbol, provider, or native input.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use lace_driver::{
    compile_source_files_with_options, CompileOptions, CompileResult, EmitKind, EnvironmentProfile,
};
use lace_ir::{
    plan_monomorphic_specializations, GenericLIRBindingOrigin, GenericLIRDeclarationID,
    GenericLIREnumDefinition, GenericLIRFunction, GenericLIRProgram, MonomorphicLIRCallable,
    MonomorphicLIREnumDefinition, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};
use lace_sema::EnvironmentModuleRole;
use lace_target::Target;

#[test]
fn planning_and_sealing_preserve_result_identity_while_pruning_impossible_control_flow() {
    let compiled =
        compile_result_fixture(EmitKind::Object, EnvironmentProfile::MinimalHostTest, None);
    let generic = only_generic_program(&compiled);
    let plan = plan_monomorphic_specializations(generic)
        .expect("the Result fixture should have one finite native specialization graph");

    // Planning closes each exact application while retaining case identity
    // from the one Core-owned generic source template.
    let source_result = core_result_template(generic);
    let source_success = source_result.cases()[0].id();
    let source_failure = source_result.cases()[1].id();
    let result_instances = plan
        .enum_instances()
        .iter()
        .filter(|instance| instance.key().source() == source_result.id())
        .collect::<Vec<_>>();

    assert_eq!(result_instances.len(), 3);
    assert_eq!(
        result_instances
            .iter()
            .map(|instance| instance.key().type_())
            .collect::<HashSet<_>>()
            .len(),
        3,
        "each closed Result application has one distinct planned identity",
    );
    let complete_plan = result_instances
        .iter()
        .copied()
        .find(|instance| instance.runtime_possible_cases().len() == 2)
        .expect("Result<Int32, Int32> retains Success and Failure");
    let success_only_plan = result_instances
        .iter()
        .copied()
        .find(|instance| instance.runtime_possible_cases().len() == 1)
        .expect("Result<Int32, Impossible> retains only Success");
    let impossible_plan = result_instances
        .iter()
        .copied()
        .find(|instance| instance.runtime_possible_cases().is_empty())
        .expect("Result<Impossible, Impossible> has no runtime case");

    assert_eq!(
        complete_plan.runtime_possible_cases(),
        [source_success, source_failure],
    );
    assert_eq!(
        success_only_plan.runtime_possible_cases(),
        [source_success],
        "pruning keeps the exact source Success identity rather than assigning a new runtime ordinal",
    );
    assert!(impossible_plan.runtime_possible_cases().is_empty());
    for instance in &result_instances {
        assert_eq!(
            instance
                .cases()
                .iter()
                .map(|case| case.source())
                .collect::<Vec<_>>(),
            [source_success, source_failure],
            "runtime pruning never erases the complete source case inventory",
        );
    }

    // The impossible Failure branch calls a generic helper in source. Planning
    // removes that block before calls become reachability roots.
    let success_value = generic_function_named(generic, "success_value");
    let discard_failure = generic_function_named(generic, "discard_failure");
    let success_value_instance = plan
        .instances()
        .iter()
        .find(|instance| instance.key().template() == success_value.id())
        .expect("classify_impossible_failure reaches success_value<Impossible>");
    assert!(success_value_instance.calls().is_empty());
    assert!(
        plan.instances()
            .iter()
            .all(|instance| instance.key().template() != discard_failure.id()),
        "the helper called only by the impossible Failure arm is not reachable",
    );

    // Sealing rehomes every exact application and its complete case product
    // into the runtime-only owner without collapsing its nominal identity.
    let monomorphic = only_monomorphic_program(&compiled);
    let result_definitions = monomorphic
        .enum_definitions()
        .iter()
        .filter(|definition| definition.display_name() == "Result")
        .collect::<Vec<_>>();
    assert_eq!(result_definitions.len(), 3);
    assert_eq!(
        result_definitions
            .iter()
            .map(|definition| definition.id())
            .collect::<HashSet<_>>()
            .len(),
        3,
        "sealing retains one program-owned identity per exact Result application",
    );
    let complete = result_with_runtime_case_count(&result_definitions, 2);
    let success_only = result_with_runtime_case_count(&result_definitions, 1);
    let impossible = result_with_runtime_case_count(&result_definitions, 0);
    let impossible_payload = monomorphic
        .enum_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Impossible")
        .expect("the impossible source enum remains as payload metadata");

    assert_complete_source_inventory(complete);
    assert_complete_source_inventory(success_only);
    assert_complete_source_inventory(impossible);
    assert_eq!(
        complete
            .runtime_possible_cases()
            .iter()
            .map(|case| case.ordinal())
            .collect::<Vec<_>>(),
        [0, 1],
    );
    assert_eq!(
        success_only.runtime_possible_cases(),
        [success_only.cases()[0].id()],
    );
    assert_eq!(success_only.runtime_possible_cases()[0].ordinal(), 0);
    assert!(impossible.runtime_possible_cases().is_empty());

    assert_eq!(
        complete.cases()[0].payload()[0].type_(),
        MonomorphicLIRType::Int32
    );
    assert_eq!(
        complete.cases()[1].payload()[0].type_(),
        MonomorphicLIRType::Int32
    );
    assert_eq!(
        success_only.cases()[0].payload()[0].type_(),
        MonomorphicLIRType::Int32
    );
    assert_eq!(
        success_only.cases()[1].payload()[0].type_(),
        impossible_payload.type_(),
    );
    assert!(impossible
        .cases()
        .iter()
        .all(|case| case.payload()[0].type_() == impossible_payload.type_()),);
    assert_eq!(
        success_only.type_(),
        MonomorphicLIRType::Enum(success_only.id()),
        "the one-case Result remains nominally distinct from Int32 in monomorphic LIR",
    );

    // The closed generic matcher retains only the possible case and the blocks
    // reachable from it. The explicit propagation routine, in contrast,
    // retains both ordinary alternatives and reconstructs each one directly.
    let specialized_success_value = monomorphic_function_named(monomorphic, "success_value");
    assert_eq!(
        specialized_success_value.parameters()[0].type_(),
        success_only.type_()
    );
    assert!(
        specialized_success_value.blocks().len() < success_value.blocks().len(),
        "the sealed specialization omits blocks reachable only from Failure",
    );
    let selected_cases = specialized_success_value
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(
                case_groups
                    .iter()
                    .flat_map(|group| group.cases())
                    .copied()
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .expect("success_value<Impossible> retains one logical switch");
    assert_eq!(selected_cases, [success_only.cases()[0].id()]);
    assert!(monomorphic
        .functions()
        .iter()
        .all(|function| function.display_name() != "discard_failure"),);

    let propagation = monomorphic_function_named(monomorphic, "explicitly_propagate");
    let propagated_cases = propagation
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction.kind() {
            MonomorphicLIRInstructionKind::ConstructEnumCase { case, .. } => Some(*case),
            _ => None,
        })
        .collect::<HashSet<_>>();
    assert_eq!(
        propagated_cases,
        HashSet::from([complete.cases()[0].id(), complete.cases()[1].id()]),
        "ordinary propagation explicitly reconstructs both alternatives",
    );
    assert!(
        propagation
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
            .all(|instruction| !matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call { .. }
            )),
        "propagation is the written match and constructions, not a hidden raising path",
    );

    // The fully impossible application appears only as the parameter and
    // unreachable evidence of an uncallable root. No construction or call
    // fabricates a dynamic value merely to demonstrate its type.
    let absurd = monomorphic_function_named(monomorphic, "absurd");
    assert_eq!(absurd.parameters()[0].type_(), impossible.type_());
    let [entry] = absurd.blocks() else {
        panic!("the fully impossible function needs only its entry block");
    };
    assert!(matches!(
        entry.terminator().kind(),
        MonomorphicLIRTerminatorKind::Unreachable { source }
            if *source == absurd.parameters()[0].value()
    ));
    for instruction in monomorphic
        .functions()
        .iter()
        .flat_map(|function| function.blocks())
        .flat_map(|block| block.instructions())
    {
        assert!(
            !matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::ConstructEnumCase { case, .. }
                    if case.enumeration() == impossible.id()
            ),
            "the fully impossible Result application has no construction",
        );
        assert!(
            !matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call {
                    callable: MonomorphicLIRCallable::Function(target),
                    ..
                } if *target == absurd.id()
            ),
            "no dynamic edge calls a function whose parameter has no value",
        );
    }

    assert!(
        compiled.object().is_some_and(|object| !object.is_empty()),
        "the complete logical proof emits nonempty native object bytes",
    );
    assert_has_no_runtime_or_native_dependency(&compiled);
}

#[test]
fn llvm_verification_keeps_uninhabited_control_flow_explicit() {
    let compiled =
        compile_result_fixture(EmitKind::LLVMIR, EnvironmentProfile::MinimalHostTest, None);
    let monomorphic = only_monomorphic_program(&compiled);
    let llvm = compiled
        .llvm_ir()
        .expect("successful LLVM emission retains the verified module text");
    let absurd = monomorphic_function_named(monomorphic, "absurd");

    // Generic and monomorphic LIR above own the logical switch and pruning
    // contracts. At the LLVM boundary, successful emission already includes
    // backend verification; this assertion adds only the semantically required
    // uninhabited terminator and leaves inhabited branching unconstrained.
    let absurd_body = llvm_function_body(llvm, absurd);
    assert!(absurd_body.contains("unreachable"));

    // Compiler-owned LLVM declarations are not source dependencies. The
    // inventories remain the authority for proving that Result requested no
    // external callable, symbol contract, runtime provider, or native input.
    assert_has_no_runtime_or_native_dependency(&compiled);
}

#[test]
fn hosted_executable_observes_both_result_alternatives_and_returns_zero() {
    let sandbox = tempfile::tempdir().expect("Core.Result executable sandbox");
    let executable_path = sandbox.path().join("core-result");
    let compiled = compile_result_fixture(
        EmitKind::Executable,
        EnvironmentProfile::HostedNativeTest,
        Some(&executable_path),
    );

    assert_eq!(compiled.executable_path(), Some(executable_path.as_path()));
    let status = Command::new(&executable_path)
        .status()
        .expect("run the isolated Core.Result executable");
    assert_eq!(status.code(), Some(0));
    assert_has_no_runtime_or_native_dependency(&compiled);
}

// # Locating Exact Source And Sealed Identities
//
// Names in these helpers are presentation filters only. Every assertion that
// relates cases, applications, or runtime selection compares the owner-qualified
// identities returned by the relevant program.

fn core_result_template(program: &GenericLIRProgram) -> &GenericLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| {
            let declaration = program
                .declaration(definition.declaration())
                .expect("the Result declaration belongs to its Generic-LIR program");
            matches!(
                program
                    .binding(declaration.binding())
                    .expect("the Result binding belongs to its Generic-LIR program")
                    .origin(),
                GenericLIRBindingOrigin::Environment {
                    role: EnvironmentModuleRole::Core,
                    ..
                }
            ) && declaration_name(program, definition.declaration()) == "Result"
        })
        .expect("the automatic Core module publishes its Result template")
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    let mut matches = program
        .functions()
        .iter()
        .filter(|function| declaration_name(program, function.declaration()) == name);
    let function = matches
        .next()
        .unwrap_or_else(|| panic!("expected Generic-LIR function `{name}`"));
    assert!(
        matches.next().is_none(),
        "the fixture has exactly one Generic-LIR function named `{name}`",
    );
    function
}

fn declaration_name(program: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    let declaration = program
        .declaration(declaration)
        .expect("a presented declaration belongs to its Generic-LIR program");
    program
        .binding(declaration.binding())
        .expect("a presented declaration binding belongs to its Generic-LIR program")
        .name()
        .text()
        .expect("the fixture declaration has an identifier name")
}

fn result_with_runtime_case_count<'definitions>(
    definitions: &[&'definitions MonomorphicLIREnumDefinition],
    runtime_case_count: usize,
) -> &'definitions MonomorphicLIREnumDefinition {
    definitions
        .iter()
        .copied()
        .find(|definition| definition.runtime_possible_cases().len() == runtime_case_count)
        .unwrap_or_else(|| panic!("expected Result with {runtime_case_count} runtime cases"))
}

fn assert_complete_source_inventory(definition: &MonomorphicLIREnumDefinition) {
    let [success, failure] = definition.cases() else {
        panic!("every closed Core.Result retains its two source cases");
    };
    assert_eq!((success.name(), success.id().ordinal()), ("Success", 0));
    assert_eq!((failure.name(), failure.id().ordinal()), ("Failure", 1));
    assert_eq!(success.id().enumeration(), definition.id());
    assert_eq!(failure.id().enumeration(), definition.id());
}

fn monomorphic_function_named<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let mut matches = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name);
    let function = matches
        .next()
        .unwrap_or_else(|| panic!("expected monomorphic function `{name}`"));
    assert!(
        matches.next().is_none(),
        "the fixture has exactly one monomorphic function named `{name}`",
    );
    function
}

fn llvm_function_body<'module>(
    llvm: &'module str,
    function: &MonomorphicLIRFunction,
) -> &'module str {
    let signature = format!("@{}(", function.linkage_name());
    let (definition_start, signature_start) = llvm
        .match_indices(&signature)
        .find_map(|(signature_start, _)| {
            let line_start = llvm[..signature_start]
                .rfind('\n')
                .map_or(0, |offset| offset + 1);
            llvm[line_start..signature_start]
                .trim_start()
                .starts_with("define ")
                .then_some((line_start, signature_start))
        })
        .unwrap_or_else(|| panic!("LLVM should define `{}`", function.linkage_name()));
    let body_end = llvm[signature_start..]
        .find("\n}\n")
        .map(|offset| signature_start + offset + "\n}\n".len())
        .expect("an LLVM function definition ends with a closing brace");
    &llvm[definition_start..body_end]
}

// # Driving Public Native Boundaries
//
// The fixture path is stable repository input. Output always goes to an
// isolated sandbox or remains in the returned compile result, so the test never
// mutates that input while exercising the public driver.

fn compile_result_fixture(
    emit: EmitKind,
    profile: EnvironmentProfile,
    output_path: Option<&Path>,
) -> CompileResult {
    let mut options = CompileOptions::new(Target::Host, profile, emit);
    if let Some(output_path) = output_path {
        options = options.with_output_path(output_path);
    }
    compile_source_files_with_options([result_fixture_path()], options)
        .unwrap_or_else(|error| panic!("Core.Result should compile through `{emit:?}`: {error}"))
}

fn result_fixture_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/compiler/executable/core-result.lace")
}

fn only_generic_program(compiled: &CompileResult) -> &GenericLIRProgram {
    let [program] = compiled
        .lowered_programs()
        .expect("a native boundary retains its Generic-LIR input")
    else {
        panic!("one fixture input produces one Generic-LIR program");
    };
    program
}

fn only_monomorphic_program(compiled: &CompileResult) -> &lace_ir::MonomorphicLIRProgram {
    let [program] = compiled
        .monomorphic_programs()
        .expect("a native boundary retains its sealed LIR program")
    else {
        panic!("one fixture input produces one monomorphic LIR program");
    };
    program
}

fn assert_has_no_runtime_or_native_dependency(compiled: &CompileResult) {
    let monomorphic = only_monomorphic_program(compiled);
    assert!(monomorphic.reachable_external_callables().is_empty());
    assert!(monomorphic.reachable_foreign_symbol_contracts().is_empty());
    assert!(monomorphic.foreign_functions().is_empty());
    assert!(monomorphic.compiler_operations().is_empty());
    assert!(compiled.reachable_foreign_symbols().is_empty());

    let environment = compiled.resolved_environment();
    assert!(environment.required_runtime_contracts().is_empty());
    assert!(environment.runtime_provider_selections().is_empty());
    assert!(environment.profile_prefix_native_inputs().is_empty());
    assert!(environment.profile_suffix_native_inputs().is_empty());
}
