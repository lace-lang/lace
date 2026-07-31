//! Specialization-planning contracts for external protocol witnesses.
//!
//! Semantic checking selects requirement implementations and generic LIR owns
//! the resulting witness graph. The specialization planner must therefore find
//! an external callable by following only reachable evidence, including a
//! generic call nested inside an ordinary selected requirement implementation.
//! External providers have no Lace body, but they are nevertheless exact
//! callable targets in the specialization graph. Planning must publish each
//! reachable provider once, type specialization must retain it in evidence,
//! and the monomorphic seal must replace the source identity with a fresh
//! program-owned identity. Evidence and a direct call to the same provider
//! share that identity, with evidence-first traversal defining its origin.
//! Merely declaring the same conformance remains inert: only reachable
//! evidence publishes an external callable.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_monomorphic_lir, dump_type_specialized_lir, lower_checked_program, monomorphize_lir,
    plan_monomorphic_specializations, GenericLIRProgram, MonomorphicLIRCallable,
    MonomorphicLIRExternalCallable, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRProgram, MonomorphizationPlan, PlannedCallable, PlannedExternalCallable,
    PlannedExternalCallableOrigin,
};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::{SourceID, SourceManager};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_TARGET_SOURCE: &str = "target(c_int) type Int;\n\
                               target(c_size) type Size;\n\
                               target(c_raw_pointer) type RawPtr;\n\
                               target(c_pointer) type Ptr<T>;\n\
                               target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn a_reachable_foreign_requirement_mapping_seals_as_evidence_without_a_body() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let primary = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
                   interface Releasable { unsafe func release() -> Unit }\n\
                   implement Releasable for Int32 {}\n\
                   func retain<T: Releasable>(value: T) -> T { return value }\n\
                   func main() -> Int32 { return retain(0) }\n";
    let (program, _) = lower("", primary);
    let plan = plan_monomorphic_specializations(&program)
        .expect("reachable foreign evidence should form a complete specialization plan");

    assert_eq!(plan.foreign_functions().len(), 1);
    assert!(plan.compiler_operations().is_empty());
    assert_external_evidence_target(&program, &plan, "retain", ExternalKind::ForeignFunction);
    assert_eq!(
        plan.instances().len(),
        2,
        "the bodyless release provider must not reserve a function instance",
    );

    let specialized = dump_type_specialized_lir(&program, &plan);
    assert!(specialized.contains("foreign release"));
    assert!(specialized.contains("evidence "));
    assert!(!specialized.contains("function release"));

    let sealed = monomorphize_lir(&program)
        .expect("foreign evidence should cross the monomorphic publication seal");
    assert_eq!(sealed.foreign_functions().len(), 1);
    assert!(sealed.compiler_operations().is_empty());
    assert_monomorphic_external_evidence_target(&sealed, "retain", ExternalKind::ForeignFunction);
    assert_eq!(sealed.functions().len(), 2);
    assert!(!dump_monomorphic_lir(&sealed).contains("function release"));
}

// Evidence is planned before body calls for one function instance. Selecting
// the same declaration through both paths must reuse the first evidence-owned
// identity rather than reserving a second foreign callable or ledger entry.
#[test]
fn evidence_and_direct_call_share_one_evidence_first_foreign_identity() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let primary = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
                   interface Releasable { unsafe func release() -> Unit }\n\
                   implement Releasable for Int32 {}\n\
                   func retain<T: Releasable>(value: T) -> T {\n\
                       let _ = unsafe release()\n\
                       return value\n\
                   }\n\
                   func main() -> Int32 { return retain(0) }\n";
    let (program, _) = lower("", primary);
    let plan = plan_monomorphic_specializations(&program)
        .expect("the evidence and direct call should share one planned provider");
    let retain = plan
        .instances()
        .iter()
        .find(|instance| {
            function_name_for_template(&program, instance.key().template()) == "retain"
        })
        .expect("the generic call should make retain reachable");
    let [evidence] = retain.evidence() else {
        panic!("retain should retain its Releasable conformance evidence")
    };
    let [PlannedCallable::ForeignFunction(evidence_target)] = evidence.requirement_targets() else {
        panic!("the evidence should select the foreign release declaration")
    };
    let [direct_call] = retain.calls() else {
        panic!("retain should retain its direct release call")
    };
    let PlannedCallable::ForeignFunction(call_target) = direct_call.target() else {
        panic!("the body call should select the foreign release declaration")
    };
    let [PlannedExternalCallable::ForeignFunction(ledger_target)] = plan.external_callables()
    else {
        panic!("one declaration reached twice should occupy one external ledger entry")
    };
    assert_eq!(*evidence_target, call_target);
    assert_eq!(*evidence_target, *ledger_target);
    let [foreign] = plan.foreign_functions() else {
        panic!("one declaration reached twice should occupy one typed inventory entry")
    };
    assert_eq!(foreign.id(), *evidence_target);
    assert!(matches!(
        foreign.origin(),
        PlannedExternalCallableOrigin::Evidence {
            consumer,
            witness,
            ..
        } if consumer == retain.id() && witness == evidence.witness()
    ));

    let specialized = dump_type_specialized_lir(&program, &plan);
    assert!(specialized.contains("external_order [foreign release@foreign<0>]"));
    assert!(specialized.contains("[targets: foreign release@foreign<0>]"));
    assert!(specialized.contains("call foreign release@foreign<0>"));

    let sealed = monomorphize_lir(&program)
        .expect("the shared evidence/direct identity should seal without a body");
    let retain = monomorphic_function_named(&sealed, "retain");
    let [evidence] = retain.evidence() else {
        panic!("sealed retain should retain its conformance evidence")
    };
    let [MonomorphicLIRCallable::ForeignFunction(evidence_target)] = evidence.requirement_targets()
    else {
        panic!("sealed evidence should select the foreign release declaration")
    };
    let call_target = retain
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find_map(|instruction| match instruction.kind() {
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::ForeignFunction(target),
                ..
            } => Some(*target),
            _ => None,
        })
        .expect("sealed retain should retain its direct foreign call");
    let [MonomorphicLIRExternalCallable::ForeignFunction(ledger_target)] =
        sealed.reachable_external_callables()
    else {
        panic!("the sealed ledger should contain the shared foreign identity once")
    };
    assert_eq!(*evidence_target, call_target);
    assert_eq!(*evidence_target, *ledger_target);
    let [foreign] = sealed.foreign_functions() else {
        panic!("the sealed typed inventory should contain one foreign declaration")
    };
    assert_eq!(foreign.id(), *evidence_target);
}

#[test]
fn a_reachable_compiler_operation_mapping_seals_as_evidence_without_a_body() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let c = "interface TargetEquality {\n\
                 func equal(left lhs: Int, right rhs: Int) -> Bool\n\
             }\n\
             implement TargetEquality for Unit {}\n\
             func retain<T: TargetEquality>(value: T) -> T { return value }\n";
    let primary = "import C\n\
                   func make_unit() -> Unit { return }\n\
                   func main() -> Int32 {\n\
                       let _ = C.retain(make_unit())\n\
                       return 0\n\
                   }\n";
    let (program, _) = lower(c, primary);
    let plan = plan_monomorphic_specializations(&program)
        .expect("reachable target-operation evidence should form a complete plan");

    assert!(plan.foreign_functions().is_empty());
    assert_eq!(plan.compiler_operations().len(), 1);
    assert_external_evidence_target(&program, &plan, "retain", ExternalKind::CompilerOperation);
    assert_eq!(
        plan.instances().len(),
        3,
        "C.equal has no body and must not reserve a function instance",
    );

    let specialized = dump_type_specialized_lir(&program, &plan);
    assert!(specialized.contains("compiler_operation C.equal"));
    assert!(specialized.contains("evidence "));
    assert!(!specialized.contains("function equal"));

    let sealed = monomorphize_lir(&program)
        .expect("target-operation evidence should cross monomorphic publication");
    assert!(sealed.foreign_functions().is_empty());
    assert_eq!(sealed.compiler_operations().len(), 1);
    assert_monomorphic_external_evidence_target(&sealed, "retain", ExternalKind::CompilerOperation);
    assert_eq!(sealed.functions().len(), 3);
    assert!(!dump_monomorphic_lir(&sealed).contains("function equal"));
}

#[test]
fn nested_foreign_evidence_hidden_by_an_ordinary_witness_target_seals_once() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let primary = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
                   interface Releasable { unsafe func release() -> Unit }\n\
                   implement<T: Type> Releasable for T {}\n\
                   interface Wrapped { func wrap(value: This) -> This }\n\
                   implement<T: Type> Wrapped for T {\n\
                       func wrap(value: T) -> T { return inner(value) }\n\
                   }\n\
                   func inner<T: Releasable>(value: T) -> T { return value }\n\
                   func retain<T: Wrapped>(value: T) -> T { return value }\n\
                   func main() -> Int32 { return retain(0) }\n";
    let (program, _) = lower("", primary);
    let plan = plan_monomorphic_specializations(&program)
        .expect("closing Wrapped<Int32> should follow and seal nested Releasable evidence");
    assert_eq!(plan.foreign_functions().len(), 1);
    assert_external_evidence_target(&program, &plan, "inner", ExternalKind::ForeignFunction);
    assert_eq!(
        planned_function_names(&program, &plan),
        ["inner", "main", "retain", "wrap"],
        "the foreign provider contributes no body or function instance",
    );

    let specialized = dump_type_specialized_lir(&program, &plan);
    assert!(specialized.contains("foreign release"));
    assert!(!specialized.contains("function release"));
    let sealed = monomorphize_lir(&program)
        .expect("nested foreign evidence should seal without inventing a body");
    assert_eq!(sealed.foreign_functions().len(), 1);
    assert_monomorphic_external_evidence_target(&sealed, "inner", ExternalKind::ForeignFunction);
    assert_eq!(
        monomorphic_function_names(&sealed),
        ["inner", "main", "retain", "wrap"],
    );
}

#[test]
fn nested_compiler_operation_evidence_hidden_by_an_ordinary_witness_target_seals_once() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let c = "interface TargetEquality {\n\
                 func equal(left lhs: Int, right rhs: Int) -> Bool\n\
             }\n\
             implement TargetEquality for Unit {}\n\
             func inner<T: TargetEquality>(value: T) -> T { return value }\n";
    let primary = "import C\n\
                   interface Wrapped { func wrap(value: This) -> This }\n\
                   implement Wrapped for Unit {\n\
                       func wrap(value: Unit) -> Unit { return C.inner(value) }\n\
                   }\n\
                   func retain<T: Wrapped>(value: T) -> T { return value }\n\
                   func make_unit() -> Unit { return }\n\
                   func main() -> Int32 {\n\
                       let _ = retain(make_unit())\n\
                       return 0\n\
                   }\n";
    let (program, _) = lower(c, primary);
    let plan = plan_monomorphic_specializations(&program)
        .expect("closing the inner generic call should seal target-operation evidence");
    assert_eq!(plan.compiler_operations().len(), 1);
    assert_external_evidence_target(&program, &plan, "inner", ExternalKind::CompilerOperation);
    assert_eq!(
        planned_function_names(&program, &plan),
        ["inner", "main", "make_unit", "retain", "wrap"],
        "the target operation contributes no Lace body",
    );

    let specialized = dump_type_specialized_lir(&program, &plan);
    assert!(specialized.contains("compiler_operation C.equal"));
    assert!(!specialized.contains("function equal"));
    let sealed = monomorphize_lir(&program)
        .expect("nested target-operation evidence should cross publication");
    assert_eq!(sealed.compiler_operations().len(), 1);
    assert_monomorphic_external_evidence_target(&sealed, "inner", ExternalKind::CompilerOperation);
    assert_eq!(
        monomorphic_function_names(&sealed),
        ["inner", "main", "make_unit", "retain", "wrap"],
    );
}

#[test]
fn a_dormant_foreign_requirement_mapping_does_not_enter_native_reachability() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let primary = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
                   interface Releasable { unsafe func release() -> Unit }\n\
                   implement Releasable for Int32 {}\n\
                   func main() -> Int32 { return 0 }\n";
    let (program, _) = lower("", primary);
    let plan = plan_monomorphic_specializations(&program)
        .expect("an unselected external witness mapping is not native reachability");

    assert_eq!(program.foreign_function_declarations().len(), 1);
    assert!(plan.foreign_functions().is_empty());
    assert!(plan.compiler_operations().is_empty());
    assert_eq!(plan.instances().len(), 1);
    assert_eq!(function_name(&program, &plan), "main");

    let sealed = monomorphize_lir(&program)
        .expect("dormant external evidence needs no monomorphic declaration");
    assert!(sealed.foreign_functions().is_empty());
    assert!(sealed.compiler_operations().is_empty());
}

#[derive(Clone, Copy)]
enum ExternalKind {
    ForeignFunction,
    CompilerOperation,
}

/// Proves that evidence points at an inventory identity, not at an invented
/// body-bearing instance. The typed resolver check also catches an ID copied
/// from generic LIR instead of one freshly owned by the plan.
fn assert_external_evidence_target(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    consumer_name: &str,
    expected: ExternalKind,
) {
    let consumer = plan
        .instances()
        .iter()
        .find(|instance| {
            function_name_for_template(program, instance.key().template()) == consumer_name
        })
        .unwrap_or_else(|| panic!("expected planned consumer `{consumer_name}`"));
    let [evidence] = consumer.evidence() else {
        panic!("`{consumer_name}` should retain exactly one conformance table")
    };
    let [target] = evidence.requirement_targets() else {
        panic!("the conformance should retain exactly one requirement target")
    };
    match (expected, target) {
        (ExternalKind::ForeignFunction, PlannedCallable::ForeignFunction(id)) => {
            assert!(plan.foreign_function(*id).is_some());
        }
        (ExternalKind::CompilerOperation, PlannedCallable::CompilerOperation(id)) => {
            assert!(plan.compiler_operation(*id).is_some());
        }
        _ => panic!("the evidence selected the wrong callable provider: {target:?}"),
    }
}

fn assert_monomorphic_external_evidence_target(
    program: &MonomorphicLIRProgram,
    consumer_name: &str,
    expected: ExternalKind,
) {
    let consumer = monomorphic_function_named(program, consumer_name);
    let [evidence] = consumer.evidence() else {
        panic!("`{consumer_name}` should retain exactly one sealed conformance table")
    };
    let [target] = evidence.requirement_targets() else {
        panic!("the sealed conformance should retain exactly one requirement target")
    };
    match (expected, target) {
        (ExternalKind::ForeignFunction, MonomorphicLIRCallable::ForeignFunction(id)) => {
            assert!(program.foreign_function(*id).is_some());
        }
        (ExternalKind::CompilerOperation, MonomorphicLIRCallable::CompilerOperation(id)) => {
            assert!(program.compiler_operation(*id).is_some());
        }
        _ => panic!("the sealed evidence selected the wrong provider: {target:?}"),
    }
}

fn planned_function_names<'program>(
    program: &'program GenericLIRProgram,
    plan: &MonomorphizationPlan,
) -> Vec<&'program str> {
    let mut names = plan
        .instances()
        .iter()
        .map(|instance| function_name_for_template(program, instance.key().template()))
        .collect::<Vec<_>>();
    names.sort_unstable();
    names
}

fn monomorphic_function_names(program: &MonomorphicLIRProgram) -> Vec<&str> {
    let mut names = program
        .functions()
        .iter()
        .map(MonomorphicLIRFunction::display_name)
        .collect::<Vec<_>>();
    names.sort_unstable();
    names
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == expected_name)
        .unwrap_or_else(|| panic!("expected monomorphic function `{expected_name}`"))
}

fn function_name_for_template(
    program: &GenericLIRProgram,
    template: lace_ir::GenericLIRFunctionID,
) -> &str {
    let function = program
        .function(template)
        .expect("a planned instance names a source function template");
    program
        .declaration(function.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .expect("the fixture functions have written names")
}

fn function_name<'program>(
    program: &'program GenericLIRProgram,
    plan: &'program MonomorphizationPlan,
) -> &'program str {
    let [instance] = plan.instances() else {
        panic!("the dormant fixture should plan only main")
    };
    let function = program
        .function(instance.key().template())
        .expect("the planned root should resolve in generic LIR");
    program
        .declaration(function.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .expect("the planned source root should retain its written name")
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

/// Checks and lowers one application against a fixture-owned C environment.
///
/// Keeping the target operation and its conformance in the environment module
/// is essential: target declarations are authenticated there, while the
/// primary source can make the resulting witness reachable only through normal
/// qualified lookup.
fn lower(c_extension: &str, primary_source: &str) -> (GenericLIRProgram, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c_source = format!("{C_TARGET_SOURCE}{c_extension}");
    let c = parse_plain_module(&mut sources, "protocol-witness-c.lace", &c_source)
        .expect("the external-witness C environment should parse");
    let primary = parse_plain_module(
        &mut sources,
        "protocol-witness-primary.lace",
        primary_source,
    )
    .expect("the external-witness application should parse");
    let primary_id = primary.source_id();
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(1, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the external protocol witness fixture should pass semantic checking");
    let program = lower_checked_program(&checked)
        .expect("generic LIR should retain the checked external witness graph");
    (program, primary_id)
}
