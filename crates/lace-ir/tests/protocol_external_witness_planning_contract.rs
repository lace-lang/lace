//! Specialization-planning contracts for external protocol witnesses.
//!
//! Semantic checking selects requirement implementations and generic LIR owns
//! the resulting witness graph. The specialization planner must therefore find
//! an external callable by following only reachable evidence, including a
//! generic call nested inside an ordinary selected requirement implementation.
//! Until later implementation gives those callables a monomorphic representation, each
//! reachable mapping stops at one source-anchored capability diagnostic.
//! Merely declaring the same conformance must not make native planning fail.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_diagnostics::Diagnostic;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    lower_checked_program, plan_monomorphic_specializations, GenericLIRProgram,
    MonomorphizationPlan,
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
fn a_reachable_foreign_requirement_mapping_reports_the_concrete_generic_call() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    const CALL: &str = "retain(0)";
    let primary = "foreign(\"C\", symbol: \"release_symbol\") unsafe func release();\n\
                   interface Releasable { unsafe func release() -> Unit }\n\
                   implement Releasable for Int32 {}\n\
                   func retain<T: Releasable>(value: T) -> T { return value }\n\
                   func main() -> Int32 { return retain(0) }\n";
    let (program, primary_source) = lower("", primary);
    let error = plan_monomorphic_specializations(&program)
        .expect_err("a reachable foreign witness needs later implementation monomorphic lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable foreign witness should produce one focused diagnostic")
    };

    assert_external_witness_diagnostic(
        diagnostic,
        primary,
        primary_source,
        CALL,
        "native specialization cannot seal a foreign-function protocol requirement implementation",
        "this call makes conformance evidence selecting foreign function `release` (symbol `release_symbol`) reachable",
    );
}

#[test]
fn a_reachable_target_operation_mapping_reports_the_concrete_generic_call() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    const CALL: &str = "C.retain(make_unit())";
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
    let (program, primary_source) = lower(c, primary);
    let error = plan_monomorphic_specializations(&program)
        .expect_err("a reachable target-operation witness needs later implementation monomorphic lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable target-operation witness should produce one focused diagnostic")
    };

    assert_external_witness_diagnostic(
        diagnostic,
        primary,
        primary_source,
        CALL,
        "native specialization cannot seal a target-operation protocol requirement implementation",
        "this call makes conformance evidence selecting target operation `C.equal` reachable",
    );
}

#[test]
fn nested_foreign_evidence_hidden_by_an_ordinary_witness_target_is_still_reachable() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    const CALL: &str = "inner(value)";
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
    let (program, primary_source) = lower("", primary);
    let error = plan_monomorphic_specializations(&program)
        .expect_err("closing Wrapped<Int32> must inspect its nested Releasable evidence");
    let [diagnostic] = error.diagnostics() else {
        panic!("the nested external witness should produce one focused diagnostic")
    };

    assert_external_witness_diagnostic(
        diagnostic,
        primary,
        primary_source,
        CALL,
        "native specialization cannot seal a foreign-function protocol requirement implementation",
        "this call makes conformance evidence selecting foreign function `release` (symbol `release_symbol`) reachable",
    );
}

#[test]
fn nested_target_operation_evidence_hidden_by_an_ordinary_witness_target_is_still_reachable() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    const CALL: &str = "C.inner(value)";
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
    let (program, primary_source) = lower(c, primary);
    let error = plan_monomorphic_specializations(&program)
        .expect_err("closing the inner generic call must inspect its target-operation evidence");
    let [diagnostic] = error.diagnostics() else {
        panic!("the nested target-operation witness should produce one focused diagnostic")
    };

    assert_external_witness_diagnostic(
        diagnostic,
        primary,
        primary_source,
        CALL,
        "native specialization cannot seal a target-operation protocol requirement implementation",
        "this call makes conformance evidence selecting target operation `C.equal` reachable",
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
    assert_eq!(plan.instances().len(), 1);
    assert_eq!(function_name(&program, &plan), "main");
}

fn assert_external_witness_diagnostic(
    diagnostic: &Diagnostic,
    primary: &str,
    primary_source: SourceID,
    call: &str,
    expected_message: &str,
    expected_label: &str,
) {
    assert_eq!(diagnostic.message(), expected_message);
    assert_eq!(diagnostic.primary().message(), expected_label);
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        primary
            .find(call)
            .unwrap_or_else(|| panic!("the fixture should contain `{call}`")),
    );
    assert_eq!(diagnostic.primary().span().len(), call.len());
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("later implementation")));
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
