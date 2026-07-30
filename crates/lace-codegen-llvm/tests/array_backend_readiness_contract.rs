//! Structured LLVM boundary for fixed arrays awaiting physical lowering.
//!
//! Compact Array meaning is complete in monomorphic LIR, but this checkpoint
//! intentionally stops before choosing LLVM layout and operations. Executable
//! Array storage must therefore produce one stable `UnsupportedLIR` result
//! before LLVM state is allocated. A descriptor retained only as metadata for
//! an impossible enum case is inert and must not block an otherwise scalar
//! program.

#[path = "../../lace-ir/tests/support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationErrorKind, TargetArtifactFormat,
};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, monomorphize_lir, MonomorphicLIRProgram};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn executable_arrays_fail_at_one_structured_backend_preflight() {
    let program = monomorphize(
        "func count(values: Array<2, Int32>) -> Int { return values.count }\n\
         func main() -> Int32 {\n\
             let _ = count([1, 2])\n\
             return 0\n\
         }\n",
    );
    let error = generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
        .expect_err("the following checkpoint owns complete LLVM Array lowering");
    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM code generation does not yet support fixed-array runtime layout and operations",
    );
}

#[test]
fn metadata_only_array_descriptors_do_not_claim_runtime_layout() {
    let program = monomorphize(
        "enum Never {}\n\
         enum Choice { case None; case Impossible(Array<2, Never>) }\n\
         func ignore(value: Choice) -> Int32 { return 0 }\n\
         func main() -> Int32 { return ignore(Choice.None()) }\n",
    );
    assert!(program
        .array_types()
        .iter()
        .all(|array| !array.requires_runtime_layout()));
    generate_target_artifact_with_llvm(&program, TargetArtifactFormat::TextualLLVMIR)
        .expect("metadata-only Array identity requires no LLVM carrier");
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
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
    let primary = parse_plain_module(&mut sources, "array-backend-readiness.lace", source)
        .expect("the Array readiness source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let known = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];
    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("the backend readiness contract should pass semantic analysis");
    let generic = lower_checked_program(&checked)
        .expect("fixed arrays should reach generic LIR before backend readiness");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "fixed arrays should seal before backend readiness: {:?}",
            error.diagnostics()
        )
    })
}
