//! LLVM readiness contract for sealed target-owned integer values.
//!
//! Monomorphic LIR owns the logical identities and mathematical values of
//! `C.Int`, `C.Size`, and `POSIX.SSize` before the LLVM backend chooses their
//! physical representation. Until that target adapter exists, the public
//! backend boundary must reject a valid sealed scalar program explicitly. It
//! must not infer a representation from Lace `Int32`, Rust integer types, or
//! LLVM defaults, and it must not let the private lowerer panic on valid LIR.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationErrorKind, TargetArtifactFormat,
};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, monomorphize_lir, MonomorphicLIRProgram};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::Target;

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

#[test]
fn sealed_target_integer_values_stop_at_the_explicit_llvm_readiness_boundary() {
    let program = target_integer_program();

    let error = generate_target_artifact_with_llvm(
        &program,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .expect_err("target-owned integers must await the target-aware LLVM adapter");

    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM code generation cannot lower target-owned integer runtime type `C.Int` yet",
    );
}

/// Checks and seals all three initial target integers without an external call.
///
/// Keeping the values in ordinary Lace functions isolates the backend type
/// boundary from the separate external-call publication work. Function order
/// makes `C.Int` the deterministic first unsupported type reported by LLVM
/// readiness validation.
fn target_integer_program() -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "llvm-boundary-c.lace", C_SOURCE)
        .expect("the complete C target component should parse");
    let posix = parse_plain_module(&mut sources, "llvm-boundary-posix.lace", POSIX_SOURCE)
        .expect("the complete POSIX target component should parse");
    let primary = parse_plain_module(
        &mut sources,
        "llvm-target-scalar-boundary.lace",
        "import C\n\
         import POSIX\n\
         func c_int() -> C.Int { return 2_147_483_647 }\n\
         func c_size() -> C.Size { return 18_446_744_073_709_551_615 }\n\
         func posix_ssize() -> POSIX.SSize { return 9_223_372_036_854_775_807 }\n",
    )
    .expect("the target-scalar source should parse");

    let c_chunks = [ModuleSyntaxInput::new(11, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(17, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("all target integer literals should pass selected-target checking");
    let generic = lower_checked_program(&checked)
        .expect("target integer types and mathematical values should lower generically");

    monomorphize_lir(&generic)
        .expect("the three target integer identities should seal before LLVM lowering")
}
