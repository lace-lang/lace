//! Black-box contract for the current LLVM enum capability boundary.
//!
//! Sealed monomorphic LIR deliberately retains payload-free enums without
//! selecting a tag or storage representation. LLVM lowering must reject that
//! logical inventory before creating backend state until a later increment
//! specifies and implements the physical representation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationErrorKind, TargetArtifactFormat,
};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, monomorphize_lir};
use lace_sema::{check_module, KernelSyntaxInput};
use lace_source::SourceManager;

#[test]
fn a_reachable_payload_free_enum_is_a_structured_backend_refusal() {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let module = parse_plain_module(
        &mut sources,
        "enum-runtime-readiness-contract.lace",
        "enum Direction { case North; case South }\n\
         func north() -> Direction { return Direction.North() }\n\
         func classify(value: Direction) -> Int32 {\n\
             return match value {\n\
                 default: 2\n\
                 case .North: 1\n\
             }\n\
         }\n",
    )
    .expect("the enum backend-boundary contract should parse");
    let checked = check_module(KernelSyntaxInput::new(kernel.module()), module.module())
        .expect("payload-free enum construction and matching should pass semantic analysis");
    let generic = lower_checked_program(&checked)
        .expect("payload-free enum construction and matching should lower to generic LIR");
    let monomorphic = monomorphize_lir(&generic)
        .expect("logical enum operations should seal without a physical tag");

    let error =
        generate_target_artifact_with_llvm(&monomorphic, TargetArtifactFormat::TextualLLVMIR)
            .expect_err("LLVM should reject reachable enums before selecting a representation");

    assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
    assert_eq!(
        error.to_string(),
        "LLVM lowering does not support reachable enum `Direction` yet",
    );
}
