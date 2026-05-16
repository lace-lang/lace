// # Emitting LLVM Artifacts
//
// Emission materializes the public artifact request once translation has
// produced LLVM IR. Textual LLVM IR is target-independent. Host object code
// delegates to the target module because object bytes depend on a target triple,
// CPU features, data layout, and LLVM's object writer.

// ## Dependencies
//
// Artifact emission depends on the public request/result types, the translator
// that builds LLVM IR, and the target layer that knows how to write object code.

use crate::{llvm_ir, target, LLVMArtifact, LLVMArtifactRequest, LLVMBackendError, LLVMTarget};
use lace_ir::LIRModule;

pub(super) fn emit_llvm_artifact(
    modules: &[LIRModule],
    artifact_request: LLVMArtifactRequest,
) -> Result<LLVMArtifact, LLVMBackendError> {
    match artifact_request {
        LLVMArtifactRequest::LLVMIR => emit_llvm_ir_artifact(modules).map(LLVMArtifact::LLVMIR),
        LLVMArtifactRequest::ObjectCode {
            target: LLVMTarget::Host,
        } => emit_host_object_artifact(modules).map(LLVMArtifact::ObjectCode),
    }
}

fn emit_llvm_ir_artifact(modules: &[LIRModule]) -> Result<String, LLVMBackendError> {
    llvm_ir::with_translated_llvm_module(modules, |llvm_module| {
        llvm_ir::verify_generated_llvm_module(llvm_module);

        Ok(llvm_module.print_to_string().to_string())
    })
}

fn emit_host_object_artifact(modules: &[LIRModule]) -> Result<Vec<u8>, LLVMBackendError> {
    llvm_ir::with_translated_llvm_module(modules, target::emit_host_object_code)
}
