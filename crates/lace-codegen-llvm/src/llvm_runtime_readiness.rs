//! Capability boundary between logical monomorphic enums and LLVM layout.
//!
//! Monomorphic LIR can preserve a reachable payload-free enum without choosing
//! its tag width or storage representation. LLVM lowering must not infer those
//! decisions. This preflight rejects exactly the reachable sealed enum
//! inventory before any LLVM context, type, declaration, or function body is
//! created.

use lace_ir::MonomorphicLIRProgram;

use crate::LLVMCodeGenerationError;

/// Rejects logical sealed forms whose physical LLVM representation is deferred.
///
/// Monomorphic enum definitions are already the reachable runtime inventory,
/// so the first definition is deterministic diagnostic evidence. Success
/// guarantees that later LLVM type and instruction matches cannot encounter an
/// enum; failure occurs before the caller creates an LLVM context or module.
pub(super) fn validate_llvm_runtime_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    let Some(enumeration) = program.enum_definitions().first() else {
        return Ok(());
    };
    Err(LLVMCodeGenerationError::unsupported_lir(format!(
        "LLVM lowering does not support reachable enum `{}` yet",
        enumeration.display_name(),
    )))
}
