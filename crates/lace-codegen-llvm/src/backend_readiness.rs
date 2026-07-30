//! Explicit readiness checks at the sealed-LIR/LLVM boundary.
//!
//! Monomorphic LIR is backend-independent and can preserve logical language
//! constructs before this LLVM adapter has selected their physical form.
//! Rejecting those constructs here keeps the earlier representations truthful
//! and prevents a payload-free lowering from silently erasing newly preserved
//! operands. Each unsupported case should leave this module only when the
//! corresponding LLVM representation and operations are complete.

use lace_ir::MonomorphicLIRProgram;

use crate::LLVMCodeGenerationError;

/// Rejects sealed constructs whose LLVM representation is not yet defined.
pub(super) fn validate_llvm_backend_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    for enumeration in program.enum_definitions() {
        if enumeration
            .cases()
            .iter()
            .any(|case| !case.payload().is_empty())
        {
            return Err(LLVMCodeGenerationError::unsupported_lir(format!(
                "LLVM code generation does not yet support payload-bearing enum `{}`",
                enumeration.display_name(),
            )));
        }
    }
    Ok(())
}
