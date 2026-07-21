//! Capability validation at the sealed-LIR-to-LLVM boundary.
//!
//! Monomorphic LIR is a backend-independent runtime contract, so its valid
//! vocabulary may grow before this LLVM backend learns the corresponding
//! physical representation. Such a program is neither invalid Lace nor broken
//! compiler IR. This preflight classifies that deliberate implementation gap
//! before any LLVM state is allocated, leaving the lowerer free to exhaustively
//! implement exactly the subset admitted here.

use lace_ir::MonomorphicLIRProgram;

use crate::LLVMCodeGenerationError;

/// Rejects sealed runtime forms whose physical LLVM lowering is not implemented.
pub(super) fn validate_llvm_lir_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    // Monomorphic publication requires every nominal type and aggregate
    // instruction to resolve through a program-owned struct definition. The
    // definition inventory is therefore the complete, representation-neutral
    // signal for the unsupported aggregate subset: it covers signatures and
    // empty structs as well as construction, projection, and update operations.
    // later implementation will remove this gate when it predeclares LLVM nominal types
    // and implements those operations without changing the public error model.
    //
    if !program.struct_definitions().is_empty() {
        return Err(LLVMCodeGenerationError::unsupported_lir(
            "LLVM code generation does not support nominal structs or aggregate operations yet",
        ));
    }

    Ok(())
}
