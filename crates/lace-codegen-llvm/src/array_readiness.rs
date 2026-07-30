//! Honest capability boundary for fixed arrays not lowered by LLVM.
//!
//! Monomorphic LIR can already describe compact `Array<N, T>` identities,
//! construction, and structural count without choosing physical layout. The
//! LLVM adapter must not learn a partial or accidental representation by
//! falling through tuple or nominal-product code. This preflight rejects
//! exactly Arrays reached by executable storage unless the backend provides
//! their complete zero-size and positive-count layouts together with operation
//! lowering.
//!
//! Metadata-only descriptors remain inert. They can be needed to name an
//! impossible enum payload or the element of a zero-count parent without
//! requiring any LLVM carrier of their own.

use lace_ir::MonomorphicLIRProgram;

use crate::LLVMCodeGenerationError;

/// Rejects the executable Array surface before any LLVM object is allocated.
pub(super) fn validate_array_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    if program
        .array_types()
        .iter()
        .any(|array| array.requires_runtime_layout())
    {
        return Err(LLVMCodeGenerationError::unsupported_lir(
            "LLVM code generation does not yet support fixed-array runtime layout and operations",
        ));
    }
    Ok(())
}
