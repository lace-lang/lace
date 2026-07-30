//! LLVM cardinality readiness for fixed-array physical layout.
//!
//! Monomorphic LIR retains the exact nonnegative target-`Int` count, whereas
//! the Inkwell array-type API used by this adapter accepts an unsigned 32-bit
//! element count. Native lowering must reject a runtime-required shape outside
//! that current adapter capacity before allocating LLVM state; converting
//! through host `usize`, truncating, or panicking in layout formation would all
//! violate the backend boundary.
//!
//! Metadata-only descriptors remain inert because LLVM never forms their
//! carriers. Zero-count Arrays also bypass element layout, but their own count
//! is representable and their first-class empty carrier remains valid.

use lace_ir::MonomorphicLIRProgram;

use crate::LLVMCodeGenerationError;

/// Rejects Array counts that LLVM cannot represent before allocating LLVM state.
pub(super) fn validate_array_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    if let Some(array) = program
        .array_types()
        .iter()
        .find(|array| array.requires_runtime_layout() && u32::try_from(array.count()).is_err())
    {
        return Err(LLVMCodeGenerationError::unsupported_lir(format!(
            "fixed Array count {} exceeds the current LLVM adapter capacity {}",
            array.count(),
            u32::MAX,
        )));
    }
    Ok(())
}
