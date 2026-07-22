//! Capability validation before sealed LIR enters LLVM lowering.
//!
//! Monomorphic LIR can grow a logical runtime vocabulary before this backend
//! has chosen a physical representation for every case. The public generation
//! operation therefore validates the whole sealed graph before creating an
//! LLVM context. Once this check succeeds, private lowering code may treat any
//! unsupported logical type as a violated backend precondition rather than as
//! untrusted input or an invitation to guess a representation.

use lace_ir::{MonomorphicLIRProgram, MonomorphicLIRType};

use crate::LLVMCodeGenerationError;

/// Rejects the first sealed runtime type for which LLVM has no lowering.
///
/// Traversal follows the backend's dependency order: nominal field layouts,
/// function signatures, then function bodies. This makes the reported type
/// deterministic and ensures no LLVM object is created for a request that the
/// backend cannot complete.
pub(super) fn validate_llvm_lowering_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    for definition in program.struct_definitions() {
        for field in definition.fields() {
            require_supported_type(field.type_())?;
        }
    }

    for function in program.functions() {
        for parameter in function.parameters() {
            require_supported_type(parameter.type_())?;
        }
        require_supported_type(function.return_type())?;

        for block in function.blocks() {
            for parameter in block.parameters() {
                require_supported_type(parameter.type_())?;
            }
            for instruction in block.instructions() {
                require_supported_type(instruction.result_type())?;
            }
        }
    }

    Ok(())
}

/// Checks one logical type without choosing or consulting an LLVM type.
fn require_supported_type(type_: MonomorphicLIRType) -> Result<(), LLVMCodeGenerationError> {
    let MonomorphicLIRType::TargetInteger(type_) = type_ else {
        return Ok(());
    };

    Err(LLVMCodeGenerationError::unsupported_lir(format!(
        "LLVM code generation cannot lower target-owned integer runtime type `{}` yet",
        type_.qualified_name(),
    )))
}
