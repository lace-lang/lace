//! Capability checking between sealed monomorphic LIR and LLVM lowering.
//!
//! Monomorphic LIR is a backend-independent runtime program, so its vocabulary
//! can grow before this crate has selected an LLVM representation for every
//! admitted value. The **backend capability preflight** rejects such a program
//! through the public error path before LLVM construction begins. It does not
//! revalidate owner, use-definition, or type-equality invariants already proved
//! when the program was sealed.

use lace_ir::{MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRType};

use crate::LLVMCodeGenerationError;

/// Rejects runtime forms for which this backend has no LLVM representation.
///
/// A Unit value can occur in a function signature or as an instruction result.
/// Calls and returns refer to those already-typed values, so inspecting the
/// defining type positions covers their operands without duplicating sealed-LIR
/// validation. Matching the Unit operation as well keeps the executable
/// instruction vocabulary explicit at this boundary.
pub(super) fn ensure_llvm_backend_supports_program(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    for function in program.functions() {
        ensure_type_is_supported(function.return_type())?;
        for parameter in function.parameters() {
            ensure_type_is_supported(parameter.type_())?;
        }
        for block in function.blocks() {
            for instruction in block.instructions() {
                match instruction.kind() {
                    MonomorphicLIRInstructionKind::UnitConstant => {
                        return Err(unsupported_unit_value())
                    }
                    MonomorphicLIRInstructionKind::IntegerConstant(_)
                    | MonomorphicLIRInstructionKind::Call { .. } => {}
                }
                ensure_type_is_supported(instruction.result_type())?;
            }
        }
    }
    Ok(())
}

fn ensure_type_is_supported(type_: MonomorphicLIRType) -> Result<(), LLVMCodeGenerationError> {
    match type_ {
        MonomorphicLIRType::Unit => Err(unsupported_unit_value()),
        MonomorphicLIRType::Int32 => Ok(()),
    }
}

fn unsupported_unit_value() -> LLVMCodeGenerationError {
    LLVMCodeGenerationError::unsupported_lir(
        "LLVM code generation does not support Unit values yet",
    )
}
