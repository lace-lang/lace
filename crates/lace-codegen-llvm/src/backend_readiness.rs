//! Capability validation before sealed LIR enters LLVM lowering.
//!
//! Monomorphic LIR can grow a logical runtime vocabulary before this backend
//! has chosen a physical representation for every case. The public generation
//! operation therefore validates the whole sealed graph before creating an
//! LLVM context. Once this check succeeds, private lowering code may treat any
//! unsupported logical type as a violated backend precondition rather than as
//! untrusted input or an invitation to guess a representation.

use lace_ir::{MonomorphicLIRExternalCallable, MonomorphicLIRProgram, MonomorphicLIRType};

use crate::LLVMCodeGenerationError;

/// Rejects the first sealed construct for which LLVM has no lowering.
///
/// Traversal follows the backend's dependency order: reachable external
/// callables, nominal field layouts, function signatures, then function
/// bodies. This makes the reported boundary deterministic and ensures no LLVM
/// object is created for a request that the backend cannot complete.
pub(super) fn validate_llvm_lowering_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    // External inventories are ordered by the planner's one reachability
    // traversal, including evidence-only targets. Reject them before scanning
    // body types so a target integer used by an external operation cannot hide
    // the more precise missing-call-lowering boundary.
    if let Some(callable) = program.reachable_external_callables().first() {
        match callable {
            MonomorphicLIRExternalCallable::ForeignFunction(id) => {
                let foreign = program
                    .foreign_function(*id)
                    .expect("LLVM readiness receives validated foreign identities");
                let symbol = program
                    .foreign_symbol_contract(foreign.linkage().symbol_contract())
                    .expect("LLVM readiness receives validated symbol linkage");
                return Err(LLVMCodeGenerationError::unsupported_lir(format!(
                    "LLVM code generation cannot lower reachable foreign callable `{}` (symbol `{}`) yet; external C ABI calls are described outside the source",
                    foreign.display_name(),
                    symbol.symbol(),
                )));
            }
            MonomorphicLIRExternalCallable::TargetOperation(id) => {
                let operation = program
                    .target_operation(*id)
                    .expect("LLVM readiness receives validated target-operation identities");
                return Err(LLVMCodeGenerationError::unsupported_lir(format!(
                    "LLVM code generation cannot lower reachable target operation `{}` yet; target-operation LLVM lowering is described outside the source",
                    operation.kind().qualified_name(),
                )));
            }
        }
    }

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
