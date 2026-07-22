//! Capability validation before sealed LIR enters LLVM lowering.
//!
//! Monomorphic LIR can publish a callable before this backend implements its
//! physical call sequence. The public generation operation therefore validates
//! the ordered external inventory before creating an LLVM context. Scalar
//! target operations are supported; foreign functions remain the explicit
//! later implementation boundary.

use lace_ir::{MonomorphicLIRExternalCallable, MonomorphicLIRProgram};

use crate::LLVMCodeGenerationError;

/// Rejects the first reachable foreign callable in deterministic ledger order.
///
/// Supported target operations are skipped, including evidence-only entries,
/// so a later foreign callable cannot hide behind an earlier `C.equal`.
pub(super) fn validate_llvm_lowering_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    // Target operations are native backend operations now, including entries
    // retained only by conformance evidence. Foreign functions remain the next
    // unsupported external boundary. Scan the complete ordered ledger so an
    // earlier supported target operation cannot hide a later foreign call.
    for callable in program.reachable_external_callables() {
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
            MonomorphicLIRExternalCallable::TargetOperation(_) => {}
        }
    }

    Ok(())
}
