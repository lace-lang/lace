//! Preflight validation of exact names in LLVM's artifact-wide global namespace.
//!
//! Monomorphic LIR validates Lace linkage names and canonical foreign symbols
//! independently because each inventory has its own identity and compatibility
//! rules. LLVM places both kinds of function in one global namespace. This
//! preflight joins those inventories before context creation so a valid sealed
//! program cannot reach private lowering with two incompatible meanings for one
//! name or with a foreign name that LLVM reserves for its own intrinsics.

use lace_ir::MonomorphicLIRProgram;

use crate::LLVMCodeGenerationError;

/// Rejects exact foreign names that LLVM cannot preserve as external entities.
///
/// Foreign declarations are intentionally not permitted to name a Lace-defined
/// function in the same artifact, even when the current physical signatures
/// happen to agree. A foreign callable promises a bodyless external entity;
/// silently binding it to a Lace body would merge distinct logical contracts
/// and make source behavior depend on an incidental native ABI coincidence.
pub(super) fn validate_llvm_global_namespace(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    for contract in program.reachable_foreign_symbol_contracts() {
        let symbol = contract.symbol();
        if symbol.as_bytes().starts_with(b"llvm.") {
            return Err(LLVMCodeGenerationError::unsupported_lir(format!(
                "LLVM code generation cannot preserve reachable foreign symbol `{symbol}` because names beginning with `llvm.` are reserved by LLVM",
            )));
        }

        if let Some(function) = program
            .functions()
            .iter()
            .find(|function| function.linkage_name().as_bytes() == symbol.as_bytes())
        {
            return Err(LLVMCodeGenerationError::unsupported_lir(format!(
                "LLVM code generation cannot preserve reachable foreign symbol `{symbol}` because it collides with Lace function `{}` at native linkage `{}`",
                function.display_name(),
                function.linkage_name(),
            )));
        }
    }

    Ok(())
}
