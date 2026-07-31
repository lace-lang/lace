//! LLVM readiness for explicit integer scalar-boundary comparisons.
//!
//! Lace's semantic conversion contract is neutral with respect to future
//! targets wider than 64 bits. The current LLVM adapter, however, constructs
//! signed and unsigned comparison bounds through Inkwell's `u64` constant API.
//! Every reachable source and destination width must therefore pass this
//! explicit capability gate before LLVM state or instructions are created.
//! Rejecting here keeps wider valid sealed LIR a structured unsupported request
//! rather than truncating a bound or failing inside private lowering.

use lace_ir::{
    MonomorphicLIRCompilerOperationKind, MonomorphicLIRProgram, MonomorphicLIRScalarIntegerDomain,
};

use crate::LLVMCodeGenerationError;

const MAX_BOUNDARY_INTEGER_WIDTH: u16 = 64;

/// Rejects scalar domains wider than the current bound-constant adapter.
pub(super) fn validate_scalar_boundary_readiness(
    program: &MonomorphicLIRProgram,
) -> Result<(), LLVMCodeGenerationError> {
    for operation in program.compiler_operations() {
        let MonomorphicLIRCompilerOperationKind::ScalarBoundary(kind) = operation.kind() else {
            continue;
        };
        let range = operation
            .scalar_range()
            .expect("sealed scalar boundaries retain exact range evidence");
        validate_supported_width(
            kind.qualified_name(),
            "source",
            domain_width(range.source()),
        )?;
        validate_supported_width(
            kind.qualified_name(),
            "destination",
            domain_width(range.destination()),
        )?;
    }
    Ok(())
}

fn domain_width(domain: MonomorphicLIRScalarIntegerDomain) -> u16 {
    match domain {
        MonomorphicLIRScalarIntegerDomain::Byte => 8,
        MonomorphicLIRScalarIntegerDomain::Int32 => 32,
        MonomorphicLIRScalarIntegerDomain::LaceInt(layout) => layout.bit_width(),
        MonomorphicLIRScalarIntegerDomain::Target { layout, .. } => layout.bit_width(),
    }
}

fn validate_supported_width(
    operation: &str,
    endpoint: &str,
    width: u16,
) -> Result<(), LLVMCodeGenerationError> {
    if width > MAX_BOUNDARY_INTEGER_WIDTH {
        return Err(LLVMCodeGenerationError::unsupported_lir(format!(
            "{operation} has a {endpoint} integer width of {width} bits, exceeding the current LLVM scalar-boundary capacity of {MAX_BOUNDARY_INTEGER_WIDTH} bits",
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::LLVMCodeGenerationErrorKind;

    use super::*;

    #[test]
    fn width_capacity_failure_is_structured_before_instruction_lowering() {
        let error = validate_supported_width("Future.convert", "destination", 65)
            .expect_err("the current boundary-constant adapter stops at 64 bits");
        assert_eq!(error.kind(), LLVMCodeGenerationErrorKind::UnsupportedLIR);
        assert!(error.to_string().contains("65 bits"));
        assert!(error.to_string().contains("capacity of 64 bits"));
    }
}
