// # Reporting LLVM Code Generation Failures
//
// LLVM code generation starts after semantic analysis, generic-LIR lowering,
// and monomorphization have accepted the program. Failures reported through
// this API therefore concern either the backend's explicitly bounded LIR
// vocabulary and exact native-name contracts, the target environment, or
// artifact materialization. A valid sealed program that LLVM cannot represent
// without violating one of those contracts is an unsupported backend request;
// broken sealed LIR or invalid generated LLVM IR remains an internal compiler
// bug and is handled where the invariant is violated.

// ## Dependencies
//
// The error type uses standard Rust error traits for propagation. It needs no
// source-diagnostic dependency because only sealed monomorphic LIR can satisfy
// the public backend API.

use std::error::Error;
use std::fmt;

/// Category of failure reported by LLVM code generation.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LLVMCodeGenerationErrorKind {
    /// A valid sealed program cannot be represented without contract loss.
    ///
    UnsupportedLIR,
    /// LLVM could not provide the requested target environment.
    ///
    TargetUnavailable,
    /// LLVM failed while materializing the requested target artifact.
    ///
    LLVMFailure,
}

/// Error returned when LLVM cannot produce the requested target artifact.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LLVMCodeGenerationError {
    kind: LLVMCodeGenerationErrorKind,
    message: String,
}

impl LLVMCodeGenerationError {
    /// Returns the code-generation failure category.
    ///
    pub fn kind(&self) -> LLVMCodeGenerationErrorKind {
        self.kind
    }

    /// Records a valid sealed program outside this backend's representation.
    pub(crate) fn unsupported_lir(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::UnsupportedLIR,
            message: message.into(),
        }
    }

    /// Records failure to initialize or construct the requested target machine.
    pub(crate) fn target_unavailable(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::TargetUnavailable,
            message: message.into(),
        }
    }

    /// Records failure reported while LLVM materializes the requested artifact.
    pub(crate) fn llvm_failure(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::LLVMFailure,
            message: message.into(),
        }
    }
}

impl fmt::Display for LLVMCodeGenerationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl Error for LLVMCodeGenerationError {}
