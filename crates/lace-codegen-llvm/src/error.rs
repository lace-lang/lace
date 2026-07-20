// # Reporting LLVM Code Generation Failures
//
// LLVM code generation starts after semantic analysis, generic-LIR lowering,
// and monomorphization have accepted the program. The sealed runtime vocabulary
// is backend-independent, however, and can contain a form for which this crate
// has not yet selected an LLVM representation. The errors here distinguish that
// explicit capability boundary from target-environment and artifact failures.
// Broken sealed LIR or invalid generated LLVM IR remains an internal compiler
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
    /// The sealed program uses a runtime form this backend cannot represent.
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

    /// Records a valid sealed program outside the backend's current vocabulary.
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
