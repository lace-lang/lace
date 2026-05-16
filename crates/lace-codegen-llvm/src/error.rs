// # Backend Failure Reporting
//
// Backend failures are not user-language diagnostics. Semantic analysis has
// already accepted the program before LIR reaches this crate. The errors here
// classify backend availability, explicit backend limitations, target
// environment failures, and failures reported by LLVM itself. Broken LIR
// structure remains an internal compiler bug and is handled by panicking at the
// point where the violated invariant is observed.

// ## Dependencies
//
// The error type uses standard Rust error traits for propagation and Lace
// diagnostics only when a backend limitation can still point at source-derived
// spans.

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;

/// Category of failure reported by the LLVM backend.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LLVMBackendErrorKind {
    /// This build was compiled without the LLVM backend implementation.
    ///
    BackendUnavailable,
    /// The input crossed the LIR boundary, but this backend slice cannot emit it yet.
    ///
    UnsupportedBackendCapability,
    /// LLVM could not provide the requested target environment.
    ///
    TargetUnavailable,
    /// LLVM failed while materializing the requested artifact.
    ///
    LLVMFailure,
}

/// Error returned when the LLVM backend cannot produce the requested artifact.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LLVMBackendError {
    kind: LLVMBackendErrorKind,
    message: String,
    diagnostics: Vec<Diagnostic>,
}

impl LLVMBackendError {
    /// Returns the backend-failure category.
    ///
    pub fn kind(&self) -> LLVMBackendErrorKind {
        self.kind
    }

    /// Returns backend diagnostics with source-derived spans.
    ///
    /// These diagnostics describe explicit backend limitations. They are not
    /// Lace-language diagnostics from semantic checking.
    ///
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    #[cfg(not(feature = "llvm"))]
    pub(crate) fn backend_unavailable() -> Self {
        Self {
            kind: LLVMBackendErrorKind::BackendUnavailable,
            message: "LLVM backend is not available; rebuild with the `llvm` Cargo feature"
                .to_owned(),
            diagnostics: Vec::new(),
        }
    }

    #[cfg(feature = "llvm")]
    pub(crate) fn unsupported_backend_capability(diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            kind: LLVMBackendErrorKind::UnsupportedBackendCapability,
            message: "LLVM backend does not support the requested LIR yet".to_owned(),
            diagnostics,
        }
    }

    #[cfg(feature = "llvm")]
    pub(crate) fn target_unavailable(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMBackendErrorKind::TargetUnavailable,
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }

    #[cfg(feature = "llvm")]
    pub(crate) fn llvm_failure(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMBackendErrorKind::LLVMFailure,
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }
}

impl fmt::Display for LLVMBackendError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str(&self.message),
            [diagnostic] => write!(formatter, "{}: {}", self.message, diagnostic.message()),
            diagnostics => write!(
                formatter,
                "{} with {} diagnostics",
                self.message,
                diagnostics.len()
            ),
        }
    }
}

impl Error for LLVMBackendError {}
