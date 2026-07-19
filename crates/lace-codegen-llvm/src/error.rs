// # Reporting LLVM Code Generation Failures
//
// LLVM code generation starts after semantic analysis and LIR lowering have
// accepted the program. User-language diagnostics should already have been
// reported before LIR reaches this crate. The errors here classify explicit
// code-generation limitations, target environment failures, and failures
// reported by LLVM itself. Broken LIR structure remains an internal compiler bug
// and is handled by panicking at the point where the violated invariant is
// observed.

// ## Dependencies
//
// The error type uses standard Rust error traits for propagation and Lace
// diagnostics only when a code-generation limitation can still point at
// source-derived spans.

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;

/// Category of failure reported by LLVM code generation.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LLVMCodeGenerationErrorKind {
    /// The input crossed the LIR boundary, but this code generator cannot generate it yet.
    ///
    UnsupportedCodeGenerationCapability,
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
    diagnostics: Vec<Diagnostic>,
}

impl LLVMCodeGenerationError {
    /// Returns the code-generation failure category.
    ///
    pub fn kind(&self) -> LLVMCodeGenerationErrorKind {
        self.kind
    }

    /// Returns code-generation diagnostics with source-derived spans.
    ///
    /// These diagnostics describe explicit code-generation limitations. They are
    /// not Lace-language diagnostics from semantic checking.
    ///
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub(crate) fn unsupported_code_generation_capability(diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability,
            message: "LLVM code generator does not support the requested LIR yet".to_owned(),
            diagnostics,
        }
    }

    /// Reports a capability boundary for compiler-owned IR with no source anchor.
    pub(crate) fn unsupported_code_generation_capability_without_span(
        message: impl Into<String>,
    ) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability,
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }

    pub(crate) fn target_unavailable(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::TargetUnavailable,
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }

    pub(crate) fn llvm_failure(message: impl Into<String>) -> Self {
        Self {
            kind: LLVMCodeGenerationErrorKind::LLVMFailure,
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }
}

impl fmt::Display for LLVMCodeGenerationError {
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

impl Error for LLVMCodeGenerationError {}
