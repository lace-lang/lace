//! Diagnostics emitted while proving that reachable generic LIR is finite and closed.
//!
//! Planning happens after semantic checking and generic-LIR lowering. Errors at
//! this boundary therefore describe valid checked programs that require a
//! dynamic-generic capability the native prototype does not yet provide. Broken
//! generic-LIR ownership or shape remains an internal compiler error.

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;

/// Failure to construct one complete reachable monomorphization plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphizationPlanningError {
    pub(crate) diagnostics: Vec<Diagnostic>,
}

impl MonomorphizationPlanningError {
    /// Returns the focused readiness diagnostics for this atomic request.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for MonomorphizationPlanningError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("monomorphization planning failed"),
            [diagnostic] => write!(
                formatter,
                "monomorphization planning failed: {}",
                diagnostic.message()
            ),
            diagnostics => write!(
                formatter,
                "monomorphization planning failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for MonomorphizationPlanningError {}

/// Failure to construct one complete sealed monomorphic LIR program.
///
/// Planning failures and final runtime-representation failures share the same
/// diagnostic vocabulary, but this type names the whole atomic operation
/// rather than implying that every error arose during graph discovery.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MonomorphizationError {
    pub(crate) diagnostics: Vec<Diagnostic>,
}

impl MonomorphizationError {
    /// Returns the source-anchored reasons no complete program was published.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl From<MonomorphizationPlanningError> for MonomorphizationError {
    fn from(error: MonomorphizationPlanningError) -> Self {
        Self {
            diagnostics: error.diagnostics,
        }
    }
}

impl fmt::Display for MonomorphizationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("monomorphization failed"),
            [diagnostic] => write!(
                formatter,
                "monomorphization failed: {}",
                diagnostic.message()
            ),
            diagnostics => write!(
                formatter,
                "monomorphization failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for MonomorphizationError {}
