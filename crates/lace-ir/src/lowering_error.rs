//! Diagnostics emitted while translating checked HIR into generic LIR.
//!
//! Semantic checking has already rejected invalid Lace programs before this
//! boundary. The errors here therefore describe a checked construct whose
//! meaning the current generic LIR cannot yet preserve. Violations of checked-
//! HIR or generic-LIR invariants remain internal compiler errors.

use std::error::Error;
use std::fmt;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;

/// Error returned when lowering cannot produce one complete generic LIR program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweringError {
    pub(crate) diagnostics: Vec<Diagnostic>,
}

impl LoweringError {
    /// Reports the temporary generic-LIR boundary for a checked conditional.
    ///
    /// Semantic checking has already established the construct's meaning. The
    /// diagnostic therefore identifies missing representation support rather
    /// than blaming valid source syntax or treating the HIR as malformed.
    pub(crate) fn conditional_statement(span: Span) -> Self {
        Self {
            diagnostics: vec![Diagnostic::new(
                Severity::Error,
                "conditional statements are not lowered to generic LIR yet",
                Label::new(
                    span,
                    "this checked conditional requires structured control-flow lowering",
                ),
            )],
        }
    }

    /// Returns every structured diagnostic emitted by the atomic lowering request.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for LoweringError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("lowering failed"),
            [diagnostic] => write!(formatter, "lowering failed: {}", diagnostic.message()),
            diagnostics => write!(
                formatter,
                "lowering failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for LoweringError {}
