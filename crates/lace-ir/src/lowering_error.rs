//! Diagnostics emitted while translating checked HIR into generic LIR.
//!
//! Semantic checking has already rejected invalid Lace programs before this
//! boundary. The errors here therefore describe a checked construct whose
//! meaning the current generic LIR cannot yet preserve. Violations of checked-
//! HIR or generic-LIR invariants remain internal compiler errors.

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;

/// Error returned when lowering cannot produce one complete generic LIR program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweringError {
    pub(crate) diagnostics: Vec<Diagnostic>,
}

impl LoweringError {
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
