//! Failure to publish a complete generic-LIR program from checked semantics.
//!
//! Semantic checking accepts Lace programs independently of the runtime
//! representations and operations implemented by later compiler stages. The
//! checked-to-LIR boundary must therefore reject checked field types whose
//! runtime representation is unavailable and checked operations such as Array
//! indexing whose LIR vocabulary has not landed, without weakening the
//! language. Runtime-ready nominal definitions are preserved; unsupported
//! source facts remain anchored so the driver can report a prototype capability
//! boundary instead of mistaking valid Lace for an internal compiler defect.
//!
//! Lowering stays atomic. [`GenericLIRLoweringError`] owns every diagnostic
//! found by the preflight, while a successful result owns the complete LIR
//! graph. No partially lowered program escapes either result.
//!

use std::error::Error;
use std::fmt;

use lace_diagnostics::Diagnostic;

/// Failure to preserve one checked program as a complete generic-LIR program.
///
/// Diagnostics describe valid checked types or operations outside the current
/// LIR vocabulary. Malformed checked semantic state remains an invariant
/// failure and is never converted into this user-facing capability error.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRLoweringError {
    pub(crate) diagnostics: Vec<Diagnostic>,
}

impl GenericLIRLoweringError {
    /// Returns the source-anchored reasons no generic-LIR program was published.
    ///
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for GenericLIRLoweringError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("generic-LIR lowering failed"),
            [diagnostic] => write!(
                formatter,
                "generic-LIR lowering failed: {}",
                diagnostic.message()
            ),
            diagnostics => write!(
                formatter,
                "generic-LIR lowering failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for GenericLIRLoweringError {}
