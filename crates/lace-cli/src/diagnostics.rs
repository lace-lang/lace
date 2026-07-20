//! Command-line presentation for structured compiler failures.
//!
//! Compiler stages own diagnostic meaning, and the driver owns the source
//! context that makes their spans useful. This module is the presentation
//! boundary: it turns those internal facts into either human-readable text or
//! the versioned JSON contract consumed by tools. Keeping the wire types here
//! prevents serialization concerns from leaking into source, syntax, semantic,
//! or IR representations.
//!
//! A failed invocation produces exactly one JSON object followed by a newline.
//! The object contains an ordered diagnostic array because one compiler stage
//! may report several related source problems atomically. Successful artifacts
//! remain on standard output; every function in this module writes only to
//! standard error.

use std::fmt::{self, Write};

use clap::ValueEnum;
use lace_diagnostics::{Diagnostic, HumanRenderer, Label, Severity};
use lace_driver::{CompileFailure, CompileFailureClass, CompileFailureDomain};
use lace_source::{SourceManager, Span};
use serde::Serialize;

const JSON_SCHEMA_VERSION: u32 = 1;
const JSON_FAILURE_KIND: &str = "failure";

/// User-selected representation for diagnostics emitted after argument parsing.
#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[allow(
    clippy::upper_case_acronyms,
    reason = "JSON is the established name of the diagnostic format."
)]
pub(crate) enum DiagnosticFormat {
    /// Render source-oriented prose for a person using a terminal.
    #[value(name = "human")]
    Human,
    /// Emit the versioned machine-readable failure schema.
    #[value(name = "json")]
    JSON,
}

/// Reports one driver failure through the selected command-line format.
pub(crate) fn report_compile_failure(format: DiagnosticFormat, failure: &CompileFailure) {
    let report = match WireFailure::from_compile_failure(failure, failure.diagnostics()) {
        Ok(report) => report,
        Err(error) => {
            report_projection_failure(format, &error);
            return;
        }
    };

    match format {
        DiagnosticFormat::Human => report_human_failure(
            failure.class(),
            failure.source_manager(),
            failure.diagnostics(),
            &report,
        ),
        DiagnosticFormat::JSON => report_json_failure(&report),
    }
}

/// Reports a CLI-owned failure that has no source diagnostic.
///
/// Output writes happen after the driver has returned successfully, while the
/// object-output precondition belongs to the CLI rather than the compiler
/// pipeline. Routing both through this function keeps their class, domain, and
/// stream behavior consistent with driver failures.
pub(crate) fn report_unlocated_failure(
    format: DiagnosticFormat,
    failure_class: CompileFailureClass,
    domain: CompileFailureDomain,
    message: impl Into<String>,
) {
    let report = WireFailure {
        schema_version: JSON_SCHEMA_VERSION,
        kind: JSON_FAILURE_KIND,
        failure_class: failure_class_name(failure_class),
        domain: failure_domain_name(domain),
        message: message.into(),
        diagnostics: Vec::new(),
    };

    match format {
        DiagnosticFormat::Human => {
            eprint!(
                "{}",
                render_human_failure(failure_class, None, &[], &report.message)
            )
        }
        DiagnosticFormat::JSON => report_json_failure(&report),
    }
}

fn report_human_failure(
    failure_class: CompileFailureClass,
    sources: &SourceManager,
    diagnostics: &[Diagnostic],
    report: &WireFailure<'_>,
) {
    eprint!(
        "{}",
        render_human_failure(failure_class, Some(sources), diagnostics, &report.message)
    );
}

fn render_human_failure(
    failure_class: CompileFailureClass,
    sources: Option<&SourceManager>,
    diagnostics: &[Diagnostic],
    message: &str,
) -> String {
    let mut output = String::new();

    if failure_class == CompileFailureClass::Internal {
        writeln!(&mut output, "lace: internal compiler error: {message}")
            .expect("writing to a string should not fail");
    } else if diagnostics.is_empty() {
        writeln!(&mut output, "lace: {message}").expect("writing to a string should not fail");
    }

    if let Some(sources) = sources {
        let renderer = HumanRenderer::new(sources);
        for diagnostic in diagnostics {
            output.push_str(&renderer.render(diagnostic));
        }
    }

    output
}

fn report_json_failure(report: &WireFailure<'_>) {
    let json = serde_json::to_string(report)
        .expect("the fixed compiler-diagnostic wire schema should serialize");
    eprintln!("{json}");
}

fn report_projection_failure(format: DiagnosticFormat, error: &DiagnosticProjectionError) {
    let message = format!("cannot resolve compiler diagnostic source evidence: {error}");
    let report = WireFailure {
        schema_version: JSON_SCHEMA_VERSION,
        kind: JSON_FAILURE_KIND,
        failure_class: "internal",
        domain: "diagnostic",
        message,
        diagnostics: Vec::new(),
    };

    match format {
        DiagnosticFormat::Human => {
            eprintln!("lace: internal compiler error: {}", report.message)
        }
        DiagnosticFormat::JSON => report_json_failure(&report),
    }
}

/// Version 1 of the machine-readable failure envelope.
///
/// These explicit presentation types deliberately borrow user-facing strings
/// but copy scalar positions. No compiler-local source identity or source text
/// can be serialized accidentally by adding fields to an internal type.
#[derive(Debug, Serialize)]
struct WireFailure<'source> {
    schema_version: u32,
    kind: &'static str,
    failure_class: &'static str,
    domain: &'static str,
    message: String,
    diagnostics: Vec<WireDiagnostic<'source>>,
}

impl<'source> WireFailure<'source> {
    fn from_compile_failure(
        failure: &'source CompileFailure,
        diagnostics: &'source [Diagnostic],
    ) -> Result<Self, DiagnosticProjectionError> {
        let diagnostics = diagnostics
            .iter()
            .map(|diagnostic| WireDiagnostic::new(failure.source_manager(), diagnostic))
            .collect::<Result<Vec<_>, _>>()?;

        Ok(Self {
            schema_version: JSON_SCHEMA_VERSION,
            kind: JSON_FAILURE_KIND,
            failure_class: failure_class_name(failure.class()),
            domain: failure_domain_name(failure.domain()),
            message: failure.to_string(),
            diagnostics,
        })
    }
}

#[derive(Debug, Serialize)]
struct WireDiagnostic<'source> {
    severity: &'static str,
    code: Option<&'source str>,
    message: &'source str,
    primary: WireLabel<'source>,
    secondary: Vec<WireLabel<'source>>,
    notes: Vec<WireNote<'source>>,
}

impl<'source> WireDiagnostic<'source> {
    fn new(
        sources: &'source SourceManager,
        diagnostic: &'source Diagnostic,
    ) -> Result<Self, DiagnosticProjectionError> {
        let primary = WireLabel::new(sources, diagnostic.primary())?;
        let secondary = diagnostic
            .secondary_labels()
            .iter()
            .map(|label| WireLabel::new(sources, label))
            .collect::<Result<Vec<_>, _>>()?;
        let notes = diagnostic
            .notes()
            .iter()
            .map(|note| WireNote {
                message: note.message(),
            })
            .collect();

        Ok(Self {
            severity: severity_name(diagnostic.severity()),
            code: diagnostic.code(),
            message: diagnostic.message(),
            primary,
            secondary,
            notes,
        })
    }
}

#[derive(Debug, Serialize)]
struct WireLabel<'source> {
    message: &'source str,
    source: WireSource<'source>,
    range: WireRange,
}

impl<'source> WireLabel<'source> {
    fn new(
        sources: &'source SourceManager,
        label: &'source Label,
    ) -> Result<Self, DiagnosticProjectionError> {
        let span = label.span();
        let source = sources
            .source(span.source_id())
            .ok_or(DiagnosticProjectionError::UnknownSource { span })?;
        let start = source.byte_line_column(span.start()).ok_or(
            DiagnosticProjectionError::InvalidPosition {
                source_name: source.name().to_owned(),
                span,
            },
        )?;
        let end = source.byte_line_column(span.end()).ok_or(
            DiagnosticProjectionError::InvalidPosition {
                source_name: source.name().to_owned(),
                span,
            },
        )?;

        Ok(Self {
            message: label.message(),
            source: WireSource {
                name: source.name(),
            },
            range: WireRange {
                start: WirePosition {
                    byte_offset: span.start().offset(),
                    line: start.line(),
                    byte_column: start.column(),
                },
                end: WirePosition {
                    byte_offset: span.end().offset(),
                    line: end.line(),
                    byte_column: end.column(),
                },
            },
        })
    }
}

#[derive(Debug, Serialize)]
struct WireSource<'source> {
    name: &'source str,
}

#[derive(Clone, Copy, Debug, Serialize)]
struct WireRange {
    start: WirePosition,
    end: WirePosition,
}

#[derive(Clone, Copy, Debug, Serialize)]
struct WirePosition {
    byte_offset: usize,
    line: usize,
    byte_column: usize,
}

#[derive(Debug, Serialize)]
struct WireNote<'source> {
    message: &'source str,
}

/// Failure to turn a compiler-owned span into a public source location.
///
/// Reaching this type means an internal producer emitted a span that its own
/// source manager cannot resolve. The renderer reports that as an internal
/// failure instead of inventing a source name or exposing a numeric source ID.
#[derive(Debug)]
enum DiagnosticProjectionError {
    UnknownSource { span: Span },
    InvalidPosition { source_name: String, span: Span },
}

impl fmt::Display for DiagnosticProjectionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DiagnosticProjectionError::UnknownSource { span } => write!(
                formatter,
                "unknown source for byte range {}..{}",
                span.start().offset(),
                span.end().offset()
            ),
            DiagnosticProjectionError::InvalidPosition { source_name, span } => write!(
                formatter,
                "invalid byte range {}..{} in {source_name}",
                span.start().offset(),
                span.end().offset()
            ),
        }
    }
}

fn failure_class_name(failure_class: CompileFailureClass) -> &'static str {
    match failure_class {
        CompileFailureClass::Invocation => "invocation",
        CompileFailureClass::Source => "source",
        CompileFailureClass::Unsupported => "unsupported",
        CompileFailureClass::Environment => "environment",
        CompileFailureClass::Internal => "internal",
    }
}

fn severity_name(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Note => "note",
        Severity::Help => "help",
    }
}

fn failure_domain_name(domain: CompileFailureDomain) -> &'static str {
    match domain {
        CompileFailureDomain::Invocation => "invocation",
        CompileFailureDomain::SourceLoading => "input",
        CompileFailureDomain::LiterateSource => "literate",
        CompileFailureDomain::Lexing => "lex",
        CompileFailureDomain::Parsing => "parse",
        CompileFailureDomain::SemanticAnalysis => "semantic",
        CompileFailureDomain::GenericLIRLowering => "lowering",
        CompileFailureDomain::Monomorphization => "monomorphization",
        CompileFailureDomain::LLVMCodeGeneration => "codegen",
        CompileFailureDomain::ArtifactIO => "artifact",
        CompileFailureDomain::Linking => "link",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_diagnostics::{Diagnostic, Label, Severity};
    use lace_source::BytePosition;

    #[test]
    fn human_internal_failures_are_explicit_with_or_without_source_diagnostics() {
        let unlocated = render_human_failure(
            CompileFailureClass::Internal,
            None,
            &[],
            "LLVM rejected compiler-generated IR",
        );
        assert_eq!(
            unlocated,
            "lace: internal compiler error: LLVM rejected compiler-generated IR\n"
        );

        let mut sources = SourceManager::new();
        let source_id = sources.add_source("<lace-prelude>", "broken");
        let span = sources
            .span(source_id, BytePosition::new(0), BytePosition::new(6))
            .unwrap();
        let diagnostic = Diagnostic::new(
            Severity::Error,
            "invalid compiler prelude",
            Label::new(span, "compiler-owned declaration is invalid"),
        );
        let located = render_human_failure(
            CompileFailureClass::Internal,
            Some(&sources),
            std::slice::from_ref(&diagnostic),
            "failed to parse <lace-prelude>",
        );

        assert!(
            located.starts_with("lace: internal compiler error: failed to parse <lace-prelude>\n")
        );
        assert!(located.contains("error: invalid compiler prelude\n"));
        assert!(located.contains("<lace-prelude>:1:1: compiler-owned declaration is invalid"));
    }
}
