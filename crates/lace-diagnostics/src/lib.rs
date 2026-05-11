use std::fmt::{self, Write};

use lace_source::{SourceManager, Span};

/// Severity assigned to a compiler diagnostic.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Severity {
    /// Compilation cannot continue successfully without a fix.
    Error,
    /// Compilation can continue, but the source likely needs attention.
    Warning,
    /// Informational context attached to source code.
    Note,
    /// Suggested source change or next action.
    Help,
}

impl fmt::Display for Severity {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Severity::Error => formatter.write_str("error"),
            Severity::Warning => formatter.write_str("warning"),
            Severity::Note => formatter.write_str("note"),
            Severity::Help => formatter.write_str("help"),
        }
    }
}

/// A diagnostic label attached to a source span.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Label {
    span: Span,
    message: String,
}

impl Label {
    /// Creates a label that explains a source span.
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
        }
    }

    /// Returns the source span for this label.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the user-facing label message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Additional prose attached to a diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiagnosticNote {
    message: String,
}

impl DiagnosticNote {
    /// Creates a diagnostic note.
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }

    /// Returns the note message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Structured compiler diagnostic with primary and secondary source labels.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    severity: Severity,
    code: Option<String>,
    message: String,
    primary: Label,
    secondary: Vec<Label>,
    notes: Vec<DiagnosticNote>,
}

impl Diagnostic {
    /// Creates a diagnostic with a primary source label.
    pub fn new(severity: Severity, message: impl Into<String>, primary: Label) -> Self {
        Self {
            severity,
            code: None,
            message: message.into(),
            primary,
            secondary: Vec::new(),
            notes: Vec::new(),
        }
    }

    /// Attaches a stable diagnostic code.
    pub fn with_code(mut self, code: impl Into<String>) -> Self {
        self.code = Some(code.into());
        self
    }

    /// Attaches a secondary source label.
    pub fn with_secondary_label(mut self, label: Label) -> Self {
        self.secondary.push(label);
        self
    }

    /// Attaches a prose note.
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(DiagnosticNote::new(note));
        self
    }

    /// Returns the diagnostic severity.
    pub fn severity(&self) -> Severity {
        self.severity
    }

    /// Returns the optional stable diagnostic code.
    pub fn code(&self) -> Option<&str> {
        self.code.as_deref()
    }

    /// Returns the main diagnostic message.
    pub fn message(&self) -> &str {
        &self.message
    }

    /// Returns the primary source label.
    pub fn primary(&self) -> &Label {
        &self.primary
    }

    /// Returns the secondary source labels.
    pub fn secondary_labels(&self) -> &[Label] {
        &self.secondary
    }

    /// Returns the prose notes.
    pub fn notes(&self) -> &[DiagnosticNote] {
        &self.notes
    }
}

/// Formats domain values for use inside diagnostics.
pub trait DiagnosticDisplay {
    /// Writes this value to a diagnostic formatter.
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result;
}

impl DiagnosticDisplay for str {
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        formatter.write_str(self)
    }
}

impl DiagnosticDisplay for String {
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        formatter.write_str(self)
    }
}

/// Formatter passed to `DiagnosticDisplay` implementations.
pub struct DiagnosticFormatter<'output> {
    output: &'output mut String,
}

impl<'output> DiagnosticFormatter<'output> {
    /// Creates a formatter that appends to `output`.
    pub fn new(output: &'output mut String) -> Self {
        Self { output }
    }

    /// Writes literal text to the diagnostic output.
    pub fn write_str(&mut self, text: &str) -> fmt::Result {
        self.output.write_str(text)
    }

    /// Writes formatted arguments to the diagnostic output.
    pub fn write_fmt(&mut self, arguments: fmt::Arguments<'_>) -> fmt::Result {
        self.output.write_fmt(arguments)
    }
}

/// Formats a diagnostic display value into a string.
pub fn format_diagnostic_display<T>(value: &T) -> String
where
    T: DiagnosticDisplay + ?Sized,
{
    let mut output = String::new();
    let mut formatter = DiagnosticFormatter::new(&mut output);

    value
        .fmt_diagnostic(&mut formatter)
        .expect("writing to a string should not fail");

    output
}

/// Renders diagnostics as simple human-readable text.
pub struct HumanRenderer<'source> {
    sources: &'source SourceManager,
}

impl<'source> HumanRenderer<'source> {
    /// Creates a renderer backed by a source manager.
    pub fn new(sources: &'source SourceManager) -> Self {
        Self { sources }
    }

    /// Renders one diagnostic.
    pub fn render(&self, diagnostic: &Diagnostic) -> String {
        let mut output = String::new();

        write!(&mut output, "{}", diagnostic.severity())
            .expect("writing to a string should not fail");

        if let Some(code) = diagnostic.code() {
            write!(&mut output, "[{code}]").expect("writing to a string should not fail");
        }

        writeln!(&mut output, ": {}", diagnostic.message())
            .expect("writing to a string should not fail");

        self.render_label(&mut output, "-->", diagnostic.primary());

        for label in diagnostic.secondary_labels() {
            self.render_label(&mut output, ":::", label);
        }

        for note in diagnostic.notes() {
            writeln!(&mut output, "  = note: {}", note.message())
                .expect("writing to a string should not fail");
        }

        output
    }

    fn render_label(&self, output: &mut String, marker: &str, label: &Label) {
        let location = self.location_for(label.span());

        if label.message().is_empty() {
            writeln!(output, "  {marker} {location}").expect("writing to a string should not fail");
            return;
        }

        writeln!(output, "  {marker} {location}: {}", label.message())
            .expect("writing to a string should not fail");
    }

    fn location_for(&self, span: Span) -> String {
        self.sources.format_span_start(span).unwrap_or_else(|| {
            format!(
                "source#{}:{}..{}",
                span.source_id().index(),
                span.start().offset(),
                span.end().offset()
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::{BytePosition, SourceManager};

    #[test]
    fn diagnostic_keeps_structured_fields() {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("main.lace", "return 0");
        let primary = Label::new(
            sources
                .span(source_id, BytePosition::new(0), BytePosition::new(6))
                .unwrap(),
            "return statement",
        );
        let secondary = Label::new(
            sources
                .span(source_id, BytePosition::new(7), BytePosition::new(8))
                .unwrap(),
            "returned value",
        );

        let diagnostic = Diagnostic::new(Severity::Warning, "suspicious return", primary.clone())
            .with_code("W0001")
            .with_secondary_label(secondary.clone())
            .with_note("this is only a test diagnostic");

        assert_eq!(diagnostic.severity(), Severity::Warning);
        assert_eq!(diagnostic.code(), Some("W0001"));
        assert_eq!(diagnostic.message(), "suspicious return");
        assert_eq!(diagnostic.primary(), &primary);
        assert_eq!(diagnostic.secondary_labels(), &[secondary]);
        assert_eq!(
            diagnostic.notes()[0].message(),
            "this is only a test diagnostic"
        );
    }

    #[test]
    fn human_renderer_prints_primary_secondary_and_notes() {
        let mut sources = SourceManager::new();
        let source_id =
            sources.add_source("main.lace", "func main() -> Int32\n{\n    return 0\n}\n");
        let primary = Label::new(
            sources
                .span(source_id, BytePosition::new(27), BytePosition::new(35))
                .unwrap(),
            "expected Int32",
        );
        let secondary = Label::new(
            sources
                .span(source_id, BytePosition::new(15), BytePosition::new(20))
                .unwrap(),
            "function result type",
        );
        let diagnostic = Diagnostic::new(Severity::Error, "return type mismatch", primary)
            .with_code("E0001")
            .with_secondary_label(secondary)
            .with_note("return expressions must match the declared result type");

        let rendered = HumanRenderer::new(&sources).render(&diagnostic);

        assert_eq!(
            rendered,
            "error[E0001]: return type mismatch\n  --> main.lace:3:5: expected Int32\n  ::: main.lace:1:16: function result type\n  = note: return expressions must match the declared result type\n"
        );
    }

    #[test]
    fn diagnostic_display_formats_future_domain_values() {
        struct TypeName(&'static str);

        impl DiagnosticDisplay for TypeName {
            fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
                formatter.write_fmt(format_args!("type `{}`", self.0))
            }
        }

        assert_eq!(
            format_diagnostic_display(&TypeName("Int32")),
            "type `Int32`"
        );
        assert_eq!(format_diagnostic_display("plain text"), "plain text");
    }
}
