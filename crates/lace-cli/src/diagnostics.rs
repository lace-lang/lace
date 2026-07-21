//! Command-line presentation for structured compiler failures.
//!
//! Compiler stages own diagnostic meaning, and the driver owns the source
//! context that makes their spans useful. This module is the presentation
//! boundary: it turns those internal facts into either human-readable text or
//! the versioned JSON contract consumed by tools. Keeping the wire types here
//! prevents serialization concerns from leaking into source, syntax, semantic,
//! or IR representations.
//!
//! Link failures add two representation challenges that source diagnostics do
//! not have. Native paths are operating-system strings rather than necessarily
//! Unicode text, and compiler-driver streams are arbitrary bytes. Both human
//! and JSON output therefore project the same typed driver evidence without
//! lossy decoding or inference from toolchain prose. Human output escapes the
//! original units, while JSON uses explicitly tagged lossless values.
//!
//! A failed invocation produces exactly one JSON object followed by a newline.
//! The object contains an ordered diagnostic array because one compiler stage
//! may report several related source problems atomically. Successful artifacts
//! remain on standard output; every function in this module writes only to
//! standard error.

use std::ffi::OsStr;
use std::fmt::{self, Write};
use std::io;
use std::process::ExitStatus;

use clap::ValueEnum;
use lace_diagnostics::{Diagnostic, HumanRenderer, Label, Severity};
use lace_driver::{
    CompileFailure, CompileFailureClass, CompileFailureDomain, ExecutableLinkFailure,
    LinkErrorKind, NativeInputPreflightFailureReason, NativeLinkInput,
};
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
            failure.executable_link_failure(),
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
        link: None,
    };

    match format {
        DiagnosticFormat::Human => {
            eprint!(
                "{}",
                render_human_failure(failure_class, None, &[], None, &report.message)
            )
        }
        DiagnosticFormat::JSON => report_json_failure(&report),
    }
}

fn report_human_failure(
    failure_class: CompileFailureClass,
    sources: &SourceManager,
    diagnostics: &[Diagnostic],
    link: Option<&ExecutableLinkFailure>,
    report: &WireFailure<'_>,
) {
    eprint!(
        "{}",
        render_human_failure(
            failure_class,
            Some(sources),
            diagnostics,
            link,
            &report.message,
        )
    );
}

fn render_human_failure(
    failure_class: CompileFailureClass,
    sources: Option<&SourceManager>,
    diagnostics: &[Diagnostic],
    link: Option<&ExecutableLinkFailure>,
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

    if let Some(link) = link {
        render_human_link_evidence(&mut output, link);
    }

    output
}

// ## Human Link Evidence
//
// A link failure has no Lace source location, but it does have enough structured
// evidence to explain the failed request without interpreting GNU, lld, or
// platform-specific prose. The presentation follows resolution from the
// environment profile and provider to its target and concrete driver, then
// walks the ordered input sequence and reports whichever typed stopping point
// was reached. Exact process streams come last so even control and non-Unicode
// bytes remain visible without taking over the summary.

/// Appends the complete structured link evidence retained by the driver.
fn render_human_link_evidence(output: &mut String, failure: &ExecutableLinkFailure) {
    let error = failure.link_error();
    let request = error.request();

    // Establish the link attempt before elaborating its individual inputs.
    writeln!(output, "  link evidence:").expect("writing to a string should not fail");
    writeln!(output, "    reason: {}", link_failure_reason(error.kind()))
        .expect("writing to a string should not fail");
    writeln!(
        output,
        "    environment profile: {}",
        failure.environment_profile().name()
    )
    .expect("writing to a string should not fail");
    writeln!(
        output,
        "    executable link provider: {}",
        failure.executable_link_provider().name()
    )
    .expect("writing to a string should not fail");
    writeln!(output, "    target: {}", failure.target_name())
        .expect("writing to a string should not fail");
    let compiler_driver = request.compiler_driver_selection();
    writeln!(
        output,
        "    linker: {}",
        render_os_value(compiler_driver.executable_path().as_os_str())
    )
    .expect("writing to a string should not fail");
    writeln!(
        output,
        "    driver flavor: {}",
        compiler_driver.flavor().name()
    )
    .expect("writing to a string should not fail");
    writeln!(
        output,
        "    output: {}",
        render_os_value(request.output_path().as_os_str())
    )
    .expect("writing to a string should not fail");
    writeln!(output, "    native inputs:").expect("writing to a string should not fail");

    // The request is the ordering authority; the driver supplies one matching
    // provenance layer and, at most, one preflight failure at its exact index.
    for (index, input) in request.native_inputs().iter().enumerate() {
        let layer = failure
            .native_input_layer(index)
            .expect("driver evidence covers every retained link input");
        writeln!(
            output,
            "      [{index}] {} {}",
            layer.name(),
            input.kind().name()
        )
        .expect("writing to a string should not fail");
        if let Some(path) = input.path() {
            writeln!(
                output,
                "        spelling: {}",
                render_os_value(path.spelling().as_os_str())
            )
            .expect("writing to a string should not fail");
            writeln!(
                output,
                "        resolution base: {}",
                render_os_value(path.resolution_base().as_os_str())
            )
            .expect("writing to a string should not fail");
            writeln!(
                output,
                "        resolved: {}",
                render_os_value(path.resolved_path().as_os_str())
            )
            .expect("writing to a string should not fail");
        } else if let NativeLinkInput::DynamicLibraryName(name) = input {
            writeln!(output, "        name: {}", render_os_value(name))
                .expect("writing to a string should not fail");
        }
        if let Some(unavailable) = error
            .native_input_preflight_failure()
            .filter(|evidence| evidence.input_index() == index)
        {
            match unavailable.reason() {
                NativeInputPreflightFailureReason::InspectFailed { source } => {
                    writeln!(
                        output,
                        "        availability: inspect-failed ({:?}: {source})",
                        source.kind()
                    )
                    .expect("writing to a string should not fail");
                }
                NativeInputPreflightFailureReason::UnexpectedPathKind { expected, actual } => {
                    writeln!(
                        output,
                        "        availability: expected {}, found {}",
                        expected.name(),
                        actual.name()
                    )
                    .expect("writing to a string should not fail");
                }
            }
        }
    }

    // Spawn and process failures are mutually exclusive. Absent streams mean
    // no process ran; captured empty streams render as explicit empty values.
    if let Some(spawn_error) = error.invocation_error() {
        writeln!(
            output,
            "    spawn error: {:?}: {spawn_error}",
            spawn_error.kind()
        )
        .expect("writing to a string should not fail");
    }
    if let Some(process) = error.linker_process_failure() {
        writeln!(output, "    status: {}", process.status())
            .expect("writing to a string should not fail");
        writeln!(output, "    stderr: {}", render_bytes(process.stderr()))
            .expect("writing to a string should not fail");
        writeln!(output, "    stdout: {}", render_bytes(process.stdout()))
            .expect("writing to a string should not fail");
    }

    // Symbol evidence is compiler-authored. An unresolved name is deliberately
    // absent until a portable inspection identifies it; linker prose is not a
    // trustworthy substitute.
    if failure.reachable_foreign_symbols().is_empty() {
        writeln!(output, "    reachable foreign symbols: []")
            .expect("writing to a string should not fail");
    } else {
        writeln!(output, "    reachable foreign symbols:")
            .expect("writing to a string should not fail");
        for symbol in failure.reachable_foreign_symbols() {
            writeln!(output, "      - {}", render_bytes(symbol.bytes()))
                .expect("writing to a string should not fail");
        }
    }
    if let Some(symbol) = failure.identified_unresolved_symbol() {
        writeln!(
            output,
            "    identified unresolved symbol: {}",
            render_bytes(symbol.bytes())
        )
        .expect("writing to a string should not fail");
    }
}

/// Renders one operating-system string without replacing invalid code units.
fn render_os_value(value: &OsStr) -> String {
    if let Some(utf8) = value.to_str() {
        return format!("{utf8:?}");
    }

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        render_bytes(value.as_bytes())
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        let units = value
            .encode_wide()
            .map(|unit| format!("0x{unit:04x}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("wide[{units}]")
    }
    #[cfg(not(any(unix, windows)))]
    {
        render_bytes(value.as_encoded_bytes())
    }
}

/// Renders arbitrary bytes as a reversible ASCII byte-string literal.
fn render_bytes(bytes: &[u8]) -> String {
    let mut rendered = String::from("b\"");
    for byte in bytes {
        match *byte {
            b'\\' => rendered.push_str("\\\\"),
            b'"' => rendered.push_str("\\\""),
            b'\n' => rendered.push_str("\\n"),
            b'\r' => rendered.push_str("\\r"),
            b'\t' => rendered.push_str("\\t"),
            0x20..=0x7e => rendered.push(char::from(*byte)),
            _ => {
                write!(&mut rendered, "\\x{byte:02x}").expect("writing to a string should not fail")
            }
        }
    }
    rendered.push('"');
    rendered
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
        link: None,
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
    #[serde(skip_serializing_if = "Option::is_none")]
    link: Option<WireLinkFailure>,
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
            link: failure.executable_link_failure().map(WireLinkFailure::new),
        })
    }
}

// ## Machine-Readable Link Evidence
//
// The optional `link` member is an additive schema-version-1 extension. Its
// nested types expose only stable Lace vocabulary and lossless scalar values;
// no compiler implementation enum is serialized directly. Optional process
// fields distinguish a process that never ran from a process that captured an
// empty stream.

/// Additive version-1 evidence for one failed executable link attempt.
#[derive(Debug, Serialize)]
struct WireLinkFailure {
    reason: &'static str,
    environment_profile: &'static str,
    executable_link_provider: &'static str,
    target: &'static str,
    linker: WireOsValue,
    driver_flavor: &'static str,
    output: WireOsValue,
    native_inputs: Vec<WireNativeInput>,
    #[serde(skip_serializing_if = "Option::is_none")]
    spawn_error: Option<WireIoError>,
    #[serde(skip_serializing_if = "Option::is_none")]
    status: Option<WireExitStatus>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stdout: Option<WireByteString>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stderr: Option<WireByteString>,
    reachable_foreign_symbols: Vec<WireByteString>,
    #[serde(skip_serializing_if = "Option::is_none")]
    identified_unresolved_symbol: Option<WireByteString>,
}

impl WireLinkFailure {
    /// Projects driver evidence without decoding paths, symbols, or streams.
    fn new(failure: &ExecutableLinkFailure) -> Self {
        let link_error = failure.link_error();
        let request = link_error.request();
        let compiler_driver = request.compiler_driver_selection();
        let unavailable = link_error.native_input_preflight_failure();
        let process = link_error.linker_process_failure();
        let native_inputs = request
            .native_inputs()
            .iter()
            .enumerate()
            .map(|(index, input)| {
                WireNativeInput::new(
                    index,
                    failure
                        .native_input_layer(index)
                        .expect("driver evidence covers every retained link input")
                        .name(),
                    input,
                    unavailable.filter(|evidence| evidence.input_index() == index),
                )
            })
            .collect();

        Self {
            reason: link_failure_reason(link_error.kind()),
            environment_profile: failure.environment_profile().name(),
            executable_link_provider: failure.executable_link_provider().name(),
            target: failure.target_name(),
            linker: WireOsValue::new(compiler_driver.executable_path().as_os_str()),
            driver_flavor: compiler_driver.flavor().name(),
            output: WireOsValue::new(request.output_path().as_os_str()),
            native_inputs,
            spawn_error: link_error.invocation_error().map(WireIoError::new),
            status: process.map(|failure| WireExitStatus::new(failure.status())),
            stdout: process.map(|failure| WireByteString::new(failure.stdout())),
            stderr: process.map(|failure| WireByteString::new(failure.stderr())),
            reachable_foreign_symbols: failure
                .reachable_foreign_symbols()
                .iter()
                .map(|symbol| WireByteString::new(symbol.bytes()))
                .collect(),
            identified_unresolved_symbol: failure
                .identified_unresolved_symbol()
                .map(|symbol| WireByteString::new(symbol.bytes())),
        }
    }
}

/// Returns the stable wire reason corresponding to one typed stopping point.
fn link_failure_reason(kind: &LinkErrorKind) -> &'static str {
    match kind {
        LinkErrorKind::NoObjectFiles => "invalid-request",
        LinkErrorKind::NativeInputUnavailable { .. } => "native-input-unavailable",
        LinkErrorKind::InvokeFailed { .. } => "spawn-failed",
        LinkErrorKind::LinkerFailed { .. } => "linker-exit",
    }
}

/// One typed native input at its exact request position and provenance layer.
#[derive(Debug, Serialize)]
struct WireNativeInput {
    index: usize,
    layer: &'static str,
    kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    path: Option<WireNativePath>,
    #[serde(skip_serializing_if = "Option::is_none")]
    name: Option<WireOsValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    availability_error: Option<WireNativeInputAvailability>,
}

impl WireNativeInput {
    /// Projects one request input and its matching preflight failure, if any.
    fn new(
        index: usize,
        layer: &'static str,
        input: &NativeLinkInput,
        unavailable: Option<&lace_driver::NativeInputPreflightFailure>,
    ) -> Self {
        let path = input.path().map(|path| WireNativePath {
            spelling: WireOsValue::new(path.spelling().as_os_str()),
            resolution_base: WireOsValue::new(path.resolution_base().as_os_str()),
            resolved: WireOsValue::new(path.resolved_path().as_os_str()),
        });
        let name = match input {
            NativeLinkInput::DynamicLibraryName(name) => Some(WireOsValue::new(name)),
            NativeLinkInput::ObjectFile(_)
            | NativeLinkInput::StaticLibraryFile(_)
            | NativeLinkInput::LibrarySearchPath(_) => None,
        };

        Self {
            index,
            layer,
            kind: input.kind().name(),
            path,
            name,
            availability_error: unavailable.map(WireNativeInputAvailability::new),
        }
    }
}

/// Lossless original, resolution-base, and lexically resolved path spellings.
#[derive(Debug, Serialize)]
struct WireNativePath {
    spelling: WireOsValue,
    resolution_base: WireOsValue,
    resolved: WireOsValue,
}

/// Portable reason a path-bearing input did not pass preflight.
#[derive(Debug, Serialize)]
struct WireNativeInputAvailability {
    reason: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    io_error: Option<WireIoError>,
    #[serde(skip_serializing_if = "Option::is_none")]
    expected_path_kind: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    actual_path_kind: Option<&'static str>,
}

impl WireNativeInputAvailability {
    /// Separates metadata failures from paths with an unexpected shape.
    fn new(failure: &lace_driver::NativeInputPreflightFailure) -> Self {
        match failure.reason() {
            NativeInputPreflightFailureReason::InspectFailed { source } => Self {
                reason: "inspect-failed",
                io_error: Some(WireIoError::new(source)),
                expected_path_kind: None,
                actual_path_kind: None,
            },
            NativeInputPreflightFailureReason::UnexpectedPathKind { expected, actual } => Self {
                reason: "unexpected-path-kind",
                io_error: None,
                expected_path_kind: Some(expected.name()),
                actual_path_kind: Some(actual.name()),
            },
        }
    }
}

/// Portable operating-system error details for inspection or process spawn.
#[derive(Debug, Serialize)]
struct WireIoError {
    kind: &'static str,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    raw_os_error: Option<i32>,
}

impl WireIoError {
    /// Projects an OS error through stable Lace names while retaining details.
    fn new(error: &io::Error) -> Self {
        Self {
            kind: wire_io_error_kind_name(error.kind()),
            message: error.to_string(),
            raw_os_error: error.raw_os_error(),
        }
    }
}

/// Returns a stable wire name for the portable `io::ErrorKind` vocabulary.
///
/// Rust's enum is non-exhaustive, so later or platform-specific categories
/// deliberately collapse to `other` while the message and raw OS code retain
/// the available detail.
fn wire_io_error_kind_name(kind: io::ErrorKind) -> &'static str {
    match kind {
        io::ErrorKind::NotFound => "not-found",
        io::ErrorKind::PermissionDenied => "permission-denied",
        io::ErrorKind::ConnectionRefused => "connection-refused",
        io::ErrorKind::ConnectionReset => "connection-reset",
        io::ErrorKind::ConnectionAborted => "connection-aborted",
        io::ErrorKind::NotConnected => "not-connected",
        io::ErrorKind::AddrInUse => "address-in-use",
        io::ErrorKind::AddrNotAvailable => "address-not-available",
        io::ErrorKind::BrokenPipe => "broken-pipe",
        io::ErrorKind::AlreadyExists => "already-exists",
        io::ErrorKind::WouldBlock => "would-block",
        io::ErrorKind::InvalidInput => "invalid-input",
        io::ErrorKind::InvalidData => "invalid-data",
        io::ErrorKind::TimedOut => "timed-out",
        io::ErrorKind::WriteZero => "write-zero",
        io::ErrorKind::Interrupted => "interrupted",
        io::ErrorKind::Unsupported => "unsupported",
        io::ErrorKind::UnexpectedEof => "unexpected-eof",
        io::ErrorKind::OutOfMemory => "out-of-memory",
        io::ErrorKind::Other => "other",
        _ => "other",
    }
}

/// Portable process termination details for a compiler driver that ran.
#[derive(Debug, Serialize)]
struct WireExitStatus {
    kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    exit_code: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    signal: Option<i32>,
    description: String,
}

impl WireExitStatus {
    /// Preserves an exit code or Unix signal without parsing display prose.
    fn new(status: ExitStatus) -> Self {
        if let Some(exit_code) = status.code() {
            return Self {
                kind: "exit-code",
                exit_code: Some(exit_code),
                signal: None,
                description: status.to_string(),
            };
        }

        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            if let Some(signal) = status.signal() {
                return Self {
                    kind: "signal",
                    exit_code: None,
                    signal: Some(signal),
                    description: status.to_string(),
                };
            }
        }

        Self {
            kind: "other",
            exit_code: None,
            signal: None,
            description: status.to_string(),
        }
    }
}

/// Lossless JSON representation of one operating-system string.
#[derive(Debug, Serialize)]
#[serde(untagged)]
enum WireOsValue {
    Unicode {
        utf8: String,
    },
    #[cfg(unix)]
    Unix {
        unix_bytes: Vec<u8>,
    },
    #[cfg(windows)]
    Windows {
        windows_wide: Vec<u16>,
    },
    #[cfg(not(any(unix, windows)))]
    Platform {
        platform_bytes: Vec<u8>,
    },
}

impl WireOsValue {
    /// Uses Unicode when possible and otherwise retains native code units.
    fn new(value: &OsStr) -> Self {
        if let Some(utf8) = value.to_str() {
            return Self::Unicode {
                utf8: utf8.to_owned(),
            };
        }

        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            Self::Unix {
                unix_bytes: value.as_bytes().to_vec(),
            }
        }
        #[cfg(windows)]
        {
            use std::os::windows::ffi::OsStrExt;
            Self::Windows {
                windows_wide: value.encode_wide().collect(),
            }
        }
        #[cfg(not(any(unix, windows)))]
        {
            Self::Platform {
                platform_bytes: value.as_encoded_bytes().to_vec(),
            }
        }
    }
}

/// Lossless JSON representation of an arbitrary byte sequence.
#[derive(Debug, Serialize)]
#[serde(untagged)]
enum WireByteString {
    Unicode { utf8: String },
    Raw { bytes: Vec<u8> },
}

impl WireByteString {
    /// Uses Unicode when valid and otherwise retains every original byte.
    fn new(bytes: &[u8]) -> Self {
        match std::str::from_utf8(bytes) {
            Ok(utf8) => Self::Unicode {
                utf8: utf8.to_owned(),
            },
            Err(_) => Self::Raw {
                bytes: bytes.to_vec(),
            },
        }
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
        CompileFailureDomain::EnvironmentResolution => "environment",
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
    #[cfg(unix)]
    use std::ffi::OsString;
    #[cfg(unix)]
    use std::os::unix::ffi::OsStringExt;

    use lace_diagnostics::{Diagnostic, Label, Severity};
    use lace_source::BytePosition;
    use serde_json::json;

    #[test]
    fn environment_resolution_has_a_stable_wire_domain_name() {
        assert_eq!(
            failure_domain_name(CompileFailureDomain::EnvironmentResolution),
            "environment"
        );
    }

    #[test]
    fn human_internal_failures_are_explicit_with_or_without_source_diagnostics() {
        let unlocated = render_human_failure(
            CompileFailureClass::Internal,
            None,
            &[],
            None,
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
            None,
            "failed to parse <lace-prelude>",
        );

        assert!(
            located.starts_with("lace: internal compiler error: failed to parse <lace-prelude>\n")
        );
        assert!(located.contains("error: invalid compiler prelude\n"));
        assert!(located.contains("<lace-prelude>:1:1: compiler-owned declaration is invalid"));
    }

    #[test]
    fn io_error_kinds_use_stable_wire_names() {
        assert_eq!(
            wire_io_error_kind_name(io::ErrorKind::NotFound),
            "not-found"
        );
        assert_eq!(
            wire_io_error_kind_name(io::ErrorKind::PermissionDenied),
            "permission-denied"
        );
    }

    #[cfg(unix)]
    #[test]
    fn non_unicode_os_strings_retain_every_unix_byte() {
        let value = OsString::from_vec(vec![b'l', b'd', 0xff]);

        let projected = serde_json::to_value(WireOsValue::new(value.as_os_str()))
            .expect("the lossless OS value should serialize");

        assert_eq!(projected, json!({ "unix_bytes": [108, 100, 255] }));
    }
}
