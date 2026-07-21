//! Failure-aware execution of compiler fixture directives.
//!
//! A fixture is an ordered miniature scenario rather than an arbitrary shell
//! script. Its directives describe exact process outcomes, and all generated
//! files belong to one temporary sandbox. Keeping the language deliberately
//! small lets this harness tell a source rejection apart from a compiler crash
//! and guarantees that a timed-out command cannot leave descendants behind.

#[path = "harness/process.rs"]
mod process;

use litcheck_filecheck::{
    litcheck::diagnostics::{FileName, SourceLanguage},
    Config, Test,
};
use process::{CapturedProcess, ObservedTermination, OutputRouting, ProcessRequest};
use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};
use tempfile::TempDir;

const COMMAND_TIMEOUT: Duration = Duration::from_secs(10);
const HOSTED_NATIVE_PROFILE: &str = "hosted-native-test";

/// Executes every directive in one fixture and reports cleanup failures too.
///
/// Directives share a sandbox so that one command can produce `%{artifact}` and
/// a later command can execute it. The sandbox is explicitly closed on every
/// ordinary return; `TempDir` remains the unwinding fallback if the test panics.
pub(super) fn run_fixture(workspace_root: &Path, fixture_path: &Path) -> Result<(), String> {
    let fixture_source = fs::read_to_string(fixture_path)
        .map_err(|error| format!("failed to read fixture: {error}"))?;
    let fixture = Fixture::parse(&fixture_source)?;
    let sandbox = FixtureSandbox::create(fixture_path)?;
    let result = fixture.execute(
        workspace_root,
        fixture_path,
        &fixture_source,
        &sandbox,
        COMMAND_TIMEOUT,
    );

    sandbox.finish(result)
}

/// The validated, ordered contract declared by a fixture source file.
#[derive(Debug)]
struct Fixture {
    profile: Option<FixtureProfile>,
    directives: Vec<RunDirective>,
}

impl Fixture {
    fn parse(source: &str) -> Result<Self, String> {
        let mut profile = None;
        let mut directives = Vec::new();

        for (line_index, line) in source.lines().enumerate() {
            let line_number = line_index + 1;
            let comment = line.trim_start();

            if let Some(value) = comment.strip_prefix("// PROFILE:") {
                if profile.is_some() {
                    return Err(format!(
                        "line {line_number}: fixture declares more than one PROFILE"
                    ));
                }
                profile = Some(FixtureProfile::parse(line_number, value.trim())?);
            } else if let Some(value) = comment.strip_prefix("// RUN:") {
                directives.push(RunDirective::parse(line_number, value.trim())?);
            } else if let Some(value) = comment.strip_prefix("// STDIN:") {
                let directive = directives.last_mut().ok_or_else(|| {
                    format!("line {line_number}: STDIN must follow a RUN directive")
                })?;
                directive.set_stream_contract(line_number, StreamKind::Input, value.trim())?;
            } else if let Some(value) = comment.strip_prefix("// STDOUT:") {
                let directive = directives.last_mut().ok_or_else(|| {
                    format!("line {line_number}: STDOUT must follow a RUN directive")
                })?;
                directive.set_stream_contract(line_number, StreamKind::Output, value.trim())?;
            } else if let Some(value) = comment.strip_prefix("// STDERR:") {
                let directive = directives.last_mut().ok_or_else(|| {
                    format!("line {line_number}: STDERR must follow a RUN directive")
                })?;
                directive.set_stream_contract(line_number, StreamKind::Error, value.trim())?;
            }
        }

        if directives.is_empty() {
            return Err("fixture has no RUN directives".to_string());
        }
        for directive in &directives {
            directive.validate_stream_contracts()?;
        }

        let fixture = Self {
            profile,
            directives,
        };
        fixture.validate_profile()?;
        Ok(fixture)
    }

    fn validate_profile(&self) -> Result<(), String> {
        let needs_hosted_native = self
            .directives
            .iter()
            .any(RunDirective::requires_hosted_native_profile);

        if needs_hosted_native && self.profile != Some(FixtureProfile::HostedNativeTest) {
            return Err(format!(
                "fixture emits or invokes a native artifact but does not declare \
                 `// PROFILE: {HOSTED_NATIVE_PROFILE}`"
            ));
        }

        Ok(())
    }

    fn execute(
        &self,
        workspace_root: &Path,
        fixture_path: &Path,
        fixture_source: &str,
        sandbox: &FixtureSandbox,
        timeout: Duration,
    ) -> Result<(), String> {
        for (command_index, directive) in self.directives.iter().enumerate() {
            let command = directive.materialize(fixture_path, sandbox);
            let standard_input = directive
                .streams
                .standard_input
                .as_deref()
                .map(|bytes| sandbox.write_standard_input(command_index, bytes))
                .transpose()?;
            let capture_stem = sandbox.capture_stem(command_index);
            let request = ProcessRequest {
                program: command.program,
                arguments: command.arguments,
                working_directory: workspace_root.to_path_buf(),
                standard_input,
                output_routing: directive.output_routing,
                capture_stem,
                timeout,
            };
            let output = process::run(request).map_err(|error| {
                directive
                    .failure_heading(&command.display, &format!("could not run command: {error}"))
            })?;

            directive.verify_termination(&command.display, &output)?;
            directive.verify_exact_streams(&command.display, &output)?;
            if directive.check_output {
                verify_filecheck_output(fixture_path, fixture_source, &output.stdout).map_err(
                    |error| {
                        directive.failure_heading(
                            &command.display,
                            &format!(
                                "{error}\nstderr:\n{}",
                                String::from_utf8_lossy(&output.stderr)
                            ),
                        )
                    },
                )?;
            }
        }

        Ok(())
    }
}

/// Profiles make host dependencies explicit without silently skipping tests.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FixtureProfile {
    HostedNativeTest,
}

impl FixtureProfile {
    fn parse(line_number: usize, value: &str) -> Result<Self, String> {
        match value {
            HOSTED_NATIVE_PROFILE => Ok(Self::HostedNativeTest),
            "" => Err(format!("line {line_number}: PROFILE has no value")),
            _ => Err(format!(
                "line {line_number}: unsupported fixture profile `{value}`"
            )),
        }
    }
}

/// One source-level process assertion, before path substitutions are applied.
#[derive(Debug)]
struct RunDirective {
    source_line: usize,
    original: String,
    words: Vec<String>,
    expected: ExpectedTermination,
    output_routing: OutputRouting,
    check_output: bool,
    streams: StreamContracts,
}

impl RunDirective {
    fn parse(source_line: usize, text: &str) -> Result<Self, String> {
        if text.is_empty() {
            return Err(format!("line {source_line}: RUN has no command"));
        }

        let (producer, check_output) = split_filecheck_suffix(source_line, text)?;
        let (producer, expected) = parse_expectation(source_line, producer)?;
        let (producer, output_routing) = parse_output_routing(producer);
        let words = shell_words::split(producer)
            .map_err(|error| format!("line {source_line}: RUN arguments are malformed: {error}"))?;

        if words.is_empty() {
            return Err(format!("line {source_line}: RUN has no command"));
        }
        validate_words(source_line, &words)?;

        if expected == ExpectedTermination::SourceRejection && words[0] != "%{lace}" {
            return Err(format!(
                "line {source_line}: `not` is reserved for expected Lace source rejection"
            ));
        }
        if expected == ExpectedTermination::SourceRejection && !check_output {
            return Err(format!(
                "line {source_line}: expected source rejection must check its diagnostic"
            ));
        }
        if expected == ExpectedTermination::RuntimeTrap && words[0] != "%{artifact}" {
            return Err(format!(
                "line {source_line}: `trap` is reserved for a generated `%{{artifact}}`"
            ));
        }

        Ok(Self {
            source_line,
            original: text.to_string(),
            words,
            expected,
            output_routing,
            check_output,
            streams: StreamContracts::default(),
        })
    }

    /// Attaches one exact stream contract to this command.
    ///
    /// The fixture grammar keeps these declarations adjacent to their `RUN`
    /// rather than simulating shell redirection. Output contracts require
    /// separate captures and cannot compete with the structural FileCheck
    /// checker for authority over the same bytes.
    fn set_stream_contract(
        &mut self,
        source_line: usize,
        kind: StreamKind,
        text: &str,
    ) -> Result<(), String> {
        if kind != StreamKind::Input && self.output_routing != OutputRouting::Separate {
            return Err(format!(
                "line {source_line}: {} cannot inspect a RUN whose stderr is merged with stdout",
                kind.directive_name()
            ));
        }
        if kind != StreamKind::Input && self.check_output {
            return Err(format!(
                "line {source_line}: {} cannot be combined with the RUN FileCheck suffix",
                kind.directive_name()
            ));
        }

        let bytes = parse_stream_text(source_line, kind, text)?;
        let slot = self.streams.slot_mut(kind);
        if slot.is_some() {
            return Err(format!(
                "line {source_line}: RUN has more than one {} directive",
                kind.directive_name()
            ));
        }
        *slot = Some(bytes);
        Ok(())
    }

    fn requires_hosted_native_profile(&self) -> bool {
        self.words.first().is_some_and(|word| word == "%{artifact}")
            || self.words.iter().any(|word| word == "--emit=executable")
            || self
                .words
                .windows(2)
                .any(|words| words == ["--emit", "executable"])
    }

    /// Requires exact output assertions to cover both separated streams.
    ///
    /// A lone stdout assertion can accidentally ignore an error, while a lone
    /// stderr assertion can ignore an unexpected data stream. Treating them as
    /// one pair makes application-level I/O fixtures exhaustive by default.
    fn validate_stream_contracts(&self) -> Result<(), String> {
        let has_stdout = self.streams.standard_output.is_some();
        let has_stderr = self.streams.standard_error.is_some();
        if has_stdout == has_stderr {
            return Ok(());
        }

        let missing = if has_stdout { "STDERR" } else { "STDOUT" };
        Err(format!(
            "line {}: exact output contract also requires the missing {missing} directive",
            self.source_line
        ))
    }

    fn materialize(&self, fixture_path: &Path, sandbox: &FixtureSandbox) -> MaterializedCommand {
        let arguments = self
            .words
            .iter()
            .map(|word| substitute_word(word, fixture_path, sandbox))
            .collect::<Vec<_>>();
        let display = arguments
            .iter()
            .map(|argument| format!("{argument:?}"))
            .collect::<Vec<_>>()
            .join(" ");
        let (program, arguments) = arguments
            .split_first()
            .expect("validated RUN directive has a program");

        MaterializedCommand {
            program: program.clone(),
            arguments: arguments.to_vec(),
            display,
        }
    }

    fn verify_termination(&self, command: &str, output: &CapturedProcess) -> Result<(), String> {
        let matches = match (self.expected, output.termination) {
            (ExpectedTermination::ExitCode(expected), ObservedTermination::ExitCode(actual)) => {
                i32::from(expected) == actual
            }
            (ExpectedTermination::SourceRejection, ObservedTermination::ExitCode(1)) => true,
            (
                ExpectedTermination::RuntimeTrap,
                ObservedTermination::Aborted | ObservedTermination::Signaled(_),
            ) => true,
            _ => false,
        };

        if matches {
            return Ok(());
        }

        let expected = match self.expected {
            ExpectedTermination::ExitCode(code) => format!("normal exit {code}"),
            ExpectedTermination::SourceRejection => {
                "Lace source rejection with normal exit 1".to_string()
            }
            ExpectedTermination::RuntimeTrap => "runtime trap by abort or signal".to_string(),
        };
        let observed = if self.expected == ExpectedTermination::SourceRejection
            && output.termination == ObservedTermination::ExitCode(101)
        {
            "compiler panic (exit 101)".to_string()
        } else {
            output.termination.to_string()
        };

        Err(self.failure_heading(
            command,
            &format!(
                "expected {expected}, observed {observed}\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ),
        ))
    }

    /// Checks exact separated output only after the process terminates as expected.
    fn verify_exact_streams(&self, command: &str, output: &CapturedProcess) -> Result<(), String> {
        self.verify_exact_stream(
            command,
            StreamKind::Output,
            self.streams.standard_output.as_deref(),
            &output.stdout,
        )?;
        self.verify_exact_stream(
            command,
            StreamKind::Error,
            self.streams.standard_error.as_deref(),
            &output.stderr,
        )
    }

    fn verify_exact_stream(
        &self,
        command: &str,
        kind: StreamKind,
        expected: Option<&[u8]>,
        observed: &[u8],
    ) -> Result<(), String> {
        let Some(expected) = expected else {
            return Ok(());
        };
        if expected == observed {
            return Ok(());
        }

        Err(self.failure_heading(
            command,
            &format!(
                "{} mismatch\nexpected: {}\nobserved: {}",
                kind.display_name(),
                display_stream_bytes(expected),
                display_stream_bytes(observed)
            ),
        ))
    }

    fn failure_heading(&self, command: &str, detail: &str) -> String {
        format!(
            "RUN at source line {} failed\ndirective: {}\ncommand: {command}\n{detail}",
            self.source_line, self.original
        )
    }
}

/// Exact outcome classes keep source rejection, runtime traps, and exits disjoint.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExpectedTermination {
    ExitCode(u8),
    SourceRejection,
    /// A generated program stopped through a host-observed trap mechanism.
    ///
    /// The exact signal is target-specific and therefore is not part of the
    /// Lace contract. Timeouts, normal nonzero exits, and harness failures are
    /// intentionally separate outcomes.
    RuntimeTrap,
}

#[derive(Debug)]
struct MaterializedCommand {
    program: OsString,
    arguments: Vec<OsString>,
    display: String,
}

/// Exact UTF-8 bytes attached to one command's three standard streams.
///
/// `None` means that the fixture makes no assertion for that stream. `Some`
/// with an empty vector is an explicit empty-input or empty-output contract.
#[derive(Debug, Default)]
struct StreamContracts {
    standard_input: Option<Vec<u8>>,
    standard_output: Option<Vec<u8>>,
    standard_error: Option<Vec<u8>>,
}

impl StreamContracts {
    fn slot_mut(&mut self, kind: StreamKind) -> &mut Option<Vec<u8>> {
        match kind {
            StreamKind::Input => &mut self.standard_input,
            StreamKind::Output => &mut self.standard_output,
            StreamKind::Error => &mut self.standard_error,
        }
    }
}

/// One standard stream named by a fixture directive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StreamKind {
    Input,
    Output,
    Error,
}

impl StreamKind {
    fn directive_name(self) -> &'static str {
        match self {
            Self::Input => "STDIN",
            Self::Output => "STDOUT",
            Self::Error => "STDERR",
        }
    }

    fn display_name(self) -> &'static str {
        match self {
            Self::Input => "standard input",
            Self::Output => "standard output",
            Self::Error => "standard error",
        }
    }
}

/// Owns all artifacts and captures produced by one fixture scenario.
struct FixtureSandbox {
    directory: TempDir,
}

impl FixtureSandbox {
    fn create(fixture_path: &Path) -> Result<Self, String> {
        let fixture_name = fixture_path
            .file_stem()
            .and_then(|name| name.to_str())
            .unwrap_or("fixture");
        let directory = tempfile::Builder::new()
            .prefix(&format!("lace-{fixture_name}-"))
            .tempdir()
            .map_err(|error| format!("failed to create fixture sandbox: {error}"))?;
        Ok(Self { directory })
    }

    fn path(&self) -> &Path {
        self.directory.path()
    }

    fn artifact_path(&self) -> PathBuf {
        self.path().join("artifact")
    }

    fn capture_stem(&self, command_index: usize) -> PathBuf {
        self.path().join(format!("command-{command_index}"))
    }

    /// Materializes command input as a regular sandbox file.
    ///
    /// File-backed input avoids a writer thread and cannot fill a pipe while
    /// the harness is waiting for a verbose or stalled child.
    fn write_standard_input(&self, command_index: usize, bytes: &[u8]) -> Result<PathBuf, String> {
        let path = self.path().join(format!("command-{command_index}.stdin"));
        fs::write(&path, bytes).map_err(|error| {
            format!("failed to write fixture input {}: {error}", path.display())
        })?;
        Ok(path)
    }

    fn finish(self, result: Result<(), String>) -> Result<(), String> {
        let cleanup = self
            .directory
            .close()
            .map_err(|error| format!("failed to remove fixture sandbox: {error}"));

        match (result, cleanup) {
            (Ok(()), Ok(())) => Ok(()),
            (Err(failure), Ok(())) => Err(failure),
            (Ok(()), Err(cleanup)) => Err(cleanup),
            (Err(failure), Err(cleanup)) => Err(format!("{failure}\n{cleanup}")),
        }
    }
}

/// Decodes one exact stream value from a JSON string literal.
///
/// Reusing a familiar escaped-string grammar makes newlines, quotes, null
/// bytes, and an explicitly empty stream unambiguous without inventing shell
/// quoting or an ad-hoc fixture escape language.
fn parse_stream_text(source_line: usize, kind: StreamKind, text: &str) -> Result<Vec<u8>, String> {
    if text.is_empty() {
        return Err(format!(
            "line {source_line}: {} requires a JSON string literal",
            kind.directive_name()
        ));
    }

    let value = serde_json::from_str::<String>(text).map_err(|error| {
        format!(
            "line {source_line}: {} is not a valid JSON string literal: {error}",
            kind.directive_name()
        )
    })?;
    Ok(value.into_bytes())
}

fn display_stream_bytes(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok(text) => format!("{text:?}"),
        Err(_) => format!("{bytes:?}"),
    }
}

fn split_filecheck_suffix(source_line: usize, text: &str) -> Result<(&str, bool), String> {
    let pipe_count = text.bytes().filter(|byte| *byte == b'|').count();
    if pipe_count == 0 {
        return Ok((text.trim(), false));
    }
    if pipe_count > 1 {
        return Err(format!(
            "line {source_line}: RUN supports only one final FileCheck pipe"
        ));
    }

    let (producer, checker) = text
        .rsplit_once('|')
        .expect("one pipe was counted in RUN directive");
    let checker = checker.trim();
    if checker != "%{filecheck} %s" {
        return Err(format!(
            "line {source_line}: unsupported fixture checker `{checker}`; expected \
             `%{{filecheck}} %s`"
        ));
    }

    Ok((producer.trim(), true))
}

fn parse_expectation(
    source_line: usize,
    producer: &str,
) -> Result<(&str, ExpectedTermination), String> {
    if let Some(command) = producer.strip_prefix("not ") {
        if command.trim().is_empty() {
            return Err(format!("line {source_line}: `not` has no command"));
        }
        return Ok((command.trim(), ExpectedTermination::SourceRejection));
    }

    if let Some(expectation) = producer.strip_prefix("exit ") {
        let Some((status, command)) = expectation.split_once(" -- ") else {
            return Err(format!(
                "line {source_line}: exit expectation must be `exit N -- <command>`"
            ));
        };
        let status = status.parse::<u8>().map_err(|_| {
            format!("line {source_line}: exit status `{status}` is not between 0 and 255")
        })?;
        if command.trim().is_empty() {
            return Err(format!(
                "line {source_line}: exit expectation has no command"
            ));
        }
        return Ok((command.trim(), ExpectedTermination::ExitCode(status)));
    }

    if let Some(expectation) = producer.strip_prefix("trap ") {
        if expectation == "--" {
            return Err(format!(
                "line {source_line}: trap expectation has no command"
            ));
        }
        let Some(command) = expectation.strip_prefix("-- ") else {
            return Err(format!(
                "line {source_line}: trap expectation must be `trap -- <command>`"
            ));
        };
        if command.trim().is_empty() {
            return Err(format!(
                "line {source_line}: trap expectation has no command"
            ));
        }
        return Ok((command.trim(), ExpectedTermination::RuntimeTrap));
    }

    Ok((producer.trim(), ExpectedTermination::ExitCode(0)))
}

fn parse_output_routing(producer: &str) -> (&str, OutputRouting) {
    let Some(command) = producer.strip_suffix(" 2>&1") else {
        return (producer.trim(), OutputRouting::Separate);
    };

    (command.trim_end(), OutputRouting::MergeStderrIntoStdout)
}

fn validate_words(source_line: usize, words: &[String]) -> Result<(), String> {
    for word in words {
        let known_substitution =
            matches!(word.as_str(), "%{lace}" | "%s" | "%{tmp}" | "%{artifact}");
        if word.starts_with("%{") && word.ends_with('}') && !known_substitution {
            return Err(format!(
                "line {source_line}: unsupported substitution `{word}`"
            ));
        }
        if !known_substitution && (word.contains("%{") || word.contains("%s")) {
            return Err(format!(
                "line {source_line}: substitutions must occupy a complete argument: `{word}`"
            ));
        }
        if word.chars().any(|character| "$`|;&<>".contains(character)) {
            return Err(format!(
                "line {source_line}: unsupported shell syntax in argument `{word}`"
            ));
        }
    }

    Ok(())
}

fn substitute_word(word: &str, fixture_path: &Path, sandbox: &FixtureSandbox) -> OsString {
    match word {
        "%{lace}" => OsString::from(env!("CARGO_BIN_EXE_lace")),
        "%s" => fixture_path.as_os_str().to_owned(),
        "%{tmp}" => sandbox.path().as_os_str().to_owned(),
        "%{artifact}" => sandbox.artifact_path().into_os_string(),
        _ => OsString::from(word),
    }
}

fn verify_filecheck_output(
    fixture_path: &Path,
    fixture_source: &str,
    producer_output: &[u8],
) -> Result<(), String> {
    let producer_output = String::from_utf8(producer_output.to_vec())
        .map_err(|error| format!("checked output is not valid UTF-8: {error}"))?;
    let config = Config::default();
    let match_file = config.source_manager().load(
        SourceLanguage::Unknown,
        FileName::from(fixture_path.to_string_lossy().into_owned()),
        fixture_source.to_string(),
    );
    let input_file = config.source_manager().load(
        SourceLanguage::Unknown,
        FileName::from(format!("{}.stdout", fixture_path.display())),
        producer_output.clone(),
    );
    let mut test = Test::new(match_file, &config);

    test.verify(input_file)
        .map(|_| ())
        .map_err(|error| format!("FileCheck failed: {error:?}\nchecked output:\n{producer_output}"))
}

#[cfg(test)]
#[path = "harness/tests.rs"]
mod tests;
