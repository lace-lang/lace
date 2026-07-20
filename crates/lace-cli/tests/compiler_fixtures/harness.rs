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
            }
        }

        if directives.is_empty() {
            return Err("fixture has no RUN directives".to_string());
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
            let capture_stem = sandbox.capture_stem(command_index);
            let request = ProcessRequest {
                program: command.program,
                arguments: command.arguments,
                working_directory: workspace_root.to_path_buf(),
                output_routing: directive.output_routing,
                capture_stem,
                timeout,
            };
            let output = process::run(request).map_err(|error| {
                directive
                    .failure_heading(&command.display, &format!("could not run command: {error}"))
            })?;

            directive.verify_termination(&command.display, &output)?;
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
        })
    }

    fn requires_hosted_native_profile(&self) -> bool {
        self.words.first().is_some_and(|word| word == "%{artifact}")
            || self.words.iter().any(|word| word == "--emit=executable")
            || self
                .words
                .windows(2)
                .any(|words| words == ["--emit", "executable"])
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
mod tests {
    use super::*;

    #[test]
    fn parses_success_rejection_exact_status_and_trap_contracts() {
        let source = r#"
// RUN: /bin/true
// RUN: not %{lace} compile %s --emit hir 2>&1 | %{filecheck} %s
// RUN: exit 7 -- %{artifact}
// RUN: trap -- %{artifact}
"#;
        let fixture = Fixture::parse(&format!("// PROFILE: {HOSTED_NATIVE_PROFILE}\n{source}"))
            .expect("fixture contract should parse");

        assert_eq!(
            fixture.directives[0].expected,
            ExpectedTermination::ExitCode(0)
        );
        assert_eq!(
            fixture.directives[1].expected,
            ExpectedTermination::SourceRejection
        );
        assert_eq!(
            fixture.directives[1].output_routing,
            OutputRouting::MergeStderrIntoStdout
        );
        assert_eq!(
            fixture.directives[2].expected,
            ExpectedTermination::ExitCode(7)
        );
        assert_eq!(
            fixture.directives[3].expected,
            ExpectedTermination::RuntimeTrap
        );
    }

    #[test]
    fn rejects_ambiguous_or_overbroad_directives() {
        let cases = [
            (
                "// RUN: not /bin/false",
                "reserved for expected Lace source rejection",
            ),
            (
                "// RUN: not %{lace} compile %s --emit hir",
                "must check its diagnostic",
            ),
            ("// RUN: exit 256 -- /bin/true", "not between 0 and 255"),
            ("// RUN: exit 7 /bin/true", "must be `exit N -- <command>`"),
            ("// RUN: trap /bin/false", "must be `trap -- <command>`"),
            ("// RUN: trap -- ", "trap expectation has no command"),
            (
                "// RUN: trap -- %{lace} compile %s --emit hir",
                "reserved for a generated `%{artifact}`",
            ),
            ("// RUN: /bin/true | cat", "unsupported fixture checker"),
            ("// RUN: /bin/true ; /bin/false", "unsupported shell syntax"),
            ("// RUN: %{lace}-suffix", "complete argument"),
        ];

        for (source, expected) in cases {
            let error = Fixture::parse(source).expect_err("fixture should be rejected");
            assert!(
                error.contains(expected),
                "`{source}` produced `{error}`, expected `{expected}`"
            );
        }
    }

    #[test]
    fn requires_an_explicit_profile_for_native_artifacts() {
        let error = Fixture::parse("// RUN: %{lace} compile %s --emit executable -o %{artifact}\n")
            .expect_err("native fixture should require a profile");

        assert!(error.contains("PROFILE: hosted-native-test"));

        let error = Fixture::parse("// RUN: %{artifact}\n")
            .expect_err("executing a fixture artifact should require a profile");
        assert!(error.contains("PROFILE: hosted-native-test"));

        let error = Fixture::parse("// RUN: %{lace} compile %s --emit=executable -o %{artifact}\n")
            .expect_err("equals-style executable emission should require a profile");
        assert!(error.contains("PROFILE: hosted-native-test"));

        Fixture::parse("// PROFILE: hosted-native-test\n// RUN: exit 0 -- %{artifact}\n")
            .expect("hosted profile should authorize an artifact invocation");
        Fixture::parse("// PROFILE: hosted-native-test\n// RUN: trap -- %{artifact}\n")
            .expect("hosted profile should authorize a trapping artifact invocation");
    }

    #[test]
    fn sandboxes_are_unique_and_explicitly_removed() {
        let first = FixtureSandbox::create(Path::new("first.lace")).expect("first sandbox");
        let second = FixtureSandbox::create(Path::new("second.lace")).expect("second sandbox");
        let first_path = first.path().to_path_buf();
        let second_path = second.path().to_path_buf();

        assert_ne!(first_path, second_path);
        first.finish(Ok(())).expect("first cleanup");
        second
            .finish(Err("fixture failed".to_string()))
            .expect_err("fixture failure");
        assert!(!first_path.exists());
        assert!(!second_path.exists());
    }

    #[test]
    fn distinguishes_compiler_panic_from_expected_rejection() {
        let directive =
            RunDirective::parse(4, "not %{lace} compile %s --emit hir | %{filecheck} %s")
                .expect("rejection directive");
        let output = CapturedProcess {
            termination: ObservedTermination::ExitCode(101),
            stdout: Vec::new(),
            stderr: b"panic".to_vec(),
        };

        let error = directive
            .verify_termination("lace compile", &output)
            .expect_err("panic must not satisfy rejection");
        assert!(error.contains("compiler panic (exit 101)"));
    }

    #[test]
    fn accepts_status_one_as_an_intentional_program_result() {
        let directive =
            RunDirective::parse(2, "exit 1 -- /bin/false").expect("exact program status directive");
        let output = CapturedProcess {
            termination: ObservedTermination::ExitCode(1),
            stdout: Vec::new(),
            stderr: Vec::new(),
        };

        directive
            .verify_termination("/bin/false", &output)
            .expect("program status one is not source rejection");
    }

    #[test]
    fn runtime_trap_accepts_only_abort_or_signal_termination() {
        let directive =
            RunDirective::parse(3, "trap -- %{artifact}").expect("runtime trap directive");

        for termination in [
            ObservedTermination::Aborted,
            ObservedTermination::Signaled(4),
        ] {
            directive
                .verify_termination(
                    "generated artifact",
                    &CapturedProcess {
                        termination,
                        stdout: Vec::new(),
                        stderr: Vec::new(),
                    },
                )
                .expect("abort and signal termination both satisfy the trap contract");
        }

        for termination in [
            ObservedTermination::ExitCode(0),
            ObservedTermination::ExitCode(1),
            ObservedTermination::ExitCode(101),
            ObservedTermination::Abnormal,
            ObservedTermination::TimedOut(Duration::from_secs(10)),
        ] {
            let error = directive
                .verify_termination(
                    "generated artifact",
                    &CapturedProcess {
                        termination,
                        stdout: Vec::new(),
                        stderr: Vec::new(),
                    },
                )
                .expect_err("non-trap outcomes must retain their distinct classifications");
            assert!(error.contains("expected runtime trap by abort or signal"));
        }
    }
}
