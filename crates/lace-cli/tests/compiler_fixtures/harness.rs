//! Failure-aware orchestration of compiler fixture contracts.
//!
//! A fixture is an ordered miniature scenario rather than an arbitrary shell
//! script. The contract module parses its source-level assertions, while the
//! process module owns one bounded operating-system child. This module connects
//! those layers: it owns the shared sandbox, substitutes fixture paths, maps
//! explicit I/O contracts to process requests, and checks observations without
//! losing the originating `RUN` line or text.
//!
//! That dependency direction keeps syntax independent from execution and keeps
//! process management independent from fixture grammar. All generated files
//! remain in one sandbox so a command can build `%{artifact}` and a later
//! command can execute it, with cleanup evidence preserved on every return.

#[path = "harness/contract.rs"]
mod contract;
#[path = "harness/process.rs"]
mod process;
#[path = "harness/verification.rs"]
mod verification;

use contract::{
    CommandWord, FixtureContract, OutputRouting as ContractOutputRouting, RunContract, RunOrigin,
    Substitution,
};
use litcheck_filecheck::{
    litcheck::diagnostics::{FileName, SourceLanguage},
    Config, Test,
};
use process::{CaptureMode, ProcessFailure, ProcessRequest, StandardInputSource};
use std::{
    ffi::OsString,
    fmt, fs,
    path::{Path, PathBuf},
    time::Duration,
};
use tempfile::TempDir;
use verification::{verify_exact_output, verify_termination, ExpectationMismatch};

const COMMAND_TIMEOUT: Duration = Duration::from_secs(10);

/// Executes every directive in one fixture and reports cleanup failures too.
///
/// Directives share a sandbox so that one command can produce `%{artifact}` and
/// a later command can execute it. The sandbox is explicitly closed on every
/// ordinary return; `TempDir` remains the unwinding fallback if the test panics.
pub(super) fn run_fixture(workspace_root: &Path, fixture_path: &Path) -> Result<(), String> {
    let fixture_source = fs::read_to_string(fixture_path)
        .map_err(|error| format!("failed to read fixture: {error}"))?;
    let contract = FixtureContract::parse(&fixture_source)?;
    let sandbox = FixtureSandbox::create(fixture_path)?;
    let result = execute_contract(
        &contract,
        workspace_root,
        fixture_path,
        &fixture_source,
        &sandbox,
        COMMAND_TIMEOUT,
    );

    sandbox.finish(result)
}

/// Executes a previously validated contract in source order.
fn execute_contract(
    contract: &FixtureContract,
    workspace_root: &Path,
    fixture_path: &Path,
    fixture_source: &str,
    sandbox: &FixtureSandbox,
    timeout: Duration,
) -> Result<(), String> {
    for (command_index, run) in contract.runs().iter().enumerate() {
        let command = materialize_command(run, fixture_path, sandbox);
        let standard_input = match run.command_io().input().exact_bytes() {
            Some(bytes) => StandardInputSource::File(
                sandbox
                    .write_standard_input(command_index, bytes)
                    .map_err(|error| {
                        run_failure(run, &command.display, RunFailureKind::Input(error))
                    })?,
            ),
            None => StandardInputSource::EndOfFile,
        };
        let request = ProcessRequest {
            program: command.program,
            arguments: command.arguments,
            working_directory: workspace_root.to_path_buf(),
            standard_input,
            capture: capture_mode(run.command_io().output().routing()),
            capture_stem: sandbox.capture_stem(command_index),
            timeout,
        };
        let observation = process::run(request)
            .map_err(|error| run_failure(run, &command.display, RunFailureKind::Process(error)))?;

        verify_termination(run.expected_termination(), &observation).map_err(|error| {
            run_failure(run, &command.display, RunFailureKind::Expectation(error))
        })?;
        if let Some(expected) = run.command_io().output().exact_output() {
            verify_exact_output(expected, &observation).map_err(|error| {
                run_failure(run, &command.display, RunFailureKind::Expectation(error))
            })?;
        }
        if run.command_io().output().uses_filecheck() {
            let (checked_output, stderr_evidence) = filecheck_captures(&observation.output);
            verify_filecheck_output(fixture_path, fixture_source, checked_output).map_err(
                |error| {
                    run_failure(
                        run,
                        &command.display,
                        RunFailureKind::FileCheck {
                            error,
                            stderr: stderr_evidence.to_vec(),
                        },
                    )
                },
            )?;
        }
    }

    Ok(())
}

/// Selects FileCheck input and independent stderr evidence from physical captures.
fn filecheck_captures(output: &process::CapturedOutput) -> (&[u8], &[u8]) {
    match output {
        process::CapturedOutput::Separate { stdout, stderr } => (stdout, stderr),
        process::CapturedOutput::Merged { stdout_and_stderr } => (stdout_and_stderr, &[]),
    }
}

fn capture_mode(routing: ContractOutputRouting) -> CaptureMode {
    match routing {
        ContractOutputRouting::Separate => CaptureMode::Separate,
        ContractOutputRouting::MergeStderrIntoStdout => CaptureMode::MergeStderrIntoStdout,
    }
}

#[derive(Debug)]
struct MaterializedCommand {
    program: OsString,
    arguments: Vec<OsString>,
    display: String,
}

/// Applies only the four whole-argument substitutions accepted by the grammar.
fn materialize_command(
    run: &RunContract,
    fixture_path: &Path,
    sandbox: &FixtureSandbox,
) -> MaterializedCommand {
    let program = materialize_word(run.command().program(), fixture_path, sandbox);
    let arguments = run
        .command()
        .arguments()
        .iter()
        .map(|argument| materialize_word(argument, fixture_path, sandbox))
        .collect::<Vec<_>>();
    let display = std::iter::once(&program)
        .chain(arguments.iter())
        .map(|argument| format!("{argument:?}"))
        .collect::<Vec<_>>()
        .join(" ");

    MaterializedCommand {
        program,
        arguments,
        display,
    }
}

/// Complete contextual failure for one materialized `RUN` contract.
struct RunFailure {
    origin: RunOrigin,
    command: String,
    kind: RunFailureKind,
}

enum RunFailureKind {
    Input(String),
    Process(ProcessFailure),
    Expectation(ExpectationMismatch),
    FileCheck { error: String, stderr: Vec<u8> },
}

impl fmt::Display for RunFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "RUN at source line {} failed\ndirective: {}\ncommand: {}\n{}",
            self.origin.source_line(),
            self.origin.original(),
            self.command,
            self.kind
        )
    }
}

impl fmt::Display for RunFailureKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input(error) => write!(formatter, "could not materialize command input: {error}"),
            Self::Process(error) => write!(formatter, "could not run command: {error}"),
            Self::Expectation(error) => error.fmt(formatter),
            Self::FileCheck { error, stderr } => write!(
                formatter,
                "{error}\nstderr:\n{}",
                String::from_utf8_lossy(stderr)
            ),
        }
    }
}

fn run_failure(run: &RunContract, command: &str, kind: RunFailureKind) -> String {
    RunFailure {
        origin: run.origin().clone(),
        command: command.to_string(),
        kind,
    }
    .to_string()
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

fn materialize_word(word: &CommandWord, fixture_path: &Path, sandbox: &FixtureSandbox) -> OsString {
    match word {
        CommandWord::Literal(text) => OsString::from(text),
        CommandWord::Substitution(Substitution::LaceExecutable) => {
            OsString::from(env!("CARGO_BIN_EXE_lace"))
        }
        CommandWord::Substitution(Substitution::FixtureSource) => {
            fixture_path.as_os_str().to_owned()
        }
        CommandWord::Substitution(Substitution::TemporaryDirectory) => {
            sandbox.path().as_os_str().to_owned()
        }
        CommandWord::Substitution(Substitution::Artifact) => {
            sandbox.artifact_path().into_os_string()
        }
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
