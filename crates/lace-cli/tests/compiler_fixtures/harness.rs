//! Failure-aware orchestration of compiler fixture contracts.
//!
//! A fixture is an ordered miniature scenario rather than an arbitrary shell
//! script. The contract module parses its source-level assertions, while the
//! process module owns one bounded operating-system child. This module connects
//! those layers: it owns the shared sandbox, substitutes fixture paths, maps
//! explicit I/O contracts to process requests, and checks observations without
//! losing the originating `RUN` line or text.
//!
//! The fixture-wide environment profile follows the same path as source and
//! artifact substitutions: validation publishes one typed identity, and every
//! Lace compile RUN materializes that identity as the public CLI value. The
//! harness never chooses a profile from an emit kind or native resource.
//!
//! Native fixture contracts add one more bounded adaptation here: the harness
//! selects declared host tools, validates repository-owned sidecars before any
//! command runs, and installs an explicit linker choice only on Lace executable
//! link requests. Those resources stay typed until direct process launch; the
//! fixture language never gains arbitrary environment assignment or a shell.
//! Target applicability is evaluated before that resource boundary from the
//! compiler target model's published capabilities. A non-applicable proof is
//! reported as its own successful orchestration outcome; it never weakens a
//! hard requirement of an applicable fixture.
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
    CommandWord, FixtureApplicability, FixtureContract, FixtureLinker, FixtureRequirement,
    FixtureTool, OutputRouting as ContractOutputRouting, RunContract, RunOrigin, Substitution,
};
use litcheck_filecheck::{
    litcheck::diagnostics::{FileName, SourceLanguage},
    Config, Test,
};
use process::{
    CaptureMode, ChildEnvironmentOverride, ProcessFailure, ProcessRequest, StandardInputSource,
};
use std::{
    ffi::OsString,
    fmt, fs,
    path::{Path, PathBuf},
    time::Duration,
};
use tempfile::TempDir;
use verification::{
    select_filecheck_input, verify_exact_output, verify_outcome, ExpectationMismatch,
};

const COMMAND_TIMEOUT: Duration = Duration::from_secs(10);

/// Executes every directive in one fixture and reports cleanup failures too.
///
/// Directives share a sandbox so that one command can produce `%{artifact}` and
/// a later command can execute it. The sandbox is explicitly closed on every
/// ordinary return; `TempDir` remains the unwinding fallback if the test panics.
pub(super) fn run_fixture(
    workspace_root: &Path,
    fixture_path: &Path,
) -> Result<FixtureOutcome, String> {
    run_fixture_with_target_capabilities(
        workspace_root,
        fixture_path,
        FixtureTargetCapabilities::selected_host(),
    )
}

/// Result of applying and, when applicable, executing one fixture contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FixtureOutcome {
    /// Every command and observation in the fixture contract succeeded.
    Passed,
    /// The selected target does not provide the capability the proof concerns.
    NotApplicable(FixtureApplicability),
}

impl FixtureOutcome {
    /// Returns the stable predicate name for a non-applicable outcome.
    pub(super) const fn non_applicability_name(self) -> Option<&'static str> {
        match self {
            Self::Passed => None,
            Self::NotApplicable(applicability) => Some(applicability.name()),
        }
    }
}

/// Published selected-target facts consumed by applicability predicates.
///
/// Production construction copies the target model's answer rather than
/// reproducing its platform audit. Keeping this adapter explicit also lets
/// orchestration tests prove both classifications on one development host.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct FixtureTargetCapabilities {
    has_posix_abi: bool,
}

impl FixtureTargetCapabilities {
    fn selected_host() -> Self {
        let target = lace_target::resolve_target(lace_target::Target::Host);
        Self {
            has_posix_abi: target.posix_abi().is_some(),
        }
    }
}

/// Runs one fixture against an explicit snapshot of selected-target facts.
fn run_fixture_with_target_capabilities(
    workspace_root: &Path,
    fixture_path: &Path,
    target: FixtureTargetCapabilities,
) -> Result<FixtureOutcome, String> {
    let fixture_source = fs::read_to_string(fixture_path)
        .map_err(|error| format!("failed to read fixture: {error}"))?;
    let contract = FixtureContract::parse(&fixture_source)?;
    if let Some(applicability) = contract.applicability() {
        let applies = match applicability {
            FixtureApplicability::TargetHasPosixAbi => target.has_posix_abi,
        };
        if !applies {
            return Ok(FixtureOutcome::NotApplicable(applicability));
        }
    }

    let resources = FixtureResources::resolve(&contract, fixture_path)?;
    let sandbox = FixtureSandbox::create(fixture_path)?;
    let result = execute_contract(
        &contract,
        &resources,
        workspace_root,
        fixture_path,
        &fixture_source,
        &sandbox,
        COMMAND_TIMEOUT,
    );

    sandbox.finish(result)?;
    Ok(FixtureOutcome::Passed)
}

/// Executes a previously validated contract in source order.
fn execute_contract(
    contract: &FixtureContract,
    resources: &FixtureResources,
    workspace_root: &Path,
    fixture_path: &Path,
    fixture_source: &str,
    sandbox: &FixtureSandbox,
    timeout: Duration,
) -> Result<(), String> {
    for (command_index, run) in contract.runs().iter().enumerate() {
        let command =
            materialize_command(run, contract.profile(), resources, fixture_path, sandbox);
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
            environment_overrides: child_environment_overrides(contract, run, resources, sandbox),
            standard_input,
            capture: capture_mode(run.command_io().output().routing()),
            capture_stem: sandbox.capture_stem(command_index),
            timeout,
        };
        let observation = process::run(request)
            .map_err(|error| run_failure(run, &command.display, RunFailureKind::Process(error)))?;

        verify_outcome(run.expected_outcome(), &observation).map_err(|error| {
            run_failure(run, &command.display, RunFailureKind::Expectation(error))
        })?;
        if let Some(expected) = run.command_io().output().exact_output() {
            verify_exact_output(expected, &observation).map_err(|error| {
                run_failure(run, &command.display, RunFailureKind::Expectation(error))
            })?;
        }
        if let Some(filecheck_input) = run.filecheck_input() {
            let (checked_output, stderr_evidence) =
                select_filecheck_input(filecheck_input, &observation.output).map_err(|error| {
                    run_failure(run, &command.display, RunFailureKind::Expectation(error))
                })?;
            verify_filecheck_output(
                fixture_path,
                fixture_source,
                filecheck_input,
                checked_output,
            )
            .map_err(|error| {
                run_failure(
                    run,
                    &command.display,
                    RunFailureKind::FileCheck {
                        error,
                        stderr: stderr_evidence.to_vec(),
                    },
                )
            })?;
        }
    }

    Ok(())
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

/// Applies only the typed whole-argument substitutions accepted by the grammar.
fn materialize_command(
    run: &RunContract,
    environment_profile: lace_driver::EnvironmentProfile,
    resources: &FixtureResources,
    fixture_path: &Path,
    sandbox: &FixtureSandbox,
) -> MaterializedCommand {
    let program = materialize_word(
        run.command().program(),
        environment_profile,
        resources,
        fixture_path,
        sandbox,
    );
    let arguments = run
        .command()
        .arguments()
        .iter()
        .map(|argument| {
            materialize_word(
                argument,
                environment_profile,
                resources,
                fixture_path,
                sandbox,
            )
        })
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

/// External resources resolved and validated before a fixture scenario runs.
///
/// Tool selection preserves operating-system strings and never interprets
/// shell words. An unavailable selection remains a real program name so the
/// first command that requires it produces ordinary contextual spawn evidence.
/// Repository sidecars are retained only after their file contract succeeds.
struct FixtureResources {
    host_c_compiler: Option<OsString>,
    c_source: Option<PathBuf>,
}

impl FixtureResources {
    /// Resolves only resources named by the validated fixture contract.
    fn resolve(contract: &FixtureContract, fixture_path: &Path) -> Result<Self, String> {
        let host_c_compiler = contract
            .requirements()
            .contains(&FixtureRequirement::Tool(FixtureTool::CCompiler))
            .then(|| {
                std::env::var_os("LACE_FIXTURE_C_COMPILER")
                    .or_else(|| std::env::var_os("LACE_LINKER"))
                    .unwrap_or_else(|| OsString::from("cc"))
            });
        let c_source = contract
            .uses_c_sidecar()
            .then(|| resolve_c_sidecar(fixture_path))
            .transpose()?;
        Ok(Self {
            host_c_compiler,
            c_source,
        })
    }

    #[cfg(test)]
    fn without_native_resources() -> Self {
        Self {
            host_c_compiler: None,
            c_source: None,
        }
    }

    #[cfg(test)]
    fn with_host_c_compiler(program: impl Into<OsString>) -> Self {
        Self {
            host_c_compiler: Some(program.into()),
            c_source: None,
        }
    }

    #[cfg(test)]
    fn with_c_sidecar(program: impl Into<OsString>, c_source: PathBuf) -> Self {
        Self {
            host_c_compiler: Some(program.into()),
            c_source: Some(c_source),
        }
    }

    fn host_c_compiler(&self) -> &std::ffi::OsStr {
        self.host_c_compiler
            .as_deref()
            .expect("validated native contracts require a selected C compiler")
    }

    fn c_source(&self) -> &Path {
        self.c_source
            .as_deref()
            .expect("validated contracts resolve C sidecars before materialization")
    }
}

/// Resolves the conventional C sibling without following a sidecar symlink.
///
/// Both Lace source forms share one human-facing basename: `example.lace` and
/// `example.lace.md` therefore resolve `example.c`. Removing the optional
/// Markdown suffix before replacing the Lace suffix keeps the sidecar beside
/// the program it supports without inventing the surprising
/// `example.lace.c` compound extension.
fn resolve_c_sidecar(fixture_path: &Path) -> Result<PathBuf, String> {
    let lace_source_path = match fixture_path
        .extension()
        .and_then(|extension| extension.to_str())
    {
        Some("lace") => fixture_path.to_path_buf(),
        Some("md")
            if fixture_path
                .file_stem()
                .and_then(|stem| Path::new(stem).extension())
                .and_then(|extension| extension.to_str())
                == Some("lace") =>
        {
            fixture_path.with_extension("")
        }
        _ => {
            return Err(format!(
                "C sidecars require a .lace or .lace.md fixture, but got {}",
                fixture_path.display()
            ));
        }
    };

    let c_source = lace_source_path.with_extension("c");
    let metadata = fs::symlink_metadata(&c_source).map_err(|error| {
        format!(
            "failed to inspect required C sidecar {}: {error}",
            c_source.display()
        )
    })?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_file() {
        return Err(format!(
            "required C sidecar {} is not a regular, non-symlink file",
            c_source.display()
        ));
    }

    Ok(c_source)
}

/// Constructs the only child environment mutation exposed by fixture syntax.
fn child_environment_overrides(
    contract: &FixtureContract,
    run: &RunContract,
    resources: &FixtureResources,
    sandbox: &FixtureSandbox,
) -> Vec<ChildEnvironmentOverride> {
    if !run.requests_lace_executable_link() {
        return Vec::new();
    }

    let Some(linker) = contract.linker_selection() else {
        return Vec::new();
    };
    let program = match linker {
        FixtureLinker::HostCCompiler => resources.host_c_compiler().to_owned(),
        FixtureLinker::Unavailable => sandbox.unavailable_linker_path().into_os_string(),
    };
    vec![ChildEnvironmentOverride::new("LACE_LINKER", program)]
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

    fn auxiliary_object_path(&self) -> PathBuf {
        self.path().join("auxiliary-native-input")
    }

    fn missing_auxiliary_object_path(&self) -> PathBuf {
        self.path().join("missing-auxiliary-native-input")
    }

    fn unavailable_linker_path(&self) -> PathBuf {
        self.path().join("unavailable-linker")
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

fn materialize_word(
    word: &CommandWord,
    environment_profile: lace_driver::EnvironmentProfile,
    resources: &FixtureResources,
    fixture_path: &Path,
    sandbox: &FixtureSandbox,
) -> OsString {
    match word {
        CommandWord::Literal(text) => OsString::from(text),
        CommandWord::Substitution(Substitution::LaceExecutable) => {
            OsString::from(env!("CARGO_BIN_EXE_lace"))
        }
        CommandWord::Substitution(Substitution::EnvironmentProfile) => {
            OsString::from(environment_profile.name())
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
        CommandWord::Substitution(Substitution::CCompiler) => {
            resources.host_c_compiler().to_owned()
        }
        CommandWord::Substitution(Substitution::CSource) => {
            resources.c_source().as_os_str().to_owned()
        }
        CommandWord::Substitution(Substitution::AuxiliaryObject) => {
            sandbox.auxiliary_object_path().into_os_string()
        }
        CommandWord::Substitution(Substitution::AuxiliaryObjectInput) => {
            native_object_input(sandbox.auxiliary_object_path())
        }
        CommandWord::Substitution(Substitution::MissingAuxiliaryObjectInput) => {
            native_object_input(sandbox.missing_auxiliary_object_path())
        }
    }
}

/// Builds the public CLI's tagged path without Unicode conversion or reparsing.
fn native_object_input(path: PathBuf) -> OsString {
    let mut argument = OsString::from("object-file=");
    argument.push(path);
    argument
}

fn verify_filecheck_output(
    fixture_path: &Path,
    fixture_source: &str,
    input: contract::FileCheckInput,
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
        FileName::from(format!(
            "{}.{}",
            fixture_path.display(),
            input.file_name_suffix()
        )),
        producer_output.clone(),
    );
    let mut test = Test::new(match_file, &config);

    test.verify(input_file).map(|_| ()).map_err(|error| {
        format!(
            "FileCheck failed while checking {}.{}: {error:?}\nchecked output:\n{producer_output}",
            fixture_path.display(),
            input.file_name_suffix()
        )
    })
}

#[cfg(test)]
#[path = "harness/tests.rs"]
mod tests;
