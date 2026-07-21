//! Process-group ownership and capture for one fixture command.
//!
//! Fixture commands need deterministic standard streams and bounded lifetimes
//! without involving a shell or a pipe-pumping thread. Optional input therefore
//! arrives as a sandbox-owned regular file, while absent input uses the null
//! device to deliver immediate EOF. Output likewise goes to regular capture
//! files so a verbose child cannot block while the harness waits for its exit.
//!
//! A process group completes that ownership model for the timeout contract:
//! killing only the direct child could leave a compiler subprocess or generated
//! program alive after the fixture sandbox has been removed. This module opens
//! the request's files, launches and monitors the group, classifies termination,
//! and returns the captured bytes; fixture syntax and assertions stay in the
//! parent harness module. A request may also install explicit environment
//! overrides in its child without mutating the harness process's environment.

use command_group::{CommandGroup, GroupChild};
use std::{
    error::Error,
    ffi::OsString,
    fmt,
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    thread,
    time::{Duration, Instant},
};

const POLL_INTERVAL: Duration = Duration::from_millis(5);

/// Physical routing used while capturing a child process.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CaptureMode {
    Separate,
    MergeStderrIntoStdout,
}

/// The operating-system source installed as the child's standard input.
#[derive(Debug)]
pub(super) enum StandardInputSource {
    EndOfFile,
    File(PathBuf),
}

/// One name/value binding installed in a spawned child's environment.
///
/// The child otherwise inherits the harness process's environment. An override
/// with an inherited name replaces that value only for this child process.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ChildEnvironmentOverride {
    name: OsString,
    value: OsString,
}

impl ChildEnvironmentOverride {
    /// Creates one child-local environment override without changing global state.
    pub(super) fn new(name: impl Into<OsString>, value: impl Into<OsString>) -> Self {
        Self {
            name: name.into(),
            value: value.into(),
        }
    }
}

/// A fully substituted operating-system process request.
///
/// `environment_overrides` contains only child-local name/value bindings. All
/// other environment entries remain inherited when [`run`] spawns the producer.
pub(super) struct ProcessRequest {
    pub(super) program: OsString,
    pub(super) arguments: Vec<OsString>,
    pub(super) working_directory: PathBuf,
    pub(super) environment_overrides: Vec<ChildEnvironmentOverride>,
    pub(super) standard_input: StandardInputSource,
    pub(super) capture: CaptureMode,
    pub(super) capture_stem: PathBuf,
    pub(super) timeout: Duration,
}

/// The classified outcome and physically accurate captured streams.
#[derive(Debug)]
pub(super) struct ProcessObservation {
    pub(super) termination: ObservedTermination,
    pub(super) output: CapturedOutput,
}

/// Captured bytes whose shape records whether stderr was merged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CapturedOutput {
    Separate { stdout: Vec<u8>, stderr: Vec<u8> },
    Merged { stdout_and_stderr: Vec<u8> },
}

/// Mutually exclusive ways a fixture process can stop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ObservedTermination {
    ExitCode(i32),
    Aborted,
    Signaled(i32),
    Abnormal,
    TimedOut(Duration),
}

impl fmt::Display for ObservedTermination {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ExitCode(code) => write!(formatter, "normal exit {code}"),
            Self::Aborted => formatter.write_str("process abort"),
            Self::Signaled(signal) => write!(formatter, "termination by signal {signal}"),
            Self::Abnormal => formatter.write_str("abnormal termination without an exit code"),
            Self::TimedOut(limit) => write!(formatter, "timeout after {} ms", limit.as_millis()),
        }
    }
}

/// Runs one producer and applies group-wide cleanup if it times out.
///
/// The producer is always reaped. Its process group supplies the ownership
/// boundary for forced cleanup, but a normally exiting producer is responsible
/// for completing any children it intentionally started.
pub(super) fn run(request: ProcessRequest) -> Result<ProcessObservation, ProcessFailure> {
    let standard_input = match &request.standard_input {
        StandardInputSource::EndOfFile => None,
        StandardInputSource::File(path) => Some(open_standard_input(path)?),
    };
    let stdout_path = request.capture_stem.with_extension("stdout");
    let stderr_path = request.capture_stem.with_extension("stderr");
    let stdout = open_capture(&stdout_path)?;
    let stderr = match request.capture {
        CaptureMode::Separate => Some(open_capture(&stderr_path)?),
        CaptureMode::MergeStderrIntoStdout => None,
    };

    let mut command = Command::new(&request.program);
    command
        .args(&request.arguments)
        .current_dir(&request.working_directory)
        .envs(
            request
                .environment_overrides
                .iter()
                .map(|environment| (&environment.name, &environment.value)),
        )
        .stdout(Stdio::from(clone_capture(&stdout, &stdout_path)?));

    match standard_input {
        Some(standard_input) => {
            command.stdin(Stdio::from(standard_input));
        }
        None => {
            command.stdin(Stdio::null());
        }
    }

    match stderr.as_ref() {
        Some(stderr) => {
            command.stderr(Stdio::from(clone_capture(stderr, &stderr_path)?));
        }
        None => {
            // `try_clone` duplicates the file descriptor and therefore shares
            // its cursor. Writes from both streams retain the kernel-observed
            // order in the one merged capture.
            command.stderr(Stdio::from(clone_capture(&stdout, &stdout_path)?));
        }
    }

    let child = command
        .group_spawn()
        .map_err(|source| ProcessFailure::Spawn {
            program: request.program,
            source,
        })?;
    let mut child = RunningProcessGroup::new(child);
    let termination = child
        .wait_until(request.timeout)
        .map_err(|source| ProcessFailure::Monitor { source })?;

    // Close the harness-owned handles before reading. File-backed capture does
    // not depend on receiving pipe EOF from any descendants of the producer.
    drop(stdout);
    drop(stderr);
    let stdout = read_capture(&stdout_path)?;
    let output = match request.capture {
        CaptureMode::Separate => CapturedOutput::Separate {
            stdout,
            stderr: read_capture(&stderr_path)?,
        },
        CaptureMode::MergeStderrIntoStdout => CapturedOutput::Merged {
            stdout_and_stderr: stdout,
        },
    };

    Ok(ProcessObservation {
        termination,
        output,
    })
}

/// Operational failures remain separate from a producer's observed exit.
///
/// In particular, a missing executable is a spawn failure and can never be
/// mistaken for the status expected by a fixture directive.
#[derive(Debug)]
pub(super) enum ProcessFailure {
    OpenInput {
        path: PathBuf,
        source: io::Error,
    },
    PrepareCapture {
        path: PathBuf,
        source: io::Error,
    },
    Spawn {
        program: OsString,
        source: io::Error,
    },
    Monitor {
        source: io::Error,
    },
    ReadCapture {
        path: PathBuf,
        source: io::Error,
    },
}

impl fmt::Display for ProcessFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OpenInput { path, source } => {
                write!(
                    formatter,
                    "failed to open fixture input {}: {source}",
                    path.display()
                )
            }
            Self::PrepareCapture { path, source } => {
                write!(
                    formatter,
                    "failed to prepare capture {}: {source}",
                    path.display()
                )
            }
            Self::Spawn { program, source } => {
                write!(formatter, "failed to spawn producer {program:?}: {source}")
            }
            Self::Monitor { source } => {
                write!(formatter, "failed while monitoring process group: {source}")
            }
            Self::ReadCapture { path, source } => {
                write!(
                    formatter,
                    "failed to read capture {}: {source}",
                    path.display()
                )
            }
        }
    }
}

impl Error for ProcessFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::OpenInput { source, .. }
            | Self::PrepareCapture { source, .. }
            | Self::Spawn { source, .. }
            | Self::Monitor { source }
            | Self::ReadCapture { source, .. } => Some(source),
        }
    }
}

fn open_standard_input(path: &Path) -> Result<File, ProcessFailure> {
    File::open(path).map_err(|source| ProcessFailure::OpenInput {
        path: path.to_path_buf(),
        source,
    })
}

fn open_capture(path: &Path) -> Result<File, ProcessFailure> {
    File::create(path).map_err(|source| ProcessFailure::PrepareCapture {
        path: path.to_path_buf(),
        source,
    })
}

fn clone_capture(file: &File, path: &Path) -> Result<File, ProcessFailure> {
    file.try_clone()
        .map_err(|source| ProcessFailure::PrepareCapture {
            path: path.to_path_buf(),
            source,
        })
}

fn read_capture(path: &Path) -> Result<Vec<u8>, ProcessFailure> {
    fs::read(path).map_err(|source| ProcessFailure::ReadCapture {
        path: path.to_path_buf(),
        source,
    })
}

/// Reaps the producer and kills its process group on an unfinished error path.
struct RunningProcessGroup {
    child: GroupChild,
    reaped: bool,
}

impl RunningProcessGroup {
    fn new(child: GroupChild) -> Self {
        Self {
            child,
            reaped: false,
        }
    }

    fn wait_until(&mut self, timeout: Duration) -> io::Result<ObservedTermination> {
        let deadline = Instant::now() + timeout;

        loop {
            if let Some(status) = self.child.try_wait()? {
                self.reaped = true;
                return Ok(classify_exit(status));
            }

            let now = Instant::now();
            if now >= deadline {
                match self.child.kill() {
                    Ok(()) => {
                        self.child.wait()?;
                        self.reaped = true;
                        return Ok(ObservedTermination::TimedOut(timeout));
                    }
                    Err(kill_error) => {
                        // The group can exit between `try_wait` and `kill`.
                        // Preserve that real outcome instead of misreporting a
                        // timeout-cleanup error caused by the benign race.
                        if let Some(status) = self.child.try_wait()? {
                            self.reaped = true;
                            return Ok(classify_exit(status));
                        }
                        return Err(kill_error);
                    }
                }
            }

            thread::sleep(POLL_INTERVAL.min(deadline.saturating_duration_since(now)));
        }
    }
}

impl Drop for RunningProcessGroup {
    fn drop(&mut self) {
        if !self.reaped {
            let _ = self.child.kill();
            let _ = self.child.wait();
            self.reaped = true;
        }
    }
}

fn classify_exit(status: ExitStatus) -> ObservedTermination {
    if let Some(code) = status.code() {
        return ObservedTermination::ExitCode(code);
    }

    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;

        if let Some(signal) = status.signal() {
            if signal == command_group::Signal::SIGABRT as i32 {
                return ObservedTermination::Aborted;
            }
            return ObservedTermination::Signaled(signal);
        }
    }

    ObservedTermination::Abnormal
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    #[test]
    fn captures_output_larger_than_a_pipe_without_deadlock() {
        let output = run_shell("head -c 131072 /dev/zero", Duration::from_secs(2), 0)
            .expect("large-output process should complete");

        assert_eq!(output.termination, ObservedTermination::ExitCode(0));
        assert!(matches!(
            output.output,
            CapturedOutput::Separate { ref stdout, ref stderr }
                if stdout.len() == 131_072 && stderr.is_empty()
        ));
    }

    #[test]
    fn reports_exact_normal_exit_status() {
        let output =
            run_shell("exit 7", Duration::from_secs(2), 1).expect("status process should complete");

        assert_eq!(output.termination, ObservedTermination::ExitCode(7));
    }

    #[test]
    fn child_environment_override_is_observed_without_mutating_the_parent() {
        const NAME: &str = "LACE_PROCESS_TEST_CHILD_OVERRIDE";
        const PRIMARY_CHILD_VALUE: &str = "child-only-value";
        const ALTERNATE_CHILD_VALUE: &str = "alternate-child-only-value";

        let parent_value = std::env::var_os(NAME);
        let child_value =
            if parent_value.as_deref() == Some(std::ffi::OsStr::new(PRIMARY_CHILD_VALUE)) {
                ALTERNATE_CHILD_VALUE
            } else {
                PRIMARY_CHILD_VALUE
            };
        let sandbox = TempDir::new().expect("environment sandbox");
        let output = run(ProcessRequest {
            program: OsString::from("sh"),
            arguments: vec![
                OsString::from("-c"),
                OsString::from(format!("printf '%s' \"${NAME}\"")),
            ],
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: vec![ChildEnvironmentOverride::new(NAME, child_value)],
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join("environment-capture"),
            timeout: Duration::from_secs(2),
        })
        .expect("child should observe its explicit environment override");

        assert_eq!(output.termination, ObservedTermination::ExitCode(0));
        assert_eq!(
            output.output,
            CapturedOutput::Separate {
                stdout: child_value.as_bytes().to_vec(),
                stderr: Vec::new(),
            }
        );
        assert_eq!(std::env::var_os(NAME), parent_value);
    }

    #[test]
    fn file_backed_input_preserves_exact_bytes_and_default_input_is_closed() {
        let sandbox = TempDir::new().expect("input sandbox");
        let input_path = sandbox.path().join("input");
        let input = b"first line\nsecond line\0";
        fs::write(&input_path, input).expect("write input");

        let supplied = run(ProcessRequest {
            program: OsString::from("cat"),
            arguments: Vec::new(),
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::File(input_path),
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join("supplied-input"),
            timeout: Duration::from_secs(2),
        })
        .expect("cat should consume supplied input");
        assert_eq!(supplied.termination, ObservedTermination::ExitCode(0));
        assert_eq!(
            supplied.output,
            CapturedOutput::Separate {
                stdout: input.to_vec(),
                stderr: Vec::new(),
            }
        );

        let closed = run(ProcessRequest {
            program: OsString::from("cat"),
            arguments: Vec::new(),
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join("closed-input"),
            timeout: Duration::from_secs(2),
        })
        .expect("cat should receive immediate EOF by default");
        assert_eq!(closed.termination, ObservedTermination::ExitCode(0));
        assert_eq!(
            closed.output,
            CapturedOutput::Separate {
                stdout: Vec::new(),
                stderr: Vec::new(),
            }
        );
    }

    #[test]
    fn merged_routing_places_both_streams_in_one_physical_capture() {
        let sandbox = TempDir::new().expect("capture sandbox");
        let output = run(ProcessRequest {
            program: OsString::from("sh"),
            arguments: vec![
                OsString::from("-c"),
                OsString::from("printf out; printf err >&2"),
            ],
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::MergeStderrIntoStdout,
            capture_stem: sandbox.path().join("merged-capture"),
            timeout: Duration::from_secs(2),
        })
        .expect("merged-stream process should complete");

        assert_eq!(output.termination, ObservedTermination::ExitCode(0));
        assert_eq!(
            output.output,
            CapturedOutput::Merged {
                stdout_and_stderr: b"outerr".to_vec(),
            }
        );
    }

    #[test]
    fn separate_routing_preserves_each_standard_output_stream() {
        let sandbox = TempDir::new().expect("separate-stream sandbox");
        let output = run(ProcessRequest {
            program: OsString::from("sh"),
            arguments: vec![
                OsString::from("-c"),
                OsString::from("printf out; printf err >&2"),
            ],
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join("separate-capture"),
            timeout: Duration::from_secs(2),
        })
        .expect("separated-stream process should complete");

        assert_eq!(output.termination, ObservedTermination::ExitCode(0));
        assert_eq!(
            output.output,
            CapturedOutput::Separate {
                stdout: b"out".to_vec(),
                stderr: b"err".to_vec(),
            }
        );
    }

    #[test]
    fn classifies_a_missing_producer_as_a_spawn_failure() {
        let sandbox = TempDir::new().expect("capture sandbox");
        let failure = run(ProcessRequest {
            program: OsString::from("/path/that/cannot/exist/lace-fixture-producer"),
            arguments: Vec::new(),
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join("spawn-failure-capture"),
            timeout: Duration::from_secs(2),
        })
        .expect_err("missing producer must fail before status matching");

        assert!(matches!(failure, ProcessFailure::Spawn { .. }));
        assert!(failure.to_string().contains("failed to spawn producer"));
    }

    #[test]
    fn returns_promptly_after_a_timeout() {
        let started = Instant::now();
        let output = run_shell("sleep 60 & wait", Duration::from_millis(50), 2)
            .expect("timed-out process should be cleaned up");

        assert_eq!(
            output.termination,
            ObservedTermination::TimedOut(Duration::from_millis(50))
        );
        assert!(started.elapsed() < Duration::from_secs(2));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn timeout_kills_a_spawned_descendant_not_only_the_group_leader() {
        let sandbox = TempDir::new().expect("timeout sandbox");
        let pid_path = sandbox.path().join("descendant.pid");
        let output = run(ProcessRequest {
            program: OsString::from("sh"),
            arguments: vec![
                OsString::from("-c"),
                OsString::from("sleep 60 & child=$!; printf '%s\\n' \"$child\" > \"$1\"; wait"),
                OsString::from("fixture-timeout-parent"),
                pid_path.as_os_str().to_owned(),
            ],
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join("descendant-capture"),
            timeout: Duration::from_millis(250),
        })
        .expect("timed-out process should be cleaned up");
        assert_eq!(
            output.termination,
            ObservedTermination::TimedOut(Duration::from_millis(250))
        );

        let pid = fs::read_to_string(&pid_path)
            .expect("parent should record its spawned descendant before the timeout");
        let descendant = DescendantGuard::new(pid.trim());
        let deadline = Instant::now() + Duration::from_secs(2);
        while descendant.is_alive() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }

        assert!(
            !descendant.is_alive(),
            "timed-out descendant {} remained alive",
            descendant.pid
        );
    }

    #[cfg(unix)]
    #[test]
    fn distinguishes_abort_and_other_signals() {
        let aborted = run_shell("kill -ABRT $$", Duration::from_secs(2), 3)
            .expect("abort process should complete");
        let terminated = run_shell("kill -TERM $$", Duration::from_secs(2), 4)
            .expect("signal process should complete");

        assert_eq!(aborted.termination, ObservedTermination::Aborted);
        assert!(matches!(
            terminated.termination,
            ObservedTermination::Signaled(_)
        ));
    }

    fn run_shell(
        script: &str,
        timeout: Duration,
        index: usize,
    ) -> Result<ProcessObservation, ProcessFailure> {
        let sandbox = TempDir::new().expect("shell-test sandbox");
        run(ProcessRequest {
            program: OsString::from("sh"),
            arguments: vec![OsString::from("-c"), OsString::from(script)],
            working_directory: sandbox.path().to_path_buf(),
            environment_overrides: Vec::new(),
            standard_input: StandardInputSource::EndOfFile,
            capture: CaptureMode::Separate,
            capture_stem: sandbox.path().join(format!("capture-{index}")),
            timeout,
        })
    }

    /// Prevents this regression test from leaking the process it is trying to
    /// detect if process-group cleanup ever regresses.
    #[cfg(target_os = "linux")]
    struct DescendantGuard {
        pid: String,
        proc_path: PathBuf,
    }

    #[cfg(target_os = "linux")]
    impl DescendantGuard {
        fn new(pid: &str) -> Self {
            Self {
                pid: pid.to_string(),
                proc_path: PathBuf::from("/proc").join(pid),
            }
        }

        fn is_alive(&self) -> bool {
            self.proc_path.exists()
        }
    }

    #[cfg(target_os = "linux")]
    impl Drop for DescendantGuard {
        fn drop(&mut self) {
            if self.is_alive() {
                let _ = Command::new("kill").args(["-KILL", &self.pid]).status();
            }
        }
    }
}
