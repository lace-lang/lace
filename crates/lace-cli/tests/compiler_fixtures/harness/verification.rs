//! Pure comparison of fixture expectations with process observations.
//!
//! The contract module must not depend on operating-system observations, and
//! the process module must not know that exit 1 can mean Lace source rejection
//! or that a signal can satisfy an expected runtime trap. This module is the
//! narrow semantic adapter between them. It returns structured mismatches that
//! retain the complete expected and observed evidence; the parent harness adds
//! source-line and materialized-command context. It also selects and validates
//! the physical FileCheck input promised by the contract, including the
//! one-object JSON diagnostic framing required for stderr checks.

use super::{
    contract::{ExactSeparatedOutput, ExpectedOutcome, FileCheckInput},
    process::{CapturedOutput, ObservedTermination, ProcessObservation},
};
use std::fmt;

/// A portable expectation that did not match one process observation.
#[derive(Debug)]
pub(super) enum ExpectationMismatch {
    Termination {
        expected: ExpectedOutcome,
        observed: ObservedTermination,
        output: CapturedOutput,
    },
    ExactStream {
        stream: OutputStream,
        expected: Vec<u8>,
        observed: Vec<u8>,
    },
    FileCheckCaptureShape {
        expected: FileCheckInput,
        observed: CapturedOutput,
    },
    JsonDiagnosticWroteStandardOutput {
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
    InvalidJsonDiagnostic {
        reason: String,
        stderr: Vec<u8>,
    },
    ExactOutputWasMerged {
        expected_stdout: Vec<u8>,
        expected_stderr: Vec<u8>,
        observed: Vec<u8>,
    },
}

/// One independently asserted process output stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OutputStream {
    StandardOutput,
    StandardError,
}

impl fmt::Display for ExpectationMismatch {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Termination {
                expected,
                observed,
                output,
            } => {
                let expected_text = display_expected_outcome(*expected);
                let observed_text = display_observed_termination(*expected, *observed);
                let (stdout, stderr) = captured_evidence(output);
                write!(
                    formatter,
                    "expected {expected_text}, observed {observed_text}\nstdout:\n{}\nstderr:\n{}",
                    String::from_utf8_lossy(stdout),
                    String::from_utf8_lossy(stderr)
                )
            }
            Self::ExactStream {
                stream,
                expected,
                observed,
            } => write!(
                formatter,
                "{} mismatch\nexpected: {}\nobserved: {}",
                stream.display_name(),
                display_stream_bytes(expected),
                display_stream_bytes(observed)
            ),
            Self::ExactOutputWasMerged {
                expected_stdout,
                expected_stderr,
                observed,
            } => write!(
                formatter,
                "exact output contract requires separate stdout and stderr captures\n\
                 expected stdout: {}\nexpected stderr: {}\n\
                 observed merged bytes: {}",
                display_stream_bytes(expected_stdout),
                display_stream_bytes(expected_stderr),
                display_stream_bytes(observed)
            ),
            Self::FileCheckCaptureShape { expected, observed } => write!(
                formatter,
                "{} requires {}, but orchestration supplied {}",
                expected.display_name(),
                expected.capture_name(),
                captured_output_name(observed)
            ),
            Self::JsonDiagnosticWroteStandardOutput { stdout, stderr } => write!(
                formatter,
                "JSON diagnostic checker requires empty standard output\nstdout: {}\nstderr: {}",
                display_stream_bytes(stdout),
                display_stream_bytes(stderr)
            ),
            Self::InvalidJsonDiagnostic { reason, stderr } => write!(
                formatter,
                "JSON diagnostic checker requires exactly one newline-terminated JSON object: \
                 {reason}\nstderr: {}",
                display_stream_bytes(stderr)
            ),
        }
    }
}

impl OutputStream {
    fn display_name(self) -> &'static str {
        match self {
            Self::StandardOutput => "standard output",
            Self::StandardError => "standard error",
        }
    }
}

impl FileCheckInput {
    fn display_name(self) -> &'static str {
        match self {
            Self::StandardOutput => "stdout FileCheck",
            Self::MergedStandardOutputAndError => "merged-output FileCheck",
            Self::JsonStandardError => "JSON-stderr FileCheck",
        }
    }

    fn capture_name(self) -> &'static str {
        match self {
            Self::StandardOutput | Self::JsonStandardError => "separate output capture",
            Self::MergedStandardOutputAndError => "merged output capture",
        }
    }
}

/// Accepts only the observation class authorized by the fixture contract.
pub(super) fn verify_outcome(
    expected: ExpectedOutcome,
    observation: &ProcessObservation,
) -> Result<(), ExpectationMismatch> {
    let matches = match (expected, observation.termination) {
        (ExpectedOutcome::NormalExit(expected), ObservedTermination::ExitCode(actual)) => {
            i32::from(expected) == actual
        }
        (
            ExpectedOutcome::SourceRejection | ExpectedOutcome::CompilerFailure,
            ObservedTermination::ExitCode(1),
        ) => true,
        (
            ExpectedOutcome::RuntimeTrap,
            ObservedTermination::Aborted | ObservedTermination::Signaled(_),
        ) => true,
        _ => false,
    };

    if matches {
        return Ok(());
    }

    Err(ExpectationMismatch::Termination {
        expected,
        observed: observation.termination,
        output: observation.output.clone(),
    })
}

/// Selects and validates the physical bytes supplied to FileCheck.
///
/// The JSON-stderr form is deliberately stronger than choosing stderr: it
/// proves the compiler wrote nothing to stdout and that stderr is one complete
/// machine-readable failure envelope before textual field checks run.
pub(super) fn select_filecheck_input(
    expected: FileCheckInput,
    output: &CapturedOutput,
) -> Result<(&[u8], &[u8]), ExpectationMismatch> {
    match (expected, output) {
        (FileCheckInput::StandardOutput, CapturedOutput::Separate { stdout, stderr }) => {
            Ok((stdout, stderr))
        }
        (
            FileCheckInput::MergedStandardOutputAndError,
            CapturedOutput::Merged { stdout_and_stderr },
        ) => Ok((stdout_and_stderr, &[])),
        (FileCheckInput::JsonStandardError, CapturedOutput::Separate { stdout, stderr }) => {
            validate_json_diagnostic(stdout, stderr)?;
            Ok((stderr, &[]))
        }
        (_, observed) => Err(ExpectationMismatch::FileCheckCaptureShape {
            expected,
            observed: observed.clone(),
        }),
    }
}

/// Validates the stream and framing invariants of the JSON diagnostic checker.
fn validate_json_diagnostic(stdout: &[u8], stderr: &[u8]) -> Result<(), ExpectationMismatch> {
    if !stdout.is_empty() {
        return Err(ExpectationMismatch::JsonDiagnosticWroteStandardOutput {
            stdout: stdout.to_vec(),
            stderr: stderr.to_vec(),
        });
    }

    let stderr_text = std::str::from_utf8(stderr).map_err(|error| {
        ExpectationMismatch::InvalidJsonDiagnostic {
            reason: format!("stderr is not UTF-8: {error}"),
            stderr: stderr.to_vec(),
        }
    })?;
    let json_text = stderr_text.strip_suffix('\n').ok_or_else(|| {
        ExpectationMismatch::InvalidJsonDiagnostic {
            reason: "stderr does not end in a newline".to_string(),
            stderr: stderr.to_vec(),
        }
    })?;
    if json_text.contains('\n') {
        return Err(ExpectationMismatch::InvalidJsonDiagnostic {
            reason: "stderr contains more than one line".to_string(),
            stderr: stderr.to_vec(),
        });
    }
    let value = serde_json::from_str::<serde_json::Value>(json_text).map_err(|error| {
        ExpectationMismatch::InvalidJsonDiagnostic {
            reason: format!("stderr is not valid JSON: {error}"),
            stderr: stderr.to_vec(),
        }
    })?;
    if !value.is_object() {
        return Err(ExpectationMismatch::InvalidJsonDiagnostic {
            reason: "the JSON value is not an object".to_string(),
            stderr: stderr.to_vec(),
        });
    }

    Ok(())
}

/// Compares both sides of an exhaustive separated-output contract.
pub(super) fn verify_exact_output(
    expected: &ExactSeparatedOutput,
    observation: &ProcessObservation,
) -> Result<(), ExpectationMismatch> {
    let (stdout, stderr) = match &observation.output {
        CapturedOutput::Separate { stdout, stderr } => (stdout, stderr),
        CapturedOutput::Merged { stdout_and_stderr } => {
            return Err(ExpectationMismatch::ExactOutputWasMerged {
                expected_stdout: expected.stdout().to_vec(),
                expected_stderr: expected.stderr().to_vec(),
                observed: stdout_and_stderr.clone(),
            });
        }
    };

    verify_exact_stream(OutputStream::StandardOutput, expected.stdout(), stdout)?;
    verify_exact_stream(OutputStream::StandardError, expected.stderr(), stderr)
}

/// Presents physical captures in the fixture's established two-stream evidence shape.
fn captured_evidence(output: &CapturedOutput) -> (&[u8], &[u8]) {
    match output {
        CapturedOutput::Separate { stdout, stderr } => (stdout, stderr),
        CapturedOutput::Merged { stdout_and_stderr } => (stdout_and_stderr, &[]),
    }
}

fn verify_exact_stream(
    stream: OutputStream,
    expected: &[u8],
    observed: &[u8],
) -> Result<(), ExpectationMismatch> {
    if expected == observed {
        return Ok(());
    }

    Err(ExpectationMismatch::ExactStream {
        stream,
        expected: expected.to_vec(),
        observed: observed.to_vec(),
    })
}

fn display_expected_outcome(expected: ExpectedOutcome) -> String {
    match expected {
        ExpectedOutcome::NormalExit(code) => format!("normal exit {code}"),
        ExpectedOutcome::SourceRejection => "Lace source rejection with normal exit 1".to_string(),
        ExpectedOutcome::CompilerFailure => "Lace compiler failure with normal exit 1".to_string(),
        ExpectedOutcome::RuntimeTrap => "runtime trap by abort or signal".to_string(),
    }
}

fn display_observed_termination(
    expected: ExpectedOutcome,
    observed: ObservedTermination,
) -> String {
    if matches!(
        expected,
        ExpectedOutcome::SourceRejection | ExpectedOutcome::CompilerFailure
    ) && observed == ObservedTermination::ExitCode(101)
    {
        "compiler panic (exit 101)".to_string()
    } else {
        observed.to_string()
    }
}

fn captured_output_name(output: &CapturedOutput) -> &'static str {
    match output {
        CapturedOutput::Separate { .. } => "separate output capture",
        CapturedOutput::Merged { .. } => "merged output capture",
    }
}

fn display_stream_bytes(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok(text) => format!("{text:?}"),
        Err(_) => format!("{bytes:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn compiler_panic_is_not_a_source_rejection() {
        let observation = separate_observation(ObservedTermination::ExitCode(101), b"", b"panic");

        let error = verify_outcome(ExpectedOutcome::SourceRejection, &observation)
            .expect_err("panic must not satisfy source rejection");
        assert!(error.to_string().contains("compiler panic (exit 101)"));
    }

    #[test]
    fn exact_status_one_remains_an_intentional_program_result() {
        let observation = separate_observation(ObservedTermination::ExitCode(1), b"", b"");

        verify_outcome(ExpectedOutcome::NormalExit(1), &observation)
            .expect("program status one is not inherently source rejection");
    }

    #[test]
    fn compiler_failure_accepts_only_normal_status_one() {
        verify_outcome(
            ExpectedOutcome::CompilerFailure,
            &separate_observation(ObservedTermination::ExitCode(1), b"", b"diagnostic"),
        )
        .expect("status one should satisfy compiler failure");

        let error = verify_outcome(
            ExpectedOutcome::CompilerFailure,
            &separate_observation(ObservedTermination::ExitCode(101), b"", b"panic"),
        )
        .expect_err("a compiler panic must not satisfy compiler failure");
        assert!(error.to_string().contains("compiler panic (exit 101)"));
    }

    #[test]
    fn exact_stream_mismatch_retains_the_stream_and_both_values() {
        let expected = ExactSeparatedOutput::new(b"expected\n".to_vec(), Vec::new());
        let observation =
            separate_observation(ObservedTermination::ExitCode(0), b"observed\n", b"");

        let error = verify_exact_output(&expected, &observation)
            .expect_err("different stdout should fail")
            .to_string();
        assert!(error.contains("standard output mismatch"));
        assert!(error.contains("expected: \"expected\\n\""));
        assert!(error.contains("observed: \"observed\\n\""));
    }

    #[test]
    fn runtime_trap_accepts_only_abort_or_signal_termination() {
        for termination in [
            ObservedTermination::Aborted,
            ObservedTermination::Signaled(4),
        ] {
            verify_outcome(
                ExpectedOutcome::RuntimeTrap,
                &separate_observation(termination, b"", b""),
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
            let error = verify_outcome(
                ExpectedOutcome::RuntimeTrap,
                &separate_observation(termination, b"", b""),
            )
            .expect_err("non-trap outcomes must retain distinct classifications");
            assert!(error
                .to_string()
                .contains("expected runtime trap by abort or signal"));
        }
    }

    #[test]
    fn json_stderr_filecheck_requires_empty_stdout_and_one_json_object() {
        let valid = CapturedOutput::Separate {
            stdout: Vec::new(),
            stderr: b"{\"kind\":\"failure\"}\n".to_vec(),
        };
        assert_eq!(
            select_filecheck_input(FileCheckInput::JsonStandardError, &valid)
                .expect("valid JSON stderr should be selected"),
            (b"{\"kind\":\"failure\"}\n".as_slice(), b"".as_slice())
        );

        let stdout_error = select_filecheck_input(
            FileCheckInput::JsonStandardError,
            &CapturedOutput::Separate {
                stdout: b"artifact".to_vec(),
                stderr: b"{}\n".to_vec(),
            },
        )
        .expect_err("JSON diagnostics must leave stdout empty");
        assert!(stdout_error.to_string().contains("empty standard output"));

        for stderr in [b"{}".as_slice(), b"{}\n{}\n".as_slice(), b"[]\n".as_slice()] {
            let error = select_filecheck_input(
                FileCheckInput::JsonStandardError,
                &CapturedOutput::Separate {
                    stdout: Vec::new(),
                    stderr: stderr.to_vec(),
                },
            )
            .expect_err("invalid JSON diagnostic framing should fail");
            assert!(error
                .to_string()
                .contains("exactly one newline-terminated JSON object"));
        }
    }

    fn separate_observation(
        termination: ObservedTermination,
        stdout: &[u8],
        stderr: &[u8],
    ) -> ProcessObservation {
        ProcessObservation {
            termination,
            output: CapturedOutput::Separate {
                stdout: stdout.to_vec(),
                stderr: stderr.to_vec(),
            },
        }
    }
}
