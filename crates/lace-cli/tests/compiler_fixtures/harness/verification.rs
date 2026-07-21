//! Pure comparison of fixture expectations with process observations.
//!
//! The contract module must not depend on operating-system observations, and
//! the process module must not know that exit 1 can mean Lace source rejection
//! or that a signal can satisfy an expected runtime trap. This module is the
//! narrow semantic adapter between them. It returns structured mismatches that
//! retain the complete expected and observed evidence; the parent harness adds
//! source-line and materialized-command context.

use super::{
    contract::{ExactSeparatedOutput, ExpectedTermination},
    process::{CapturedOutput, ObservedTermination, ProcessObservation},
};
use std::fmt;

/// A portable expectation that did not match one process observation.
#[derive(Debug)]
pub(super) enum ExpectationMismatch {
    Termination {
        expected: ExpectedTermination,
        observed: ObservedTermination,
        output: CapturedOutput,
    },
    ExactStream {
        stream: OutputStream,
        expected: Vec<u8>,
        observed: Vec<u8>,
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
                let expected_text = display_expected_termination(*expected);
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

/// Accepts only the observation class authorized by the fixture contract.
pub(super) fn verify_termination(
    expected: ExpectedTermination,
    observation: &ProcessObservation,
) -> Result<(), ExpectationMismatch> {
    let matches = match (expected, observation.termination) {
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

    Err(ExpectationMismatch::Termination {
        expected,
        observed: observation.termination,
        output: observation.output.clone(),
    })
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

fn display_expected_termination(expected: ExpectedTermination) -> String {
    match expected {
        ExpectedTermination::ExitCode(code) => format!("normal exit {code}"),
        ExpectedTermination::SourceRejection => {
            "Lace source rejection with normal exit 1".to_string()
        }
        ExpectedTermination::RuntimeTrap => "runtime trap by abort or signal".to_string(),
    }
}

fn display_observed_termination(
    expected: ExpectedTermination,
    observed: ObservedTermination,
) -> String {
    if expected == ExpectedTermination::SourceRejection
        && observed == ObservedTermination::ExitCode(101)
    {
        "compiler panic (exit 101)".to_string()
    } else {
        observed.to_string()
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

        let error = verify_termination(ExpectedTermination::SourceRejection, &observation)
            .expect_err("panic must not satisfy source rejection");
        assert!(error.to_string().contains("compiler panic (exit 101)"));
    }

    #[test]
    fn exact_status_one_remains_an_intentional_program_result() {
        let observation = separate_observation(ObservedTermination::ExitCode(1), b"", b"");

        verify_termination(ExpectedTermination::ExitCode(1), &observation)
            .expect("program status one is not inherently source rejection");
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
            verify_termination(
                ExpectedTermination::RuntimeTrap,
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
            let error = verify_termination(
                ExpectedTermination::RuntimeTrap,
                &separate_observation(termination, b"", b""),
            )
            .expect_err("non-trap outcomes must retain distinct classifications");
            assert!(error
                .to_string()
                .contains("expected runtime trap by abort or signal"));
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
