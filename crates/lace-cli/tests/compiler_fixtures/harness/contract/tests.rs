//! Focused grammar and validated-representation tests for fixture contracts.
//!
//! These tests never launch a process. They prove that accepted source becomes
//! one explicit contract and that malformed or ambiguous source is rejected
//! before the orchestration layer can accidentally ignore it.

use super::*;

#[test]
fn parses_success_rejection_exact_status_and_trap_contracts() {
    let source = r#"
// RUN: /bin/true
// RUN: not %{lace} compile %s --emit hir 2>&1 | %{filecheck} %s
// RUN: exit 7 -- %{artifact}
// RUN: trap -- %{artifact}
"#;
    let fixture = FixtureContract::parse(&format!("// PROFILE: {HOSTED_NATIVE_PROFILE}\n{source}"))
        .expect("fixture contract should parse");

    assert_eq!(
        fixture.runs()[0].expected_termination(),
        ExpectedTermination::ExitCode(0)
    );
    assert_eq!(
        fixture.runs()[1].expected_termination(),
        ExpectedTermination::SourceRejection
    );
    assert_eq!(
        fixture.runs()[1].command_io().output(),
        &OutputExpectation::FileCheck {
            routing: OutputRouting::MergeStderrIntoStdout
        }
    );
    assert_eq!(
        fixture.runs()[2].expected_termination(),
        ExpectedTermination::ExitCode(7)
    );
    assert_eq!(
        fixture.runs()[3].expected_termination(),
        ExpectedTermination::RuntimeTrap
    );
}

#[test]
fn publishes_complete_command_io_variants() {
    let source = r#"
// RUN: /bin/cat
// STDIN: "input\n"
// STDOUT: "input\n"
// STDERR: ""
// RUN: /bin/true
"#;
    let fixture = FixtureContract::parse(source).expect("stream contracts should parse");

    assert_eq!(
        fixture.runs()[0].command_io(),
        &CommandIO {
            input: StandardInput::Exact(b"input\n".to_vec()),
            output: OutputExpectation::Exact(ExactSeparatedOutput {
                stdout: b"input\n".to_vec(),
                stderr: Vec::new(),
            }),
        }
    );
    assert_eq!(
        fixture.runs()[0].command(),
        &CommandTemplate {
            program: CommandWord::Literal("/bin/cat".to_string()),
            arguments: Box::new([]),
        }
    );
    assert_eq!(
        fixture.runs()[1].command_io(),
        &CommandIO {
            input: StandardInput::EndOfFile,
            output: OutputExpectation::Unchecked {
                routing: OutputRouting::Separate,
            },
        }
    );
}

#[test]
fn publishes_typed_substitutions_and_preserves_run_origin() {
    let source = "// RUN: tool %s %{tmp} %{artifact} literal\n";
    let fixture = FixtureContract::parse(source).expect("typed command should parse");
    let run = &fixture.runs()[0];

    assert_eq!(run.origin().source_line(), 1);
    assert_eq!(
        run.origin().original(),
        "tool %s %{tmp} %{artifact} literal"
    );
    assert_eq!(
        run.command(),
        &CommandTemplate {
            program: CommandWord::Literal("tool".to_string()),
            arguments: vec![
                CommandWord::Substitution(Substitution::FixtureSource),
                CommandWord::Substitution(Substitution::TemporaryDirectory),
                CommandWord::Substitution(Substitution::Artifact),
                CommandWord::Literal("literal".to_string()),
            ]
            .into_boxed_slice(),
        }
    );
}

#[test]
fn stream_contracts_cross_ordinary_lines_and_decode_exact_utf8_bytes() {
    let source = r#"
// RUN: /bin/true
// An ordinary source comment does not start another command.
let unrelated = true
// STDIN: "\u03bb\u0000"
// STDOUT: "\u03bb"
// STDERR: ""
"#;
    let fixture = FixtureContract::parse(source).expect("stream contract should parse");
    let io = fixture.runs()[0].command_io();

    assert_eq!(io.input(), &StandardInput::Exact("λ\0".as_bytes().to_vec()));
    assert_eq!(
        io.output(),
        &OutputExpectation::Exact(ExactSeparatedOutput {
            stdout: "λ".as_bytes().to_vec(),
            stderr: Vec::new(),
        })
    );
}

#[test]
fn input_is_orthogonal_to_merged_and_unchecked_output_modes() {
    let source = r#"
// RUN: cat 2>&1 | %{filecheck} %s
// STDIN: "input"
// RUN: /bin/true 2>&1
"#;
    let fixture = FixtureContract::parse(source).expect("orthogonal I/O modes should parse");

    assert_eq!(
        fixture.runs()[0].command_io(),
        &CommandIO {
            input: StandardInput::Exact(b"input".to_vec()),
            output: OutputExpectation::FileCheck {
                routing: OutputRouting::MergeStderrIntoStdout,
            },
        }
    );
    assert_eq!(
        fixture.runs()[1].command_io().output(),
        &OutputExpectation::Unchecked {
            routing: OutputRouting::MergeStderrIntoStdout,
        }
    );
}

#[test]
fn rejects_orphan_duplicate_malformed_and_ambiguous_stream_contracts() {
    let cases = [
        (
            "// STDIN: \"input\"\n// RUN: /bin/true",
            "STDIN must follow a RUN",
        ),
        (
            "// RUN: /bin/true\n// STDOUT: \"first\"\n// STDOUT: \"second\"",
            "more than one STDOUT",
        ),
        (
            "// RUN: /bin/true\n// STDERR: not-a-string",
            "not a valid JSON string literal",
        ),
        (
            "// RUN: /bin/true 2>&1\n// STDERR: \"\"",
            "stderr is merged with stdout",
        ),
        (
            "// RUN: /bin/true | %{filecheck} %s\n// STDOUT: \"\"",
            "cannot be combined with the RUN FileCheck suffix",
        ),
        (
            "// RUN: /bin/true\n// STDOUT: \"\"",
            "exact output contract also requires the missing STDERR directive",
        ),
        (
            "// RUN: /bin/true\n// STDERR: \"\"",
            "exact output contract also requires the missing STDOUT directive",
        ),
    ];

    for (source, expected) in cases {
        let error = FixtureContract::parse(source).expect_err("fixture should be rejected");
        assert!(
            error.contains(expected),
            "`{source}` produced `{error}`, expected `{expected}`"
        );
    }
}

#[test]
fn rejects_ambiguous_or_overbroad_run_directives() {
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
        let error = FixtureContract::parse(source).expect_err("fixture should be rejected");
        assert!(
            error.contains(expected),
            "`{source}` produced `{error}`, expected `{expected}`"
        );
    }
}

#[test]
fn requires_an_explicit_profile_for_native_artifacts() {
    let error =
        FixtureContract::parse("// RUN: %{lace} compile %s --emit executable -o %{artifact}\n")
            .expect_err("native fixture should require a profile");
    assert!(error.contains("PROFILE: hosted-native-test"));

    let error = FixtureContract::parse("// RUN: %{artifact}\n")
        .expect_err("executing a fixture artifact should require a profile");
    assert!(error.contains("PROFILE: hosted-native-test"));

    let error =
        FixtureContract::parse("// RUN: %{lace} compile %s --emit=executable -o %{artifact}\n")
            .expect_err("equals-style executable emission should require a profile");
    assert!(error.contains("PROFILE: hosted-native-test"));

    FixtureContract::parse("// PROFILE: hosted-native-test\n// RUN: exit 0 -- %{artifact}\n")
        .expect("hosted profile should authorize an artifact invocation");
    FixtureContract::parse("// PROFILE: hosted-native-test\n// RUN: trap -- %{artifact}\n")
        .expect("hosted profile should authorize a trapping artifact invocation");
}
