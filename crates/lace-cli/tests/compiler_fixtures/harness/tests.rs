//! Behavioral boundary tests for the compiler-fixture harness.
//!
//! A fixture is both a small declarative language and a process-orchestration
//! request. Regressions in either half can silently weaken end-to-end compiler
//! evidence: a permissive parser may ignore an assertion, while an incorrect
//! runner may merge streams, inherit interactive input, or accept the wrong
//! termination. These tests therefore exercise the boundary from three angles.
//! Grammar tests prove that source directives form one unambiguous contract;
//! orchestration tests execute representative contracts through a sandbox; and
//! failure-evidence tests require distinct, actionable reports for distinct
//! observed outcomes. Low-level process mechanics remain tested beside their
//! implementation in `process.rs`.

use super::*;

// Contract grammar and ownership.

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
fn attaches_exact_stream_contracts_to_one_preceding_run() {
    let source = r#"
// RUN: /bin/cat
// STDIN: "input\n"
// STDOUT: "input\n"
// STDERR: ""
// RUN: /bin/true
// STDOUT: ""
// STDERR: ""
"#;
    let fixture = Fixture::parse(source).expect("stream contracts should parse");

    assert_eq!(
        fixture.directives[0].streams.standard_input.as_deref(),
        Some(b"input\n".as_slice())
    );
    assert_eq!(
        fixture.directives[0].streams.standard_output.as_deref(),
        Some(b"input\n".as_slice())
    );
    assert_eq!(
        fixture.directives[0].streams.standard_error.as_deref(),
        Some(b"".as_slice())
    );
    assert!(fixture.directives[1].streams.standard_input.is_none());
    assert_eq!(
        fixture.directives[1].streams.standard_output.as_deref(),
        Some(b"".as_slice())
    );
    assert_eq!(
        fixture.directives[1].streams.standard_error.as_deref(),
        Some(b"".as_slice())
    );
}

// End-to-end contract orchestration.

#[test]
fn executes_one_file_backed_input_and_exact_separated_output_contract() {
    let source = r#"
// RUN: cat
// STDIN: "fixture input\n"
// STDOUT: "fixture input\n"
// STDERR: ""
"#;
    let fixture = Fixture::parse(source).expect("stream fixture should parse");
    let fixture_path = Path::new("exact-streams.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("stream sandbox");
    let result = fixture.execute(
        Path::new("."),
        fixture_path,
        source,
        &sandbox,
        Duration::from_secs(2),
    );

    sandbox
        .finish(result)
        .expect("stream fixture should execute and clean up");
}

// Contract rejection and profile authorization.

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
        let error = Fixture::parse(source).expect_err("fixture should be rejected");
        assert!(
            error.contains(expected),
            "`{source}` produced `{error}`, expected `{expected}`"
        );
    }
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

// Sandbox lifecycle and failure evidence.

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
    let directive = RunDirective::parse(4, "not %{lace} compile %s --emit hir | %{filecheck} %s")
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
fn exact_stream_mismatches_name_the_run_and_both_values() {
    let mut directive = RunDirective::parse(8, "/bin/true").expect("run directive");
    directive
        .set_stream_contract(9, StreamKind::Output, "\"expected\\n\"")
        .expect("stdout contract");
    directive
        .set_stream_contract(10, StreamKind::Error, "\"\"")
        .expect("stderr contract");

    let error = directive
        .verify_exact_streams(
            "/bin/true",
            &CapturedProcess {
                termination: ObservedTermination::ExitCode(0),
                stdout: b"observed\n".to_vec(),
                stderr: Vec::new(),
            },
        )
        .expect_err("different stdout should fail");

    assert!(error.contains("RUN at source line 8 failed"));
    assert!(error.contains("standard output mismatch"));
    assert!(error.contains("expected: \"expected\\n\""));
    assert!(error.contains("observed: \"observed\\n\""));
}

#[test]
fn runtime_trap_accepts_only_abort_or_signal_termination() {
    let directive = RunDirective::parse(3, "trap -- %{artifact}").expect("runtime trap directive");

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
