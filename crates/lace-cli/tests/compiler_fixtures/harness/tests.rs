//! Cross-module orchestration tests for compiler fixtures.
//!
//! Contract grammar, expectation matching, and operating-system mechanics are
//! tested beside their owning modules. These tests retain only the seams that
//! this parent module owns: typed substitution, shared sandbox lifetime,
//! contract-to-process adaptation, and contextual `RUN`-failure presentation.

use super::*;

#[test]
fn executes_file_backed_input_and_exact_output_through_every_layer() {
    let source = r#"
// RUN: cat
// STDIN: "fixture input\n"
// STDOUT: "fixture input\n"
// STDERR: ""
"#;
    let contract = FixtureContract::parse(source).expect("stream contract should parse");
    let fixture_path = Path::new("exact-streams.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("stream sandbox");
    let result = execute_contract(
        &contract,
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

#[test]
fn filecheck_failure_retains_run_origin_command_and_stderr_evidence() {
    let source = r#"
// RUN: printf actual | %{filecheck} %s
// CHECK: expected
"#;
    let contract = FixtureContract::parse(source).expect("FileCheck contract should parse");
    let fixture_path = Path::new("filecheck-context.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("FileCheck sandbox");
    let error = execute_contract(
        &contract,
        Path::new("."),
        fixture_path,
        source,
        &sandbox,
        Duration::from_secs(2),
    )
    .expect_err("mismatched structural output should fail");

    assert!(error.contains("RUN at source line 2 failed"));
    assert!(error.contains("directive: printf actual | %{filecheck} %s"));
    assert!(error.contains("command: \"printf\" \"actual\""));
    assert!(error.contains("FileCheck failed"));
    assert!(error.contains("stderr:\n"));
    sandbox.finish(Ok(())).expect("FileCheck cleanup");
}

#[test]
fn exact_output_failure_retains_run_origin_command_and_both_values() {
    let source = r#"
// RUN: printf observed
// STDOUT: "expected"
// STDERR: ""
"#;
    let contract = FixtureContract::parse(source).expect("exact output contract should parse");
    let fixture_path = Path::new("exact-output-context.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("exact output sandbox");
    let error = execute_contract(
        &contract,
        Path::new("."),
        fixture_path,
        source,
        &sandbox,
        Duration::from_secs(2),
    )
    .expect_err("mismatched exact output should fail");

    assert!(error.contains("RUN at source line 2 failed"));
    assert!(error.contains("directive: printf observed"));
    assert!(error.contains("command: \"printf\" \"observed\""));
    assert!(error.contains("standard output mismatch"));
    assert!(error.contains("expected: \"expected\""));
    assert!(error.contains("observed: \"observed\""));
    sandbox.finish(Ok(())).expect("exact output cleanup");
}

#[test]
fn process_failure_retains_run_origin_and_materialized_command() {
    let source = "// RUN: /path/that/cannot/exist/lace-fixture-producer\n";
    let contract = FixtureContract::parse(source).expect("process contract should parse");
    let fixture_path = Path::new("process-failure-context.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("process failure sandbox");
    let error = execute_contract(
        &contract,
        Path::new("."),
        fixture_path,
        source,
        &sandbox,
        Duration::from_secs(2),
    )
    .expect_err("missing producer should fail");

    assert!(error.contains("RUN at source line 1 failed"));
    assert!(error.contains("directive: /path/that/cannot/exist/lace-fixture-producer"));
    assert!(error.contains("command: \"/path/that/cannot/exist/lace-fixture-producer\""));
    assert!(error.contains("could not run command: failed to spawn producer"));
    sandbox.finish(Ok(())).expect("process failure cleanup");
}

#[test]
fn materialization_interprets_typed_substitutions_without_reparsing_strings() {
    let source = "// RUN: tool %s %{tmp} %{artifact} literal\n";
    let contract = FixtureContract::parse(source).expect("substitution contract should parse");
    let fixture_path = Path::new("typed-substitutions.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("substitution sandbox");
    let command = materialize_command(&contract.runs()[0], fixture_path, &sandbox);

    assert_eq!(command.program, OsString::from("tool"));
    assert_eq!(command.arguments[0], fixture_path.as_os_str());
    assert_eq!(command.arguments[1], sandbox.path().as_os_str());
    assert_eq!(command.arguments[2], sandbox.artifact_path());
    assert_eq!(command.arguments[3], OsString::from("literal"));
    assert_eq!(
        command.display,
        format!(
            "\"tool\" {:?} {:?} {:?} \"literal\"",
            fixture_path.as_os_str(),
            sandbox.path().as_os_str(),
            sandbox.artifact_path().as_os_str()
        )
    );
    sandbox.finish(Ok(())).expect("substitution cleanup");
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
