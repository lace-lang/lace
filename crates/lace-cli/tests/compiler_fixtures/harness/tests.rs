//! Cross-module orchestration tests for compiler fixtures.
//!
//! Contract grammar, expectation matching, and operating-system mechanics are
//! tested beside their owning modules. These tests retain only the seams that
//! this parent module owns: typed substitution, shared sandbox lifetime,
//! contract-to-process adaptation, and contextual `RUN`-failure presentation.

use super::*;

fn no_fixture_resources() -> FixtureResources {
    FixtureResources::without_native_resources()
}

/// Parses a fixture scenario that requires no hosted compiler facilities.
///
fn parse_minimal_fixture(source: &str) -> FixtureContract {
    FixtureContract::parse(&format!(
        "{source}\n// PROFILE: {}",
        lace_driver::EnvironmentProfile::MinimalHostTest.name()
    ))
    .expect("minimal fixture contract should parse")
}

#[test]
fn executes_file_backed_input_and_exact_output_through_every_layer() {
    let source = r#"
// RUN: cat
// STDIN: "fixture input\n"
// STDOUT: "fixture input\n"
// STDERR: ""
"#;
    let contract = parse_minimal_fixture(source);
    let fixture_path = Path::new("exact-streams.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("stream sandbox");
    let result = execute_contract(
        &contract,
        &no_fixture_resources(),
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
    let contract = parse_minimal_fixture(source);
    let fixture_path = Path::new("filecheck-context.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("FileCheck sandbox");
    let error = execute_contract(
        &contract,
        &no_fixture_resources(),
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
    assert!(error.contains("filecheck-context.lace.stdout"));
    assert!(error.contains("stderr:\n"));
    sandbox.finish(Ok(())).expect("FileCheck cleanup");
}

#[test]
fn json_filecheck_failure_names_standard_error_as_its_checked_input() {
    let source = "// CHECK: expected\n";
    let error = verify_filecheck_output(
        Path::new("json-diagnostic.lace"),
        source,
        contract::FileCheckInput::JsonStandardError,
        b"{\"actual\":true}\n",
    )
    .expect_err("mismatched JSON diagnostic should fail FileCheck");

    assert!(error.contains("json-diagnostic.lace.stderr"));
    assert!(!error.contains("json-diagnostic.lace.stdout"));
}

#[test]
fn exact_output_failure_retains_run_origin_command_and_both_values() {
    let source = r#"
// RUN: printf observed
// STDOUT: "expected"
// STDERR: ""
"#;
    let contract = parse_minimal_fixture(source);
    let fixture_path = Path::new("exact-output-context.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("exact output sandbox");
    let error = execute_contract(
        &contract,
        &no_fixture_resources(),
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
    let contract = parse_minimal_fixture(source);
    let fixture_path = Path::new("process-failure-context.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("process failure sandbox");
    let error = execute_contract(
        &contract,
        &no_fixture_resources(),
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
    let contract = parse_minimal_fixture(source);
    let fixture_path = Path::new("typed-substitutions.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("substitution sandbox");
    let command = materialize_command(
        &contract.runs()[0],
        contract.profile(),
        &no_fixture_resources(),
        fixture_path,
        &sandbox,
    );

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
fn materialization_passes_the_fixture_profile_to_the_public_cli_option() {
    let source = r#"// PROFILE: minimal-host-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir
"#;
    let contract = FixtureContract::parse(source).expect("profile contract should parse");
    let fixture_path = Path::new("profile-substitution.lace");
    let sandbox = FixtureSandbox::create(fixture_path).expect("profile substitution sandbox");
    let command = materialize_command(
        &contract.runs()[0],
        contract.profile(),
        &no_fixture_resources(),
        fixture_path,
        &sandbox,
    );

    assert_eq!(
        command.arguments,
        [
            OsString::from("compile"),
            fixture_path.as_os_str().to_owned(),
            OsString::from("--environment-profile"),
            OsString::from("minimal-host-test"),
            OsString::from("--emit"),
            OsString::from("hir"),
        ]
    );
    sandbox
        .finish(Ok(()))
        .expect("profile substitution cleanup");
}

#[test]
fn native_materialization_preserves_programs_paths_and_input_order() {
    let repository = tempfile::tempdir().expect("native repository sandbox");
    let fixture_path = repository.path().join("native-inputs.lace");
    let c_source = repository.path().join("native-inputs.c");
    fs::write(&c_source, "int marker(void) { return 0; }\n").expect("write C sidecar");
    let source = r#"
// PROFILE: hosted-native-test
// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// RUN: %{c-compiler} %{c-source} %{aux-object} %{aux-object-input} %{missing-aux-object-input}
"#;
    let contract = FixtureContract::parse(source).expect("native contract should parse");
    let resources = FixtureResources::with_c_sidecar("selected-c-compiler", c_source.clone());
    let sandbox = FixtureSandbox::create(&fixture_path).expect("native substitution sandbox");

    let command = materialize_command(
        &contract.runs()[0],
        contract.profile(),
        &resources,
        &fixture_path,
        &sandbox,
    );

    let mut auxiliary_input = OsString::from("object-file=");
    auxiliary_input.push(sandbox.auxiliary_object_path());
    let mut missing_input = OsString::from("object-file=");
    missing_input.push(sandbox.missing_auxiliary_object_path());
    assert_eq!(command.program, OsString::from("selected-c-compiler"));
    assert_eq!(
        command.arguments,
        [
            c_source.into_os_string(),
            sandbox.auxiliary_object_path().into_os_string(),
            auxiliary_input,
            missing_input,
        ]
    );
    assert!(!sandbox.missing_auxiliary_object_path().exists());
    sandbox.finish(Ok(())).expect("native substitution cleanup");
}

#[test]
fn plain_lace_fixture_resolves_its_natural_c_sibling() {
    let repository = tempfile::tempdir().expect("plain sidecar repository sandbox");
    let fixture_path = repository.path().join("native-program.lace");
    let c_source = repository.path().join("native-program.c");
    fs::write(&c_source, "int marker(void) { return 0; }\n").expect("write C sidecar");

    assert_eq!(
        resolve_c_sidecar(&fixture_path).expect("plain Lace sidecar"),
        c_source
    );
}

#[test]
fn literate_lace_fixture_resolves_its_natural_c_sibling() {
    let repository = tempfile::tempdir().expect("literate sidecar repository sandbox");
    let fixture_path = repository.path().join("native-program.lace.md");
    let c_source = repository.path().join("native-program.c");
    fs::write(&c_source, "int marker(void) { return 0; }\n").expect("write C sidecar");

    assert_eq!(
        resolve_c_sidecar(&fixture_path).expect("literate Lace sidecar"),
        c_source
    );
}

#[test]
fn sidecar_validation_precedes_command_execution() {
    let repository = tempfile::tempdir().expect("missing-sidecar repository sandbox");
    let fixture_path = repository.path().join("missing-sidecar.lace");
    let source = r#"// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// RUN: %{c-compiler} -c %{c-source}
// PROFILE: minimal-host-test
"#;
    fs::write(&fixture_path, source).expect("write fixture without C sidecar");

    let error = run_fixture(repository.path(), &fixture_path)
        .expect_err("the missing sidecar must fail before a producer is spawned");

    assert!(error.contains("failed to inspect required C sidecar"));
    assert!(error.contains("missing-sidecar.c"));
    assert!(!error.contains("RUN at source line"));
}

#[test]
fn selected_host_applicability_uses_the_target_models_posix_capability() {
    let expected = lace_target::resolve_target(lace_target::Target::Host)
        .posix_abi()
        .is_some();

    assert_eq!(
        FixtureTargetCapabilities::selected_host().has_posix_abi,
        expected
    );
}

#[test]
fn non_applicable_fixture_is_classified_before_native_resources_or_commands() {
    let repository = tempfile::tempdir().expect("applicability repository sandbox");
    let fixture_path = repository.path().join("posix-only.lace");
    let source = r#"// PROFILE: minimal-host-test
// APPLIES: target-has-posix-abi
// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// RUN: /path/that/cannot/exist %{c-source}
"#;
    fs::write(&fixture_path, source).expect("write applicability fixture");

    let outcome = run_fixture_with_target_capabilities(
        repository.path(),
        &fixture_path,
        FixtureTargetCapabilities {
            has_posix_abi: false,
        },
    )
    .expect("non-applicability should be an ordinary classified outcome");

    assert_eq!(
        outcome,
        FixtureOutcome::NotApplicable(FixtureApplicability::TargetHasPosixAbi)
    );
    assert!(
        !fixture_path.with_extension("c").exists(),
        "the missing sidecar proves resource resolution did not run"
    );
}

#[test]
fn applicable_fixture_retains_hard_resource_failures() {
    let repository = tempfile::tempdir().expect("applicability failure sandbox");
    let fixture_path = repository.path().join("posix-only.lace");
    let source = r#"// PROFILE: minimal-host-test
// APPLIES: target-has-posix-abi
// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// RUN: /bin/true %{c-source}
"#;
    fs::write(&fixture_path, source).expect("write applicable fixture");

    let error = run_fixture_with_target_capabilities(
        repository.path(),
        &fixture_path,
        FixtureTargetCapabilities {
            has_posix_abi: true,
        },
    )
    .expect_err("applicability must not weaken a hard resource contract");

    assert!(error.contains("failed to inspect required C sidecar"));
    assert!(error.contains("posix-only.c"));
}

#[test]
fn unavailable_selected_c_compiler_is_a_contextual_harness_failure() {
    let repository = tempfile::tempdir().expect("missing-tool repository sandbox");
    let fixture_path = repository.path().join("missing-tool.lace");
    let c_source = repository.path().join("missing-tool.c");
    fs::write(&c_source, "int marker(void) { return 0; }\n").expect("write C sidecar");
    let source = r#"// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// RUN: %{c-compiler} -c %{c-source} -o %{aux-object}
// PROFILE: minimal-host-test
"#;
    let contract = FixtureContract::parse(source).expect("missing-tool contract should parse");
    let missing_program = repository.path().join("unavailable-c-compiler");
    let resources = FixtureResources::with_c_sidecar(&missing_program, c_source);
    let sandbox = FixtureSandbox::create(&fixture_path).expect("missing-tool fixture sandbox");

    let error = execute_contract(
        &contract,
        &resources,
        repository.path(),
        &fixture_path,
        source,
        &sandbox,
        Duration::from_secs(2),
    )
    .expect_err("an unavailable required tool must fail rather than skip");

    assert!(error.contains("RUN at source line 3 failed"));
    assert!(error.contains("could not run command: failed to spawn producer"));
    assert!(error.contains("unavailable-c-compiler"));
    sandbox.finish(Ok(())).expect("missing-tool cleanup");
}

#[test]
fn linker_selection_mutates_only_lace_executable_link_requests() {
    let source = r#"// PROFILE: hosted-native-test
// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// LINKER: host-c-compiler
// RUN: %{c-compiler} --version
// RUN: %{lace} --version
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable
"#;
    let contract = FixtureContract::parse(source).expect("linker contract should parse");
    let resources = FixtureResources::with_host_c_compiler("selected-c-compiler");
    let sandbox =
        FixtureSandbox::create(Path::new("linker-scope.lace")).expect("linker-selection sandbox");

    assert!(
        child_environment_overrides(&contract, &contract.runs()[0], &resources, &sandbox,)
            .is_empty()
    );
    assert!(
        child_environment_overrides(&contract, &contract.runs()[1], &resources, &sandbox,)
            .is_empty()
    );
    assert_eq!(
        child_environment_overrides(&contract, &contract.runs()[2], &resources, &sandbox,),
        [ChildEnvironmentOverride::new(
            "LACE_LINKER",
            "selected-c-compiler"
        )]
    );
    sandbox.finish(Ok(())).expect("linker-selection cleanup");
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
