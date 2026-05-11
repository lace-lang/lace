use assert_cmd::Command;
use predicates::prelude::*;

fn lace() -> Command {
    Command::cargo_bin("lace").expect("lace binary should be built")
}

#[test]
fn no_arguments_preserves_version_output() {
    lace()
        .assert()
        .success()
        .stdout(format!("{}\n", lace_cli::version_line()));
}

#[test]
fn version_flag_prints_generated_version() {
    lace()
        .arg("--version")
        .assert()
        .success()
        .stdout(format!("{}\n", lace_cli::version_line()));
}

#[test]
fn top_level_help_lists_compile_command() {
    lace().arg("--help").assert().success().stdout(
        predicate::str::contains("Command-line frontend for the Lace programming system.")
            .and(predicate::str::contains("compile"))
            .and(predicate::str::contains("--version")),
    );
}

#[test]
fn compile_help_lists_initial_options() {
    lace()
        .args(["compile", "--help"])
        .assert()
        .success()
        .stdout(
            predicate::str::contains("Compile a Lace package or source file")
                .and(predicate::str::contains("--emit <KIND>"))
                .and(predicate::str::contains("--output <PATH>"))
                .and(predicate::str::contains("--diagnostic-format <FORMAT>")),
        );
}

#[test]
fn invalid_emit_kind_is_rejected() {
    lace()
        .args(["compile", "input.lace", "--emit", "bytecode"])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("invalid value")
                .and(predicate::str::contains("bytecode"))
                .and(predicate::str::contains("llvm-ir")),
        );
}

#[test]
fn invalid_diagnostic_format_is_rejected() {
    lace()
        .args(["compile", "input.lace", "--diagnostic-format", "xml"])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("invalid value")
                .and(predicate::str::contains("xml"))
                .and(predicate::str::contains("human"))
                .and(predicate::str::contains("json")),
        );
}
