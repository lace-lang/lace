//! Black-box contracts for the public `lace` process boundary.
//!
//! These tests keep successful artifacts separate from failure diagnostics and
//! exercise both the terminal-oriented human format and the versioned JSON wire
//! format. JSON assertions parse field values instead of depending on object
//! key order, while exact source ranges and diagnostic array order remain part
//! of the client contract.

use assert_cmd::Command;
use predicates::prelude::*;
use serde_json::{json, Value};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Output;
use std::time::{SystemTime, UNIX_EPOCH};

/// Stable metadata prefix contributed by the automatically activated Core component.
const CORE_SCALAR_OPERATIONS_LIR: &str = concat!(
    "compiler operations\n",
    "  Core.int32(Core.Byte) -> Int32 [range: Byte -> Int32, outcome: total]\n",
    "  Core.byte(Int32) -> Result<Core.Byte, IntegerConversionError> ",
    "[range: Int32 -> Byte, outcome: checked(Result enum<0> Success case<0>.payload<0> ",
    "Failure case<1>.payload<0>; IntegerConversionError enum<1> ",
    "BelowMinimum case<0> AboveMaximum case<1>)]\n",
);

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
            predicate::str::contains("Compile one or more Lace source files")
                .and(predicate::str::contains("--environment-profile <PROFILE>"))
                .and(predicate::str::contains("minimal-host-test"))
                .and(predicate::str::contains("hosted-native-test"))
                .and(predicate::str::contains("--emit <KIND>"))
                .and(predicate::str::contains("--output <PATH>"))
                .and(predicate::str::contains("--native-input <KIND=VALUE>"))
                .and(predicate::str::contains("--diagnostic-format <FORMAT>")),
        );
}

#[test]
fn compile_requires_an_explicit_environment_profile() {
    lace()
        .args(["compile", "input.lace", "--emit", "hir"])
        .assert()
        .code(2)
        .stdout("")
        .stderr(
            predicate::str::starts_with("error:")
                .and(predicate::str::contains("required"))
                .and(predicate::str::contains("--environment-profile <PROFILE>"))
                .and(predicate::str::contains("\"schema_version\"").not()),
        );
}

#[test]
fn environment_profile_option_requires_its_own_value() {
    lace()
        .args([
            "compile",
            "input.lace",
            "--environment-profile",
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .assert()
        .code(2)
        .stdout("")
        .stderr(
            predicate::str::starts_with("error:")
                .and(predicate::str::contains("--environment-profile <PROFILE>"))
                .and(predicate::str::contains("value is required"))
                .and(predicate::str::contains("\"schema_version\"").not()),
        );
}

#[test]
fn unknown_environment_profile_is_rejected_with_the_complete_vocabulary() {
    lace()
        .args([
            "compile",
            "input.lace",
            "--environment-profile",
            "ambient-host",
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .assert()
        .code(2)
        .stdout("")
        .stderr(
            predicate::str::starts_with("error:")
                .and(predicate::str::contains("invalid value 'ambient-host'"))
                .and(predicate::str::contains("minimal-host-test"))
                .and(predicate::str::contains("hosted-native-test"))
                .and(predicate::str::contains("\"schema_version\"").not()),
        );
}

#[test]
fn minimal_profile_rejects_executable_emission_before_source_loading() {
    let output = lace()
        .args([
            "compile",
            "source-need-not-exist.lace",
            "--environment-profile",
            "minimal-host-test",
            "--emit",
            "executable",
            "-o",
            "program-need-not-exist",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "unsupported", "environment");
    assert_eq!(
        failure["message"],
        "environment profile `minimal-host-test` does not provide required capability `executable-link-provider`"
    );
    assert_eq!(failure["diagnostics"], json!([]));
}

#[test]
fn invalid_emit_kind_is_rejected() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "input.lace",
            "--emit",
            "bytecode",
        ])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("invalid value")
                .and(predicate::str::contains("bytecode"))
                .and(predicate::str::contains("llvm-ir")),
        );
}

#[test]
fn check_emit_kind_is_retired() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "input.lace",
            "--emit",
            "check",
        ])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("invalid value")
                .and(predicate::str::contains("check"))
                .and(predicate::str::contains("hir")),
        );
}

#[test]
fn invalid_diagnostic_format_is_rejected() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "input.lace",
            "--emit",
            "hir",
            "--diagnostic-format",
            "xml",
        ])
        .assert()
        .code(2)
        .stdout("")
        .stderr(
            predicate::str::starts_with("error:")
                .and(predicate::str::contains("invalid value"))
                .and(predicate::str::contains("xml"))
                .and(predicate::str::contains("human"))
                .and(predicate::str::contains("json"))
                .and(predicate::str::contains("\"schema_version\"").not()),
        );
}

#[test]
fn native_inputs_require_executable_emission_at_the_cli_boundary() {
    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "source-need-not-exist.lace",
            "--emit",
            "hir",
            "--native-input",
            "dynamic-library=runtime",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "invocation", "invocation");
    assert_eq!(
        failure["message"],
        "native inputs require emit kind `executable`, but emit kind `hir` was requested"
    );
    assert_eq!(failure["diagnostics"], json!([]));
}

#[test]
fn incomplete_native_input_preserves_the_following_diagnostic_option() {
    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "source-need-not-exist.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--native-input",
            "object-file",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "invocation", "invocation");
    assert_eq!(failure["message"], "native input must use `KIND=VALUE`");
    assert_eq!(failure["diagnostics"], json!([]));
}

#[test]
fn json_diagnostic_format_preserves_successful_hir_stdout() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .assert()
        .code(0)
        .stdout("module\n  function main -> Int32\n    block\n      return\n        integer 0 : Int32\n")
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn json_parse_failure_has_a_stable_v1_envelope() {
    let path = temporary_path("lace");
    fs::write(&path, "return 0\n").unwrap();

    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    assert_eq!(
        parse_json_failure(&output),
        json!({
            "schema_version": 1,
            "kind": "failure",
            "failure_class": "source",
            "domain": "parse",
            "message": format!("failed to parse {}: expected a declaration", path.display()),
            "diagnostics": [{
                "severity": "error",
                "code": null,
                "message": "expected a declaration",
                "primary": {
                    "message": "this token cannot start a declaration",
                    "source": { "name": path.display().to_string() },
                    "range": {
                        "start": { "byte_offset": 0, "line": 1, "byte_column": 1 },
                        "end": { "byte_offset": 6, "line": 1, "byte_column": 7 }
                    }
                },
                "secondary": [],
                "notes": [{ "message": "while parsing a module chunk" }]
            }]
        })
    );

    fs::remove_file(path).unwrap();
}

#[test]
fn json_lexer_failure_preserves_its_source_range() {
    let path = temporary_path("lace");
    fs::write(&path, "\"unfinished\n").unwrap();

    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "source", "lex");
    assert_eq!(
        failure["diagnostics"][0]["message"],
        "unterminated string literal"
    );
    assert_eq!(
        failure["diagnostics"][0]["primary"],
        json!({
            "message": "this string literal is not closed",
            "source": { "name": path.display().to_string() },
            "range": {
                "start": { "byte_offset": 0, "line": 1, "byte_column": 1 },
                "end": { "byte_offset": 11, "line": 1, "byte_column": 12 }
            }
        })
    );

    fs::remove_file(path).unwrap();
}

#[test]
fn json_semantic_failure_preserves_secondary_labels_and_notes() {
    let path = temporary_path("lace");
    fs::write(&path, "alias First = Second\nalias Second = First\n").unwrap();

    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    assert_eq!(
        parse_json_failure(&output),
        json!({
            "schema_version": 1,
            "kind": "failure",
            "failure_class": "source",
            "domain": "semantic",
            "message": format!(
                "failed to check {}: semantic analysis failed: recursive alias definition",
                path.display()
            ),
            "diagnostics": [{
                "severity": "error",
                "code": null,
                "message": "recursive alias definition",
                "primary": {
                    "message": "this alias participates in its own value",
                    "source": { "name": path.display().to_string() },
                    "range": {
                        "start": { "byte_offset": 6, "line": 1, "byte_column": 7 },
                        "end": { "byte_offset": 11, "line": 1, "byte_column": 12 }
                    }
                },
                "secondary": [{
                    "message": "this alias is another member of the cycle",
                    "source": { "name": path.display().to_string() },
                    "range": {
                        "start": { "byte_offset": 27, "line": 2, "byte_column": 7 },
                        "end": { "byte_offset": 33, "line": 2, "byte_column": 13 }
                    }
                }],
                "notes": [{ "message": "alias cycle: First -> Second -> First" }]
            }]
        })
    );

    fs::remove_file(path).unwrap();
}

#[test]
fn parsed_foreign_declarations_reach_checked_hir() {
    let target = lace_target::resolve_target(lace_target::Target::Host);
    if target.c_abi().is_none()
        || !target
            .supported_foreign_calling_conventions()
            .contains(&lace_target::ForeignCallingConvention::C)
    {
        return;
    }

    let path = temporary_path("lace");
    fs::write(
        &path,
        "foreign(\"C\", symbol: \"lace_tick\") unsafe func tick();\n",
    )
    .unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .assert()
        .success()
        .stderr("")
        .stdout(predicate::str::contains(
            "unsafe foreign function tick [c symbol: \"lace_tick\"]() -> Unit",
        ));

    fs::remove_file(path).unwrap();
}

#[test]
fn json_semantic_failure_preserves_diagnostic_array_order() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Number\n{\n    return answer\n}\n").unwrap();

    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    assert_eq!(
        parse_json_failure(&output),
        json!({
            "schema_version": 1,
            "kind": "failure",
            "failure_class": "source",
            "domain": "semantic",
            "message": format!(
                "failed to check {}: semantic analysis failed with 2 diagnostics",
                path.display()
            ),
            "diagnostics": [{
                "severity": "error",
                "code": null,
                "message": "unknown type `Number`",
                "primary": {
                    "message": "this name does not resolve to a type in the current scope",
                    "source": { "name": path.display().to_string() },
                    "range": {
                        "start": { "byte_offset": 15, "line": 1, "byte_column": 16 },
                        "end": { "byte_offset": 21, "line": 1, "byte_column": 22 }
                    }
                },
                "secondary": [],
                "notes": []
            }, {
                "severity": "error",
                "code": null,
                "message": "unknown name `answer`",
                "primary": {
                    "message": "name is not bound in this scope",
                    "source": { "name": path.display().to_string() },
                    "range": {
                        "start": { "byte_offset": 35, "line": 3, "byte_column": 12 },
                        "end": { "byte_offset": 41, "line": 3, "byte_column": 18 }
                    }
                },
                "secondary": [],
                "notes": []
            }]
        })
    );

    fs::remove_file(path).unwrap();
}

#[test]
fn default_human_diagnostic_format_renders_structured_source_evidence() {
    let path = temporary_path("lace");
    fs::write(&path, "return 0\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
        ])
        .assert()
        .code(1)
        .stdout("")
        .stderr(format!(
            "error: expected a declaration\n  --> {}:1:1: this token cannot start a declaration\n  = note: while parsing a module chunk\n",
            path.display()
        ));

    fs::remove_file(path).unwrap();
}

#[test]
fn lir_emission_succeeds_for_unit_values() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Unit\n{\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "lir",
        ])
        .assert()
        .success()
        .stdout(format!(
            "{CORE_SCALAR_OPERATIONS_LIR}module\n  function main -> Unit\n    block block<0>() [entry] [display: entry]\n      %0 = unit : Unit\n      return %0\n",
        ))
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn json_diagnostic_format_preserves_successful_unit_llvm_ir_stdout() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Unit\n{\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "llvm-ir",
            "--diagnostic-format",
            "json",
        ])
        .assert()
        .success()
        .stdout(
            predicate::str::contains("define void @lace_fn_")
                .and(predicate::str::contains("ret void"))
                .and(predicate::str::contains("zeroinitializer").not()),
        )
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn json_monomorphization_failure_remains_an_unsupported_failure() {
    let path = temporary_path("lace");
    fs::write(
        &path,
        "func consume(callback: Func (Int32) -> Int32) -> Unit {}\n",
    )
    .unwrap();

    let output = lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "llvm-ir",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "unsupported", "monomorphization");
    assert_eq!(
        failure["message"],
        format!(
            "failed to monomorphize LIR for {}: monomorphization failed: monomorphic LIR does not support first-class function values yet",
            path.display()
        )
    );
    assert_eq!(failure["diagnostics"].as_array().unwrap().len(), 1);
    assert_eq!(
        failure["diagnostics"][0]["message"],
        "monomorphic LIR does not support first-class function values yet"
    );
    assert_eq!(
        failure["diagnostics"][0]["primary"]["message"],
        "this runtime use of a function type requires function-value representation and ABI lowering"
    );

    fs::remove_file(path).unwrap();
}

#[test]
fn json_diagnostic_format_preserves_successful_int_lir_stdout() {
    let path = temporary_path("lace");
    fs::write(&path, "struct Payload { let value: Int }\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "lir",
            "--diagnostic-format",
            "json",
        ])
        .assert()
        .success()
        .stdout(format!(
            "{CORE_SCALAR_OPERATIONS_LIR}module\n  struct Payload\n    let value: Int\n"
        ))
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn json_missing_linker_failure_is_an_environment_failure() {
    let input_path = temporary_path("lace");
    let output_path = temporary_path("executable");
    let missing_linker = temporary_path("missing-linker");
    fs::write(&input_path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    let output = lace()
        .env("LACE_LINKER", &missing_linker)
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            input_path.to_str().unwrap(),
            "--emit",
            "executable",
            "-o",
            output_path.to_str().unwrap(),
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "environment", "link");
    assert!(failure["message"]
        .as_str()
        .unwrap()
        .contains("failed to invoke linker"));
    assert!(failure["message"]
        .as_str()
        .unwrap()
        .contains(&missing_linker.display().to_string()));
    assert_eq!(failure["diagnostics"], json!([]));
    assert_eq!(failure["link"]["reason"], "spawn-failed");
    assert_eq!(failure["link"]["target"], "host");
    assert_eq!(failure["link"]["environment_profile"], "hosted-native-test");
    assert_eq!(
        failure["link"]["executable_link_provider"],
        "hosted-compiler-driver"
    );
    assert_eq!(
        failure["link"]["linker"],
        json!({ "utf8": missing_linker.display().to_string() })
    );
    assert_eq!(failure["link"]["driver_flavor"], "gnu-compatible");
    assert_eq!(
        failure["link"]["output"],
        json!({ "utf8": output_path.display().to_string() })
    );
    let [generated_object] = failure["link"]["native_inputs"]
        .as_array()
        .expect("link inputs should be an array")
        .as_slice()
    else {
        panic!("pure Lace linking should retain exactly its generated object");
    };
    assert_eq!(generated_object["index"], 0);
    assert_eq!(generated_object["layer"], "artifact");
    assert_eq!(generated_object["kind"], "object-file");
    assert_eq!(
        generated_object["path"]["spelling"],
        json!({ "utf8": "input.o" })
    );
    assert_eq!(failure["link"]["spawn_error"]["kind"], "not-found");
    assert!(failure["link"].get("status").is_none());
    assert!(failure["link"].get("stdout").is_none());
    assert!(failure["link"].get("stderr").is_none());
    assert_eq!(failure["link"]["reachable_foreign_symbols"], json!([]));
    assert!(failure["link"]
        .get("identified_unresolved_symbol")
        .is_none());
    assert!(!output_path.exists());

    fs::remove_file(input_path).unwrap();
}

#[test]
fn missing_native_input_has_portable_json_and_human_link_evidence() {
    let sandbox = tempfile::tempdir().expect("missing-native-input sandbox");
    let source_path = sandbox.path().join("main.lace");
    let output_path = sandbox.path().join("program");
    fs::write(&source_path, "func main() -> Int32\n{\n    return 0\n}\n")
        .expect("write Lace source");

    let output = lace()
        .current_dir(sandbox.path())
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "main.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--native-input",
            "object-file=missing-support.o",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "environment", "link");
    assert_eq!(failure["diagnostics"], json!([]));
    assert_eq!(failure["link"]["reason"], "native-input-unavailable");
    assert_eq!(failure["link"]["target"], "host");
    assert_eq!(failure["link"]["environment_profile"], "hosted-native-test");
    assert_eq!(
        failure["link"]["executable_link_provider"],
        "hosted-compiler-driver"
    );
    assert_eq!(failure["link"]["driver_flavor"], "gnu-compatible");
    assert_eq!(failure["link"]["native_inputs"][0]["index"], 0);
    assert_eq!(failure["link"]["native_inputs"][0]["layer"], "artifact");
    assert_eq!(failure["link"]["native_inputs"][1]["index"], 1);
    assert_eq!(failure["link"]["native_inputs"][1]["layer"], "artifact");
    assert_eq!(failure["link"]["native_inputs"][1]["kind"], "object-file");
    assert_eq!(
        failure["link"]["native_inputs"][1]["path"],
        json!({
            "spelling": { "utf8": "missing-support.o" },
            "resolution_base": { "utf8": sandbox.path().display().to_string() },
            "resolved": {
                "utf8": sandbox.path().join("missing-support.o").display().to_string()
            }
        })
    );
    assert_eq!(
        failure["link"]["native_inputs"][1]["availability_error"]["reason"],
        "inspect-failed"
    );
    assert_eq!(
        failure["link"]["native_inputs"][1]["availability_error"]["io_error"]["kind"],
        "not-found"
    );
    assert!(failure["link"].get("status").is_none());
    assert!(failure["link"].get("stdout").is_none());
    assert!(failure["link"].get("stderr").is_none());
    assert_eq!(failure["link"]["reachable_foreign_symbols"], json!([]));

    lace()
        .current_dir(sandbox.path())
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "main.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--native-input",
            "object-file=missing-support.o",
        ])
        .assert()
        .failure()
        .stdout("")
        .stderr(
            predicate::str::contains("link evidence:")
                .and(predicate::str::contains("reason: native-input-unavailable"))
                .and(predicate::str::contains(
                    "environment profile: hosted-native-test",
                ))
                .and(predicate::str::contains(
                    "executable link provider: hosted-compiler-driver",
                ))
                .and(predicate::str::contains("target: host"))
                .and(predicate::str::contains("[1] artifact object-file"))
                .and(predicate::str::contains(
                    "availability: inspect-failed (NotFound:",
                ))
                .and(predicate::str::contains("reachable foreign symbols: []")),
        );
    assert!(!output_path.exists());
}

#[cfg(unix)]
#[test]
fn nonzero_linker_retains_exact_status_and_non_utf8_streams() {
    let sandbox = tempfile::tempdir().expect("failing-linker sandbox");
    let source_path = sandbox.path().join("main.lace");
    let driver_path = sandbox.path().join("failing-cc");
    fs::write(&source_path, "func main() -> Int32\n{\n    return 0\n}\n")
        .expect("write Lace source");
    write_executable_shell_driver(
        &driver_path,
        "#!/bin/sh\nprintf 'out\\377'\nprintf 'err\\376' >&2\nexit 23\n",
    );

    let output = lace()
        .current_dir(sandbox.path())
        .env("LACE_LINKER", &driver_path)
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "main.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "environment", "link");
    assert_eq!(failure["link"]["reason"], "linker-exit");
    assert_eq!(
        failure["link"]["status"],
        json!({
            "kind": "exit-code",
            "exit_code": 23,
            "description": "exit status: 23"
        })
    );
    assert_eq!(
        failure["link"]["stdout"],
        json!({ "bytes": [111, 117, 116, 255] })
    );
    assert_eq!(
        failure["link"]["stderr"],
        json!({ "bytes": [101, 114, 114, 254] })
    );
    assert!(failure["link"].get("spawn_error").is_none());
    let message = failure["message"]
        .as_str()
        .expect("failure message should be text");
    assert!(!message.contains("; stdout:"));
    assert!(!message.contains("; stderr:"));
}

#[cfg(unix)]
#[test]
fn nonzero_linker_retains_captured_empty_streams() {
    let sandbox = tempfile::tempdir().expect("silent-linker sandbox");
    let source_path = sandbox.path().join("main.lace");
    let driver_path = sandbox.path().join("silent-failing-cc");
    fs::write(&source_path, "func main() -> Int32\n{\n    return 0\n}\n")
        .expect("write Lace source");
    write_executable_shell_driver(&driver_path, "#!/bin/sh\nexit 24\n");

    let output = lace()
        .current_dir(sandbox.path())
        .env("LACE_LINKER", &driver_path)
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "main.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .expect("run Lace CLI with JSON diagnostics");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "environment", "link");
    assert_eq!(failure["link"]["reason"], "linker-exit");
    assert_eq!(failure["link"]["status"]["exit_code"], 24);
    assert_eq!(failure["link"]["stdout"], json!({ "utf8": "" }));
    assert_eq!(failure["link"]["stderr"], json!({ "utf8": "" }));

    let human_output = lace()
        .current_dir(sandbox.path())
        .env("LACE_LINKER", &driver_path)
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "main.lace",
            "--emit",
            "executable",
            "-o",
            "program",
        ])
        .output()
        .expect("run Lace CLI with human diagnostics");

    assert_diagnostics_only_failure(&human_output);
    let human_stderr =
        String::from_utf8(human_output.stderr).expect("human diagnostic should be UTF-8");
    assert!(human_stderr.contains("status: exit status: 24"));
    assert!(human_stderr.contains("stderr: b\"\""));
    assert!(human_stderr.contains("stdout: b\"\""));
}

#[cfg(unix)]
fn write_executable_shell_driver(path: &Path, source: &str) {
    fs::write(path, source).expect("write fake compiler driver");
    let mut permissions = fs::metadata(path)
        .expect("fake driver metadata")
        .permissions();
    permissions.set_mode(0o755);
    fs::set_permissions(path, permissions).expect("make fake compiler driver executable");
}

#[test]
fn compile_hir_loads_plain_lace_source() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
        ])
        .assert()
        .success()
        .stdout("module\n  function main -> Int32\n    block\n      return\n        integer 0 : Int32\n")
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_hir_exposes_a_parametrically_checked_generic_body() {
    let path = temporary_path("lace");
    fs::write(&path, "func identity<T>(value: T) -> T { return value }\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
        ])
        .assert()
        .success()
        .stdout(concat!(
            "module\n",
            "  generic identity<T: Type>\n",
            "    function identity(value: T) -> T\n",
            "      block\n",
            "        return\n",
            "          coercion identity : T\n",
            "            parameter value : T\n",
        ))
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_hir_renders_definitionally_equal_generic_arguments_canonically() {
    let path = temporary_path("lace");
    fs::write(
        &path,
        "func value<N: Int32>() -> Int32 { return N }\n\
         func from_sum() -> Int32 { return value<3 + 1>() }\n\
         func from_literal() -> Int32 { return value<4>() }\n",
    )
    .unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
        ])
        .assert()
        .success()
        .stdout(concat!(
            "module\n",
            "  generic value<N: Int32>\n",
            "    function value -> Int32\n",
            "      block\n",
            "        return\n",
            "          coercion identity : Int32\n",
            "            parameter N : Int32\n",
            "  function from_sum -> Int32\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Int32\n",
            "          call value<4> : Int32\n",
            "  function from_literal -> Int32\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Int32\n",
            "          call value<4> : Int32\n",
        ))
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_requires_emit_option() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "input.lace",
        ])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("required").and(predicate::str::contains("--emit <KIND>")),
        );
}

#[test]
fn compile_requires_emit_option_with_output_path() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "input.lace",
            "-o",
            "output.hir",
        ])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("required").and(predicate::str::contains("--emit <KIND>")),
        );
}

#[test]
fn compile_hir_writes_output_path() {
    let input_path = temporary_path("lace");
    let output_path = temporary_path("hir");
    fs::write(&input_path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            input_path.to_str().unwrap(),
            "--emit",
            "hir",
            "-o",
            output_path.to_str().unwrap(),
        ])
        .assert()
        .success()
        .stdout("")
        .stderr("");

    assert_eq!(
        fs::read_to_string(&output_path).unwrap(),
        "module\n  function main -> Int32\n    block\n      return\n        integer 0 : Int32\n"
    );

    fs::remove_file(input_path).unwrap();
    fs::remove_file(output_path).unwrap();
}

// An explicit output path can designate the same file as a source input,
// even when the two argument spellings differ. Exercise path spellings and
// filesystem links through HIR, then exercise the object writer and executable
// linker with the same conflict. Each rejection must preserve the source bytes.
const MAIN_SOURCE: &[u8] = b"func main() -> Int32 { return 0 }\n";

fn compile_command(environment_profile: &str, emit: &str) -> Command {
    let mut command = lace();
    command.args([
        "compile",
        "--environment-profile",
        environment_profile,
        "--emit",
        emit,
    ]);
    command
}

#[test]
fn compile_hir_rejects_output_alias_of_later_input_in_json() {
    let sandbox = tempfile::tempdir().expect("multi-input output alias sandbox");
    let first_path = sandbox.path().join("first.lace");
    let second_path = sandbox.path().join("second.lace");
    let output_path = Path::new("./second.lace");
    let first_source = b"func first() -> Int32 { return 0 }\n";
    let second_source = b"func second() -> Int32 { return 1 }\n";
    fs::write(&first_path, first_source).expect("write first source");
    fs::write(&second_path, second_source).expect("write second source");

    let output = compile_command("minimal-host-test", "hir")
        .current_dir(sandbox.path())
        .arg("first.lace")
        .arg(&second_path)
        .arg("-o")
        .arg(output_path)
        .args(["--diagnostic-format", "json"])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "invocation", "invocation");
    assert_eq!(failure["diagnostics"], json!([]));
    assert!(failure.get("link").is_none());
    let message = failure["message"]
        .as_str()
        .expect("invocation failure message");
    assert_output_alias_message(message, &second_path, output_path);
    assert_eq!(
        fs::read(&first_path).expect("read first source"),
        first_source
    );
    assert_eq!(
        fs::read(&second_path).expect("read second source"),
        second_source
    );
}

#[cfg(unix)]
#[test]
fn compile_hir_reports_alias_despite_earlier_lookup_error() {
    let sandbox = tempfile::tempdir().expect("input lookup error sandbox");
    let cyclic_input = Path::new("cycle.lace");
    let source_path = sandbox.path().join("source.lace");
    let output_path = Path::new("./source.lace");
    std::os::unix::fs::symlink(cyclic_input, sandbox.path().join(cyclic_input))
        .expect("create input symlink loop");
    fs::write(&source_path, MAIN_SOURCE).expect("write source");

    // The loop prevents resolving the first input's identity. The next input
    // still establishes that the requested output would overwrite source.
    let output = compile_command("minimal-host-test", "hir")
        .current_dir(sandbox.path())
        .arg(cyclic_input)
        .arg(&source_path)
        .arg("-o")
        .arg(output_path)
        .output()
        .expect("run Lace CLI");

    assert_human_output_alias_failure(&output, &source_path, output_path);
    assert_eq!(fs::read(&source_path).expect("read source"), MAIN_SOURCE);
}

#[cfg(unix)]
#[test]
fn compile_hir_reports_input_lookup_error_before_writing_output() {
    let sandbox = tempfile::tempdir().expect("unresolved input identity sandbox");
    let cyclic_input = Path::new("cycle.lace");
    let output_path = sandbox.path().join("artifact.hir");
    let original_output = b"existing output\n";
    std::os::unix::fs::symlink(cyclic_input, sandbox.path().join(cyclic_input))
        .expect("create input symlink loop");
    fs::write(&output_path, original_output).expect("write existing output");

    let output = compile_command("minimal-host-test", "hir")
        .current_dir(sandbox.path())
        .arg(cyclic_input)
        .arg("-o")
        .arg(&output_path)
        .args(["--diagnostic-format", "json"])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "environment", "invocation");
    let message = failure["message"].as_str().expect("lookup failure message");
    assert!(
        message.contains("cycle.lace"),
        "missing input path in {message:?}"
    );
    assert_eq!(
        fs::read(&output_path).expect("read existing output"),
        original_output
    );
}

#[cfg(unix)]
#[test]
fn compile_hir_reports_output_lookup_error_before_input_lookup() {
    let sandbox = tempfile::tempdir().expect("output lookup precedence sandbox");
    let input_path = "input-cycle.lace";
    let output_path = "./output-cycle.hir";
    let input_link = sandbox.path().join(input_path);
    let output_link = sandbox.path().join(output_path);
    std::os::unix::fs::symlink(input_path, &input_link).expect("create input symlink loop");
    std::os::unix::fs::symlink(output_path, &output_link).expect("create output symlink loop");

    let output = compile_command("minimal-host-test", "hir")
        .current_dir(sandbox.path())
        .arg(input_path)
        .arg("-o")
        .arg(output_path)
        .args(["--diagnostic-format", "json"])
        .output()
        .expect("run Lace CLI");

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "environment", "invocation");
    let message = failure["message"].as_str().expect("lookup failure message");
    assert!(
        message.contains(output_path),
        "missing output path in {message:?}"
    );
    assert!(
        !message.contains(input_path),
        "unexpected input path in {message:?}"
    );
    assert_eq!(
        fs::read_link(&input_link).expect("read input symlink"),
        Path::new(input_path)
    );
    assert_eq!(
        fs::read_link(&output_link).expect("read output symlink"),
        Path::new(output_path)
    );
}

#[cfg(unix)]
#[test]
fn compile_hir_rejects_output_alias_through_symlink() {
    let sandbox = tempfile::tempdir().expect("symlink output alias sandbox");
    let input_path = Path::new("source.lace");
    let output_path = Path::new("alias.hir");
    let source_file = sandbox.path().join(input_path);
    let output_link = sandbox.path().join(output_path);
    fs::write(&source_file, MAIN_SOURCE).expect("write source");
    std::os::unix::fs::symlink(input_path, &output_link).expect("create output symlink");

    let output = compile_command("minimal-host-test", "hir")
        .current_dir(sandbox.path())
        .arg(input_path)
        .arg("-o")
        .arg(output_path)
        .output()
        .expect("run Lace CLI");

    assert_human_output_alias_failure(&output, input_path, output_path);
    assert_eq!(fs::read(&source_file).expect("read source"), MAIN_SOURCE);
    assert_eq!(
        fs::read_link(&output_link).expect("read output symlink"),
        input_path
    );
}

#[cfg(any(unix, windows))]
#[test]
fn compile_hir_rejects_output_alias_through_hard_link() {
    let sandbox = tempfile::tempdir().expect("hard-link output alias sandbox");
    let input_path = Path::new("source.lace");
    let output_path = Path::new("alias.hir");
    let source_file = sandbox.path().join(input_path);
    let output_link = sandbox.path().join(output_path);
    fs::write(&source_file, MAIN_SOURCE).expect("write source");
    fs::hard_link(&source_file, &output_link).expect("create output hard link");

    let output = compile_command("minimal-host-test", "hir")
        .current_dir(sandbox.path())
        .arg(input_path)
        .arg("--output")
        .arg(output_path)
        .output()
        .expect("run Lace CLI");

    assert_human_output_alias_failure(&output, input_path, output_path);
    assert_eq!(fs::read(&source_file).expect("read source"), MAIN_SOURCE);
    assert_eq!(
        fs::read(&output_link).expect("read output hard link"),
        MAIN_SOURCE
    );
}

#[cfg(unix)]
#[test]
fn compile_hir_accepts_a_shared_null_device_as_input_and_output() {
    let sandbox = tempfile::tempdir().expect("null device alias sandbox");
    let input_path = sandbox.path().join("empty.lace");
    let output_path = Path::new("/dev/null");
    std::os::unix::fs::symlink(output_path, &input_path)
        .expect("name the empty stream as Lace input");

    compile_command("minimal-host-test", "hir")
        .arg(&input_path)
        .arg("-o")
        .arg(output_path)
        .assert()
        .success()
        .stdout("")
        .stderr("");
}

#[cfg(target_os = "linux")]
#[test]
fn compile_hir_rejects_output_alias_through_redirected_stdout() {
    let sandbox = tempfile::tempdir().expect("redirected output alias sandbox");
    let input_path = sandbox.path().join("source.lace");
    let output_path = Path::new("/proc/self/fd/1");
    fs::write(&input_path, MAIN_SOURCE).expect("write source");

    // Redirect the child's descriptor without truncating its target. In the
    // child, resolving the explicit output path still leads to a regular file.
    let redirected_stdout = fs::File::options()
        .write(true)
        .open(&input_path)
        .expect("open source as the child's stdout");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_lace"))
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "--emit",
            "hir",
        ])
        .arg(&input_path)
        .arg("-o")
        .arg(output_path)
        .stdout(redirected_stdout)
        .output()
        .expect("run Lace CLI");

    assert_human_output_alias_failure(&output, &input_path, output_path);
    assert_eq!(fs::read(&input_path).expect("read source"), MAIN_SOURCE);
}

#[test]
fn compile_object_rejects_output_alias() {
    let sandbox = tempfile::tempdir().expect("object output alias sandbox");
    let input_path = sandbox.path().join("main.lace");
    let output_path = Path::new("./main.lace");
    fs::write(&input_path, MAIN_SOURCE).expect("write source");

    let output = compile_command("minimal-host-test", "object")
        .current_dir(sandbox.path())
        .arg(&input_path)
        .arg("-o")
        .arg(output_path)
        .output()
        .expect("run Lace CLI");

    assert_human_output_alias_failure(&output, &input_path, output_path);
    assert_eq!(fs::read(&input_path).expect("read source"), MAIN_SOURCE);
}

#[test]
fn compile_executable_rejects_output_alias() {
    let sandbox = tempfile::tempdir().expect("executable output alias sandbox");
    let input_path = sandbox.path().join("main.lace");
    let output_path = Path::new("./main.lace");
    fs::write(&input_path, MAIN_SOURCE).expect("write source");

    let output = compile_command("hosted-native-test", "executable")
        .current_dir(sandbox.path())
        .arg(&input_path)
        .arg("-o")
        .arg(output_path)
        .output()
        .expect("run Lace CLI");

    assert_human_output_alias_failure(&output, &input_path, output_path);
    assert_eq!(fs::read(&input_path).expect("read source"), MAIN_SOURCE);
}

#[test]
fn compile_hir_replaces_distinct_output_with_identical_initial_bytes() {
    let sandbox = tempfile::tempdir().expect("distinct output sandbox");
    let input_path = sandbox.path().join("source.lace");
    let output_path = sandbox.path().join("artifact.hir");
    fs::write(&input_path, MAIN_SOURCE).expect("write source");
    fs::write(&output_path, MAIN_SOURCE).expect("create distinct file with matching bytes");

    compile_command("minimal-host-test", "hir")
        .arg(&input_path)
        .arg("-o")
        .arg(&output_path)
        .assert()
        .success()
        .stdout("")
        .stderr("");

    assert_eq!(fs::read(&input_path).expect("read source"), MAIN_SOURCE);
    let artifact = fs::read_to_string(&output_path).expect("read HIR artifact");
    assert!(
        artifact.contains("function main"),
        "expected HIR: {artifact:?}"
    );
}

#[test]
fn compile_lir_loads_plain_lace_source() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "lir",
        ])
        .assert()
        .success()
        .stdout(format!(
            "{CORE_SCALAR_OPERATIONS_LIR}module\n  function main -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n"
        ))
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_lir_exposes_a_generic_template() {
    let path = temporary_path("lace");
    fs::write(&path, "func identity<T>(value: T) -> T { return value }\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "lir",
        ])
        .assert()
        .success()
        .stdout(format!(
            "{CORE_SCALAR_OPERATIONS_LIR}{}",
            concat!(
                "module\n",
                "  generic identity<T: Type>\n",
                "    function identity(value: T) -> T\n",
                "      block block<0>() [entry] [display: entry]\n",
                "        return %0\n",
            )
        ))
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_lir_writes_output_path() {
    let input_path = temporary_path("lace");
    let output_path = temporary_path("lir");
    fs::write(&input_path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            input_path.to_str().unwrap(),
            "--emit",
            "lir",
            "-o",
            output_path.to_str().unwrap(),
        ])
        .assert()
        .success()
        .stdout("")
        .stderr("");

    assert_eq!(
        fs::read_to_string(&output_path).unwrap(),
        format!(
            "{CORE_SCALAR_OPERATIONS_LIR}module\n  function main -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n"
        )
    );

    fs::remove_file(input_path).unwrap();
    fs::remove_file(output_path).unwrap();
}

#[test]
fn compile_llvm_ir_monomorphizes_a_reachable_generic_call() {
    let path = temporary_path("lace");
    fs::write(
        &path,
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity<Int32>(7) }\n",
    )
    .unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "llvm-ir",
        ])
        .assert()
        .success()
        .stdout(
            predicate::str::contains("define i32 @main()")
                .and(predicate::str::contains("call i32 @lace_fn_"))
                .and(predicate::str::contains("_lace_specialization_")),
        )
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_llvm_ir_writes_output_path() {
    let input_path = temporary_path("lace");
    let output_path = temporary_path("ll");
    fs::write(&input_path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            input_path.to_str().unwrap(),
            "--emit",
            "llvm-ir",
            "-o",
            output_path.to_str().unwrap(),
        ])
        .assert()
        .success()
        .stdout("")
        .stderr("");

    let llvm_ir = fs::read_to_string(&output_path).unwrap();

    assert!(llvm_ir.contains("define i32 @main()"));
    assert!(llvm_ir.contains("ret i32 0"));

    fs::remove_file(input_path).unwrap();
    fs::remove_file(output_path).unwrap();
}

#[test]
fn compile_object_writes_output_path() {
    let input_path = temporary_path("lace");
    let output_path = temporary_path("o");
    fs::write(&input_path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            input_path.to_str().unwrap(),
            "--emit",
            "object",
            "-o",
            output_path.to_str().unwrap(),
        ])
        .assert()
        .success()
        .stdout("")
        .stderr("");

    assert!(fs::metadata(&output_path).unwrap().len() > 0);

    fs::remove_file(input_path).unwrap();
    fs::remove_file(output_path).unwrap();
}

#[test]
fn compile_object_requires_output_path() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            "input.lace",
            "--emit",
            "object",
        ])
        .assert()
        .failure()
        .stderr(predicate::str::contains(
            "lace: --emit object requires -o <PATH>",
        ));
}

#[test]
fn compile_executable_requires_output_path() {
    lace()
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "input.lace",
            "--emit",
            "executable",
        ])
        .assert()
        .failure()
        .stderr(predicate::str::contains(
            "emit kind `executable` requires an output path",
        ));
}

#[test]
fn compile_executable_writes_runnable_binary() {
    let input_path = temporary_path("lace");
    let output_path = temporary_path("executable");
    fs::write(&input_path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            input_path.to_str().unwrap(),
            "--emit",
            "executable",
            "-o",
            output_path.to_str().unwrap(),
        ])
        .assert()
        .success()
        .stdout("")
        .stderr("");

    let status = std::process::Command::new(&output_path).status().unwrap();

    fs::remove_file(input_path).unwrap();
    fs::remove_file(output_path).unwrap();

    assert!(status.success());
    assert_eq!(status.code(), Some(0));
}

#[cfg(unix)]
#[test]
fn compile_executable_preserves_cli_native_input_order_and_path_base() {
    let sandbox = tempfile::tempdir().expect("native-input CLI sandbox");
    let source_path = sandbox.path().join("main.lace");
    let driver_path = sandbox.path().join("fake-cc");
    let mut argument_log = driver_path.as_os_str().to_os_string();
    argument_log.push(".arguments");
    let argument_log = PathBuf::from(argument_log);
    fs::write(&source_path, "func main() -> Int32\n{\n    return 0\n}\n")
        .expect("write Lace input");
    fs::write(
        &driver_path,
        r#"#!/bin/sh
set -eu
argument_log="${0}.arguments"
: > "$argument_log"
for argument do
  printf '%s\n' "$argument" >> "$argument_log"
done
"#,
    )
    .expect("write fake compiler driver");
    let mut permissions = fs::metadata(&driver_path)
        .expect("fake driver metadata")
        .permissions();
    permissions.set_mode(0o755);
    fs::set_permissions(&driver_path, permissions).expect("make fake driver executable");
    fs::write(sandbox.path().join("-first.o"), []).expect("write first native object");
    fs::write(sandbox.path().join("-support.a"), []).expect("write native archive");
    fs::create_dir(sandbox.path().join("-libs")).expect("create native search path");
    fs::write(sandbox.path().join("tail.o"), []).expect("write trailing native object");

    lace()
        .current_dir(sandbox.path())
        .env("LACE_LINKER", &driver_path)
        .args([
            "compile",
            "--environment-profile",
            "hosted-native-test",
            "main.lace",
            "--emit",
            "executable",
            "-o",
            "program",
            "--native-input",
            "object-file=-first.o",
            "--native-input",
            "static-library-file=-support.a",
            "--native-input",
            "dynamic-library=-runtime",
            "--native-input",
            "library-search-path=-libs",
            "--native-input",
            "object-file=tail.o",
        ])
        .assert()
        .success()
        .stdout("")
        .stderr("");

    let arguments = fs::read_to_string(argument_log).expect("read fake-driver arguments");
    let arguments = arguments.lines().collect::<Vec<_>>();
    assert_eq!(arguments.len(), 10);
    let generated_object = PathBuf::from(arguments[0]);
    assert!(generated_object.is_absolute());
    assert_eq!(
        generated_object.file_name().and_then(|name| name.to_str()),
        Some("input.o")
    );
    let remaining_arguments = arguments[1..]
        .iter()
        .map(|argument| (*argument).to_owned())
        .collect::<Vec<_>>();
    assert_eq!(
        remaining_arguments,
        [
            sandbox.path().join("-first.o").display().to_string(),
            sandbox.path().join("-support.a").display().to_string(),
            "-l".to_owned(),
            "-runtime".to_owned(),
            "-L".to_owned(),
            sandbox.path().join("-libs").display().to_string(),
            sandbox.path().join("tail.o").display().to_string(),
            "-o".to_owned(),
            "program".to_owned(),
        ]
    );
}

#[test]
fn compile_hir_loads_literate_markdown_source() {
    let path = temporary_path(".lace.md");
    fs::write(
        &path,
        "# Hello\n\n```lace\nfunc main() -> Int32\n{\n    return 0\n}\n```\n",
    )
    .unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
        ])
        .assert()
        .success()
        .stdout("module\n  function main -> Int32\n    block\n      return\n        integer 0 : Int32\n")
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_hir_reports_unresolved_scraps() {
    let path = temporary_path("lace");
    fs::write(&path, "<<missing>>\n").unwrap();

    lace()
        .args([
            "compile",
            "--environment-profile",
            "minimal-host-test",
            path.to_str().unwrap(),
            "--emit",
            "hir",
        ])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("error: missing scrap definition `missing`")
                .and(predicate::str::contains("this reference has no definition")),
        );

    fs::remove_file(path).unwrap();
}

fn assert_diagnostics_only_failure(output: &Output) {
    assert_eq!(output.status.code(), Some(1));
    assert!(
        output.stdout.is_empty(),
        "failed compilation wrote to stdout: {}",
        String::from_utf8_lossy(&output.stdout)
    );
    assert!(
        !output.stderr.is_empty(),
        "failed compilation produced no diagnostic on stderr"
    );
}

fn assert_human_output_alias_failure(output: &Output, input_path: &Path, output_path: &Path) {
    assert_diagnostics_only_failure(output);
    let message = std::str::from_utf8(&output.stderr).expect("human diagnostic should be UTF-8");
    assert_output_alias_message(message, input_path, output_path);
}

fn assert_output_alias_message(message: &str, input_path: &Path, output_path: &Path) {
    let input = input_path.to_string_lossy();
    let output = output_path.to_string_lossy();
    assert!(
        message.contains("same file"),
        "expected a file identity conflict: {message:?}"
    );
    assert!(
        message.contains(&format!("{input:?}")),
        "missing input path {input:?} in {message:?}"
    );
    assert!(
        message.contains(&format!("{output:?}")),
        "missing output path {output:?} in {message:?}"
    );
}

fn parse_json_failure(output: &Output) -> Value {
    let stderr = String::from_utf8(output.stderr.clone()).expect("JSON failure should be UTF-8");
    assert!(
        stderr.ends_with('\n'),
        "JSON failure envelope must end with a newline: {stderr:?}"
    );
    let lines = stderr.lines().collect::<Vec<_>>();
    assert_eq!(
        lines.len(),
        1,
        "one failed invocation must emit exactly one JSON line: {stderr:?}"
    );
    assert!(
        !lines[0].trim().is_empty(),
        "JSON failure line must not be empty"
    );

    serde_json::from_str(lines[0])
        .unwrap_or_else(|error| panic!("invalid JSON failure `{}`: {error}", lines[0]))
}

fn assert_json_failure_identity(failure: &Value, failure_class: &str, domain: &str) {
    assert_eq!(failure["schema_version"], 1);
    assert_eq!(failure["kind"], "failure");
    assert_eq!(failure["failure_class"], failure_class);
    assert_eq!(failure["domain"], domain);
}

fn temporary_path(extension: &str) -> PathBuf {
    let unique = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();

    let file_name = if extension.contains('.') {
        format!("lace-cli-{}-{unique}-{extension}", std::process::id())
    } else {
        format!("lace-cli-{}-{unique}.{extension}", std::process::id())
    };

    std::env::temp_dir().join(file_name)
}
