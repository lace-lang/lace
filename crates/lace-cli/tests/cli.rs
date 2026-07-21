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
use std::path::PathBuf;
use std::process::Output;
use std::time::{SystemTime, UNIX_EPOCH};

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
                .and(predicate::str::contains("--emit <KIND>"))
                .and(predicate::str::contains("--output <PATH>"))
                .and(predicate::str::contains("--native-input <KIND=VALUE>"))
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
fn check_emit_kind_is_retired() {
    lace()
        .args(["compile", "input.lace", "--emit", "check"])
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
fn json_semantic_failure_preserves_diagnostic_array_order() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Number\n{\n    return answer\n}\n").unwrap();

    let output = lace()
        .args([
            "compile",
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
        .args(["compile", path.to_str().unwrap(), "--emit", "hir"])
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
        .args(["compile", path.to_str().unwrap(), "--emit", "lir"])
        .assert()
        .success()
        .stdout(
            "module\n  function main -> Unit\n    block block<0>() [entry] [display: entry]\n      %0 = unit : Unit\n      return %0\n",
        )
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
    fs::write(&path, "func keep(value: Int) -> Int { return value }\n").unwrap();

    let output = lace()
        .args([
            "compile",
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
            "failed to monomorphize LIR for {}: monomorphization failed: monomorphic LIR currently supports only Bool, Int32, Unit, and closed nominal struct values",
            path.display()
        )
    );
    assert_eq!(failure["diagnostics"].as_array().unwrap().len(), 1);
    assert_eq!(
        failure["diagnostics"][0]["message"],
        "monomorphic LIR currently supports only Bool, Int32, Unit, and closed nominal struct values"
    );
    assert_eq!(
        failure["diagnostics"][0]["primary"]["message"],
        "this runtime type is outside the sealed logical runtime subset"
    );

    fs::remove_file(path).unwrap();
}

#[test]
fn json_generic_lir_lowering_failure_has_its_own_unsupported_domain() {
    let path = temporary_path("lace");
    fs::write(&path, "struct Payload { let value: Int }\n").unwrap();

    let output = lace()
        .args([
            "compile",
            path.to_str().unwrap(),
            "--emit",
            "lir",
            "--diagnostic-format",
            "json",
        ])
        .output()
        .unwrap();

    assert_diagnostics_only_failure(&output);
    let failure = parse_json_failure(&output);
    assert_json_failure_identity(&failure, "unsupported", "lowering");
    assert_eq!(
        failure["message"],
        format!(
            "failed to lower checked program for {}: generic-LIR lowering failed: generic LIR cannot represent a struct field's runtime type",
            path.display()
        )
    );
    let [diagnostic] = failure["diagnostics"].as_array().unwrap().as_slice() else {
        panic!("one unsupported field should produce one lowering diagnostic");
    };
    assert_eq!(
        diagnostic["message"],
        "generic LIR cannot represent a struct field's runtime type"
    );
    assert_eq!(
        diagnostic["primary"]["message"],
        "field type `Int` is outside the current generic-LIR runtime vocabulary"
    );
    assert_eq!(
        diagnostic["primary"]["source"]["name"],
        path.display().to_string()
    );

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
    assert!(!output_path.exists());

    fs::remove_file(input_path).unwrap();
}

#[test]
fn compile_hir_loads_plain_lace_source() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args(["compile", path.to_str().unwrap(), "--emit", "hir"])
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
        .args(["compile", path.to_str().unwrap(), "--emit", "hir"])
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
        .args(["compile", path.to_str().unwrap(), "--emit", "hir"])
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
        .args(["compile", "input.lace"])
        .assert()
        .failure()
        .stderr(
            predicate::str::contains("required").and(predicate::str::contains("--emit <KIND>")),
        );
}

#[test]
fn compile_requires_emit_option_with_output_path() {
    lace()
        .args(["compile", "input.lace", "-o", "output.hir"])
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

#[test]
fn compile_lir_loads_plain_lace_source() {
    let path = temporary_path("lace");
    fs::write(&path, "func main() -> Int32\n{\n    return 0\n}\n").unwrap();

    lace()
        .args(["compile", path.to_str().unwrap(), "--emit", "lir"])
        .assert()
        .success()
        .stdout("module\n  function main -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n")
        .stderr("");

    fs::remove_file(path).unwrap();
}

#[test]
fn compile_lir_exposes_a_generic_template() {
    let path = temporary_path("lace");
    fs::write(&path, "func identity<T>(value: T) -> T { return value }\n").unwrap();

    lace()
        .args(["compile", path.to_str().unwrap(), "--emit", "lir"])
        .assert()
        .success()
        .stdout(concat!(
            "module\n",
            "  generic identity<T: Type>\n",
            "    function identity(value: T) -> T\n",
            "      block block<0>() [entry] [display: entry]\n",
            "        return %0\n",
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
        "module\n  function main -> Int32\n    block block<0>() [entry] [display: entry]\n      %0 = integer 0 : Int32\n      return %0\n"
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
        .args(["compile", path.to_str().unwrap(), "--emit", "llvm-ir"])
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
        .args(["compile", "input.lace", "--emit", "object"])
        .assert()
        .failure()
        .stderr(predicate::str::contains(
            "lace: --emit object requires -o <PATH>",
        ));
}

#[test]
fn compile_executable_requires_output_path() {
    lace()
        .args(["compile", "input.lace", "--emit", "executable"])
        .assert()
        .failure()
        .stderr(predicate::str::contains(
            "emit kind `executable` requires an output path",
        ));
}

#[test]
fn compile_executable_writes_runnable_binary() {
    let input_path = workspace_path("examples/hello/src/hello/hello.lace.md");
    let output_path = temporary_path("executable");

    lace()
        .args([
            "compile",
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

    lace()
        .current_dir(sandbox.path())
        .env("LACE_LINKER", &driver_path)
        .args([
            "compile",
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
        .args(["compile", path.to_str().unwrap(), "--emit", "hir"])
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
        .args(["compile", path.to_str().unwrap(), "--emit", "hir"])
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

fn workspace_path(relative_path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(relative_path)
}
