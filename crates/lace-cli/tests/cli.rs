use assert_cmd::Command;
use predicates::prelude::*;
use std::fs;
use std::path::PathBuf;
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
        .failure()
        .stderr(
            predicate::str::contains("invalid value")
                .and(predicate::str::contains("xml"))
                .and(predicate::str::contains("human"))
                .and(predicate::str::contains("json")),
        );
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
        .stdout("module\n  function main -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n")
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
            "      block entry\n",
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
        "module\n  function main -> Int32\n    block entry\n      %0 = integer 0 : Int32\n      return %0\n"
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
            predicate::str::contains("define i32 @main()").and(predicate::str::contains(
                "call i32 @identity.__lace_specialization_",
            )),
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

#[test]
fn compile_executable_runs_generic_specialization_fixture() {
    let input_path = workspace_path(
        "examples/generic-specialization/src/generic-specialization/generic-specialization.lace.md",
    );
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

    let output = std::process::Command::new(&output_path).output().unwrap();

    fs::remove_file(output_path).unwrap();

    assert_eq!(output.status.code(), Some(7));
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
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
            predicate::str::contains("failed to resolve scraps")
                .and(predicate::str::contains("missing")),
        );

    fs::remove_file(path).unwrap();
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
