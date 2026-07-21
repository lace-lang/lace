//! Public driver contracts for explicit compilation-target ownership.
//!
//! Target selection belongs to the complete compile request, even when the
//! requested product stops before native code generation. A successful result
//! retains that same identity so later consumers do not have to infer it from
//! a backend artifact or from the compiler process that produced the result.
//!

use std::fs;

use lace_driver::{
    compile_source_files, compile_source_files_with_options, CompileOptions, EmitKind,
    EnvironmentProfile,
};
use lace_target::{resolve_target, Target};

#[test]
fn compile_options_retain_the_explicit_target() {
    let options = CompileOptions::new(
        Target::Host,
        EnvironmentProfile::MinimalHostTest,
        EmitKind::HIR,
    );

    assert_eq!(options.target(), Target::Host);
    assert_eq!(options.emit(), EmitKind::HIR);
}

#[test]
fn convenience_compilation_retains_the_explicit_target_in_its_result() {
    let sandbox = tempfile::tempdir().expect("driver target-contract sandbox");
    let source_path = sandbox.path().join("answer.lace");
    fs::write(
        &source_path,
        "func answer() -> Int32\n{\n    return 42\n}\n",
    )
    .expect("write Lace source");

    let result = compile_source_files(
        [&source_path],
        Target::Host,
        EnvironmentProfile::MinimalHostTest,
        EmitKind::HIR,
    )
    .expect("the HIR request should compile");

    assert_eq!(result.target(), Target::Host);
    let target_description = resolve_target(Target::Host);
    assert_eq!(
        result.resolved_environment().target_description(),
        target_description
    );
    assert!(result
        .checked_programs()
        .iter()
        .all(|program| program.target_description() == target_description));
}

#[test]
fn options_compilation_propagates_the_request_target_to_its_result() {
    let sandbox = tempfile::tempdir().expect("driver target-contract sandbox");
    let source_path = sandbox.path().join("answer.lace");
    fs::write(
        &source_path,
        "func answer() -> Int32\n{\n    return 42\n}\n",
    )
    .expect("write Lace source");
    let options = CompileOptions::new(
        Target::Host,
        EnvironmentProfile::MinimalHostTest,
        EmitKind::LIR,
    );

    let result = compile_source_files_with_options([&source_path], options)
        .expect("the LIR request should compile");

    assert_eq!(result.target(), Target::Host);
}
