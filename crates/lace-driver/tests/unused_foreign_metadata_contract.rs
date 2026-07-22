//! Driver contract for dormant compatible Unit-only foreign metadata.
//!
//! The C calling convention consumes selected-target ABI evidence, but it is
//! not an import request and does not choose a C library or runtime provider.
//! Bodyless declarations with no call occurrences must therefore survive each
//! native pipeline without activating the optional C source component, adding
//! native inputs, or changing emitted code or executable behavior. That remains
//! true when the artifact-wide validator groups multiple compatible
//! declarations of the same exact symbol: comparison is semantic metadata
//! work, not native demand.

use std::fs;
use std::process::Command;

use lace_driver::{
    compile_source_files_with_options, CompileOptions, EmitKind, EnvironmentModuleRole,
    EnvironmentProfile,
};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const MAIN: &str = "func main() -> Int32\n{\n    return 0\n}\n";

#[test]
fn compatible_same_symbol_metadata_leaves_activation_dependencies_and_llvm_unchanged() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("unused foreign metadata sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, MAIN).expect("write ordinary baseline source");
    let ordinary = compile_llvm(&source_path);

    fs::write(
        &source_path,
        format!(
            "foreign(\"C\", symbol: \"unused_external\") unsafe func zero();\n\
             foreign(\"\\u{{43}}\", symbol: \"unused_\\u{{65}}xternal\") unsafe func several(\
                 first before: Unit,\
                 in middle: Unit,\
                 last after: Unit\
             ) -> Unit;\n\
             {MAIN}"
        ),
    )
    .expect("write source with dormant foreign metadata");
    let with_foreign = compile_llvm(&source_path);

    assert_eq!(ordinary.llvm_ir().unwrap(), with_foreign.llvm_ir().unwrap());
    assert_is_pure_native_closure(&ordinary, 0);
    assert_is_pure_native_closure(&with_foreign, 2);
    let [checked] = with_foreign.checked_programs() else {
        panic!("one driver input should produce one checked semantic program");
    };
    assert_eq!(checked.foreign_functions().declaration_count(), 2);
    assert!(checked
        .foreign_symbol_contract_occurrences()
        .all(|occurrence| occurrence.symbol().as_bytes() == b"unused_external"));
    assert!(checked
        .environment_module(EnvironmentModuleRole::C)
        .is_none());
    assert!(checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .is_none());
    assert_eq!(
        with_foreign
            .embedded_environment_modules()
            .iter()
            .map(|component| component.role())
            .collect::<Vec<_>>(),
        [EnvironmentModuleRole::TestCore],
        "foreign linkage must not demand-load the C source component",
    );

    let environment = with_foreign.resolved_environment();
    assert!(environment.required_runtime_contracts().is_empty());
    assert!(environment.runtime_provider_selections().is_empty());
    assert!(environment.profile_prefix_native_inputs().is_empty());
    assert!(environment.profile_suffix_native_inputs().is_empty());
}

#[test]
fn dormant_foreign_metadata_leaves_object_and_executable_behavior_unchanged() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("unused foreign native-output sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, MAIN).expect("write pure object baseline");
    let ordinary_object = compile_native(&source_path, EmitKind::Object, None);

    fs::write(&source_path, dormant_foreign_source()).expect("write dormant foreign object input");
    let with_foreign_object = compile_native(&source_path, EmitKind::Object, None);

    assert_eq!(ordinary_object.object(), with_foreign_object.object());
    assert_is_pure_native_closure(&ordinary_object, 0);
    assert_is_pure_native_closure(&with_foreign_object, 2);

    let ordinary_path = sandbox.path().join("ordinary");
    fs::write(&source_path, MAIN).expect("write pure executable baseline");
    let ordinary = compile_native(&source_path, EmitKind::Executable, Some(&ordinary_path));
    let with_foreign_path = sandbox.path().join("with-foreign");
    fs::write(&source_path, dormant_foreign_source())
        .expect("write dormant foreign executable input");
    let with_foreign = compile_native(&source_path, EmitKind::Executable, Some(&with_foreign_path));

    assert_successful_program(&ordinary_path);
    assert_successful_program(&with_foreign_path);
    assert_is_pure_native_closure(&ordinary, 0);
    assert_is_pure_native_closure(&with_foreign, 2);
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn compile_llvm(path: &std::path::Path) -> lace_driver::CompileResult {
    compile_native(path, EmitKind::LLVMIR, None)
}

fn compile_native(
    path: &std::path::Path,
    emit: EmitKind,
    output_path: Option<&std::path::Path>,
) -> lace_driver::CompileResult {
    let mut options = CompileOptions::new(
        Target::Host,
        if emit == EmitKind::Executable {
            EnvironmentProfile::HostedNativeTest
        } else {
            EnvironmentProfile::MinimalHostTest
        },
        emit,
    );
    if let Some(output_path) = output_path {
        options = options.with_output_path(output_path);
    }
    compile_source_files_with_options([path], options)
        .expect("dormant foreign metadata should not block native emission")
}

fn dormant_foreign_source() -> String {
    format!(
        "foreign(\"C\", symbol: \"unused_external\") unsafe func zero();\n\
         foreign(\"\\u{{43}}\", symbol: \"unused_\\u{{65}}xternal\") unsafe func several(\
             first before: Unit,\
             in middle: Unit,\
             last after: Unit\
         ) -> Unit;\n\
         {MAIN}"
    )
}

fn assert_is_pure_native_closure(
    compiled: &lace_driver::CompileResult,
    generic_foreign_count: usize,
) {
    let [generic] = compiled
        .lowered_programs()
        .expect("native output should retain generic LIR")
    else {
        panic!("one source input should lower to one generic program");
    };
    assert_eq!(
        generic.foreign_function_declarations().len(),
        generic_foreign_count,
    );
    let [monomorphic] = compiled
        .monomorphic_programs()
        .expect("native output should retain monomorphic LIR")
    else {
        panic!("one source input should seal one monomorphic program");
    };
    assert!(monomorphic.reachable_foreign_symbol_contracts().is_empty());
    assert!(monomorphic.foreign_functions().is_empty());
    assert!(monomorphic.reachable_external_callables().is_empty());
    assert!(compiled.reachable_foreign_symbols().is_empty());
    let environment = compiled.resolved_environment();
    assert!(environment.required_runtime_contracts().is_empty());
    assert!(environment.runtime_provider_selections().is_empty());
    assert!(environment.profile_prefix_native_inputs().is_empty());
    assert!(environment.profile_suffix_native_inputs().is_empty());
}

fn assert_successful_program(path: &std::path::Path) {
    let status = Command::new(path)
        .status()
        .expect("run isolated executable");
    assert_eq!(status.code(), Some(0));
}
