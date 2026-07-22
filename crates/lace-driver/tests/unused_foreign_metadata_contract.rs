//! Driver contract for dormant compatible Unit-only foreign metadata.
//!
//! The C calling convention consumes selected-target ABI evidence, but it is
//! not an import request and does not choose a C library or runtime provider.
//! Bodyless declarations with no call occurrences must therefore survive the
//! complete LLVM pipeline without activating the optional C source component,
//! adding native inputs, or changing emitted code. That remains true when the
//! artifact-wide validator groups multiple compatible declarations of the same
//! exact symbol: comparison is semantic metadata work, not native demand.

use std::fs;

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

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn compile_llvm(path: &std::path::Path) -> lace_driver::CompileResult {
    compile_source_files_with_options(
        [path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::LLVMIR,
        ),
    )
    .expect("dormant foreign metadata should not block LLVM emission")
}
