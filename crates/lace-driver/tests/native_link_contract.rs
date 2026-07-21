//! Public driver contracts for artifact-provided native linker inputs.
//!
//! Compiler clients describe one ordered sequence through `CompileOptions`;
//! they do not depend on the lower-level link request or divide inputs into
//! per-kind collections. Validation rejects that sequence before source loading
//! when the requested output has no link stage.

use std::path::Path;

use lace_driver::{
    compile_source_files_with_options, CompileError, CompileFailureClass, CompileFailureDomain,
    CompileOptions, EmitKind, NativeInputPath, NativeLinkInput,
};

#[test]
fn compile_options_retain_one_ordered_native_input_sequence() {
    let options = CompileOptions::new(EmitKind::Executable)
        .with_output_path("program")
        .with_artifact_native_input(NativeLinkInput::object_file("first.o", "/artifact"))
        .with_artifact_native_input(NativeLinkInput::static_library_file(
            "support.a",
            "/artifact",
        ))
        .with_artifact_native_input(NativeLinkInput::dynamic_library_name("runtime"))
        .with_artifact_native_input(NativeLinkInput::library_search_path("lib", "/sdk"));

    assert_eq!(
        options.artifact_native_inputs(),
        &[
            NativeLinkInput::ObjectFile(NativeInputPath::new("first.o", "/artifact")),
            NativeLinkInput::StaticLibraryFile(NativeInputPath::new("support.a", "/artifact",)),
            NativeLinkInput::dynamic_library_name("runtime"),
            NativeLinkInput::LibrarySearchPath(NativeInputPath::new("lib", "/sdk")),
        ]
    );
    let NativeLinkInput::ObjectFile(first) = &options.artifact_native_inputs()[0] else {
        panic!("the first typed input should remain an object file");
    };
    assert_eq!(first.spelling(), Path::new("first.o"));
    assert_eq!(first.resolution_base(), Path::new("/artifact"));
    assert_eq!(first.resolved_path(), Path::new("/artifact/first.o"));
}

#[test]
fn native_inputs_are_an_invocation_error_without_an_executable_link_stage() {
    for (emit, name) in [
        (EmitKind::HIR, "hir"),
        (EmitKind::LIR, "lir"),
        (EmitKind::LLVMIR, "llvm-ir"),
        (EmitKind::Object, "object"),
    ] {
        let failure = compile_source_files_with_options(
            ["source-need-not-exist.lace"],
            CompileOptions::new(emit)
                .with_artifact_native_input(NativeLinkInput::dynamic_library_name("runtime")),
        )
        .expect_err("an output without a link stage must reject native inputs first");

        assert_eq!(failure.class(), CompileFailureClass::Invocation);
        assert_eq!(failure.domain(), CompileFailureDomain::Invocation);
        assert_eq!(
            failure.to_string(),
            format!(
                "native inputs require emit kind `executable`, but emit kind `{name}` was requested"
            )
        );
        let CompileError::NativeInputsRequireExecutable { emit: actual_emit } = failure.error()
        else {
            panic!("the concrete invocation error should retain the requested emit kind");
        };
        assert_eq!(*actual_emit, emit);
        assert!(failure.diagnostics().is_empty());
    }
}
