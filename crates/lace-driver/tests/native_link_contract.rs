//! Public driver contracts for artifact-provided native linker inputs.
//!
//! Compiler clients describe one ordered sequence through `CompileOptions`;
//! they do not depend on the lower-level link request or divide inputs into
//! per-kind collections. Validation rejects that sequence before source loading
//! when the requested output has no link stage.

use std::fs;
use std::path::Path;

use lace_driver::{
    compile_source_files_with_options, CompileError, CompileFailureClass, CompileFailureDomain,
    CompileOptions, EmitKind, EnvironmentProfile, NativeInputPath, NativeLinkInput,
};
use lace_target::Target;

#[test]
fn compile_options_retain_one_ordered_native_input_sequence() {
    let options = CompileOptions::new(
        Target::Host,
        EnvironmentProfile::HostedNativeTest,
        EmitKind::Executable,
    )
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
            CompileOptions::new(Target::Host, EnvironmentProfile::HostedNativeTest, emit)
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

#[test]
fn unavailable_artifact_input_retains_target_layers_request_and_cleanup_safe_evidence() {
    let sandbox = tempfile::tempdir().expect("driver link-failure sandbox");
    let source_path = sandbox.path().join("main.lace");
    let output_path = sandbox.path().join("program");
    fs::write(
        &source_path,
        "func main() -> Int32\n{\n    return TestCore.answer()\n}\n",
    )
    .expect("write Lace source that reaches the automatic core component");

    let failure = compile_source_files_with_options(
        [&source_path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::HostedNativeTest,
            EmitKind::Executable,
        )
        .with_output_path(&output_path)
        .with_artifact_native_input(NativeLinkInput::object_file(
            "missing-support.o",
            sandbox.path(),
        )),
    )
    .expect_err("a missing artifact object should fail deterministic preflight");

    assert_eq!(failure.class(), CompileFailureClass::Environment);
    assert_eq!(failure.domain(), CompileFailureDomain::Linking);
    assert!(failure.diagnostics().is_empty());
    let link = failure
        .executable_link_failure()
        .expect("link failures should publish driver context");
    assert_eq!(link.target_name(), "host");
    assert_eq!(
        link.environment_profile(),
        EnvironmentProfile::HostedNativeTest
    );
    assert_eq!(
        link.executable_link_provider(),
        lace_driver::ExecutableLinkProvider::HostedCompilerDriver
    );
    assert_eq!(link.link_request().output_path(), output_path);
    assert!(link.profile_prefix_native_inputs().is_empty());
    assert_eq!(link.artifact_native_inputs().len(), 2);
    assert!(link.profile_suffix_native_inputs().is_empty());
    assert_eq!(
        link.native_input_layer(0),
        Some(lace_driver::NativeLinkInputLayer::Artifact)
    );
    assert_eq!(
        link.native_input_layer(1),
        Some(lace_driver::NativeLinkInputLayer::Artifact)
    );
    assert_eq!(link.native_input_layer(2), None);
    assert!(link.reachable_foreign_symbols().is_empty());
    assert!(link.identified_unresolved_symbol().is_none());

    let generated_object = link.link_request().native_inputs()[0]
        .path()
        .expect("the generated object should retain path evidence")
        .resolved_path();
    let unavailable = link
        .link_error()
        .native_input_preflight_failure()
        .expect("the missing explicit object should retain preflight evidence");
    assert_eq!(unavailable.input_index(), 1);
    assert_eq!(
        unavailable.input_kind(),
        lace_driver::NativeLinkInputKind::ObjectFile
    );
    assert_eq!(unavailable.spelling(), Path::new("missing-support.o"));
    assert_eq!(unavailable.resolution_base(), sandbox.path());
    assert_eq!(
        unavailable.resolved_path(),
        sandbox.path().join("missing-support.o")
    );
    assert!(unavailable
        .reason()
        .inspection_error()
        .is_some_and(|error| error.kind() == std::io::ErrorKind::NotFound));
    assert!(
        !generated_object.exists(),
        "failure evidence must survive temporary object cleanup without reinspection"
    );
    assert!(!output_path.exists());
}
