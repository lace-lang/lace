//! Public driver contracts for explicit environment-profile resolution.
//!
//! A compile request chooses a target, a profile, and an output stage as three
//! independent decisions. Resolution validates the profile against the target
//! and publishes typed dependency inventories; it never selects a target from
//! the emit kind. Request-shape errors take precedence over environment
//! capability errors, and both successful and failed requests retain the exact
//! choices made by the client.

use std::fs;

use lace_driver::{
    compile_source_files, compile_source_files_with_options, CompileError, CompileFailureClass,
    CompileFailureDomain, CompileOptions, EmitKind, EnvironmentCapability, EnvironmentModuleKind,
    EnvironmentModuleRole, EnvironmentProfile, ExecutableLinkProvider, KernelEnvironmentComponent,
    PreludeEnvironmentComponent,
};
use lace_target::{resolve_target, ForeignCallingConvention, Target, TargetConfiguration};

#[test]
fn profiles_resolve_independent_environment_axes_for_the_host_target() {
    let target_description = resolve_target(Target::Host);
    assert_eq!(
        EnvironmentProfile::MinimalHostTest.name(),
        "minimal-host-test"
    );
    assert_eq!(
        EnvironmentProfile::HostedNativeTest.name(),
        "hosted-native-test"
    );
    assert_eq!(
        EnvironmentProfile::MinimalHostTest.admitted_targets(),
        &[Target::Host]
    );
    assert_eq!(
        EnvironmentProfile::HostedNativeTest.admitted_targets(),
        &[Target::Host]
    );

    let minimal = EnvironmentProfile::MinimalHostTest
        .resolve_for_target_description(&target_description)
        .expect("the minimal host profile should admit the host target");
    let hosted = EnvironmentProfile::HostedNativeTest
        .resolve_for_target_description(&target_description)
        .expect("the hosted native profile should admit the host target");

    for resolved in [&minimal, &hosted] {
        assert_eq!(resolved.target(), Target::Host);
        assert_eq!(resolved.target_description(), target_description);
        assert_eq!(
            resolved.kernel_component(),
            KernelEnvironmentComponent::LaceKernel
        );
        assert_eq!(
            resolved.prelude_component(),
            PreludeEnvironmentComponent::OrdinaryLacePrelude
        );
        assert_eq!(
            resolved
                .known_environment_modules()
                .iter()
                .map(|module| (module.role(), module.kind(), module.name().as_str()))
                .collect::<Vec<_>>(),
            [
                (
                    EnvironmentModuleRole::Core,
                    EnvironmentModuleKind::Core,
                    "Core",
                ),
                (
                    EnvironmentModuleRole::UTF8,
                    EnvironmentModuleKind::Core,
                    "UTF8",
                ),
                (
                    EnvironmentModuleRole::C,
                    EnvironmentModuleKind::Foreign,
                    "C",
                ),
                (
                    EnvironmentModuleRole::POSIX,
                    EnvironmentModuleKind::Platform,
                    "POSIX",
                ),
            ],
        );
        assert_eq!(
            resolved.automatically_imported_module_roles(),
            &[EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8]
        );
        assert!(resolved.required_runtime_contracts().is_empty());
        assert!(resolved.runtime_provider_selections().is_empty());
        assert!(resolved.profile_prefix_native_inputs().is_empty());
        assert!(resolved.profile_suffix_native_inputs().is_empty());
    }

    assert_eq!(
        minimal.available_module_roles(),
        &[EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8],
    );
    let mut expected_hosted_modules =
        vec![EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8];
    if target_description.c_abi().is_some() {
        expected_hosted_modules.push(EnvironmentModuleRole::C);
    }
    if target_description.posix_abi().is_some() {
        expected_hosted_modules.push(EnvironmentModuleRole::POSIX);
    }
    assert_eq!(hosted.available_module_roles(), expected_hosted_modules);

    assert_eq!(minimal.profile(), EnvironmentProfile::MinimalHostTest);
    assert!(minimal.executable_link_provider_selection().is_none());
    assert_eq!(hosted.profile(), EnvironmentProfile::HostedNativeTest);
    let hosted_link = hosted
        .executable_link_provider_selection()
        .expect("the hosted profile should resolve its executable provider");
    assert_eq!(
        hosted_link.provider(),
        ExecutableLinkProvider::HostedCompilerDriver
    );
    assert_eq!(
        hosted_link.compiler_driver_selection().flavor().name(),
        "gnu-compatible"
    );
}

#[test]
fn hosted_environment_and_target_abi_evidence_form_one_contract() {
    let target_description = resolve_target(Target::Host);
    if target_description.c_abi().is_none() || target_description.posix_abi().is_none() {
        return;
    }
    let environment = EnvironmentProfile::HostedNativeTest
        .resolve_for_target_description(&target_description)
        .expect("the hosted profile should admit the audited host target");

    assert_eq!(
        target_description.configuration(),
        TargetConfiguration::X86_64LinuxGNU
    );
    assert_eq!(
        target_description.supported_foreign_calling_conventions(),
        &[ForeignCallingConvention::C]
    );
    assert!(environment
        .available_module_roles()
        .contains(&EnvironmentModuleRole::C));
    assert!(environment
        .available_module_roles()
        .contains(&EnvironmentModuleRole::POSIX));
    assert_eq!(environment.target_description(), target_description);
}

#[test]
fn compile_options_and_a_successful_result_retain_the_selected_profile() {
    let sandbox = tempfile::tempdir().expect("driver environment-profile sandbox");
    let source_path = sandbox.path().join("answer.lace");
    fs::write(
        &source_path,
        "func answer() -> Int32\n{\n    return 42\n}\n",
    )
    .expect("write Lace source");
    let options = CompileOptions::new(
        Target::Host,
        EnvironmentProfile::MinimalHostTest,
        EmitKind::HIR,
    );

    assert_eq!(options.target(), Target::Host);
    assert_eq!(
        options.environment_profile(),
        EnvironmentProfile::MinimalHostTest
    );

    let result = compile_source_files_with_options([&source_path], options)
        .expect("the minimal profile should compile language-only HIR");

    assert_eq!(result.target(), Target::Host);
    assert_eq!(
        result.environment_profile(),
        EnvironmentProfile::MinimalHostTest
    );
    assert_eq!(
        result.resolved_environment().profile(),
        EnvironmentProfile::MinimalHostTest
    );
}

#[test]
fn a_no_input_failure_retains_target_and_profile_before_resolution() {
    let failure = compile_source_files(
        Vec::<&str>::new(),
        Target::Host,
        EnvironmentProfile::MinimalHostTest,
        EmitKind::HIR,
    )
    .expect_err("a compile request without inputs must fail");

    assert_eq!(failure.target(), Target::Host);
    assert_eq!(
        failure.environment_profile(),
        EnvironmentProfile::MinimalHostTest
    );
    assert_eq!(failure.class(), CompileFailureClass::Invocation);
    assert_eq!(failure.domain(), CompileFailureDomain::Invocation);
    assert!(matches!(failure.error(), CompileError::NoInputs));
}

#[test]
fn a_source_loading_failure_retains_target_and_profile_after_resolution() {
    let failure = compile_source_files(
        ["source-need-not-exist.lace"],
        Target::Host,
        EnvironmentProfile::MinimalHostTest,
        EmitKind::HIR,
    )
    .expect_err("a nonexistent source must fail after environment resolution");

    assert_eq!(failure.target(), Target::Host);
    assert_eq!(
        failure.environment_profile(),
        EnvironmentProfile::MinimalHostTest
    );
    assert_eq!(failure.class(), CompileFailureClass::Environment);
    assert_eq!(failure.domain(), CompileFailureDomain::SourceLoading);
    assert!(matches!(failure.error(), CompileError::LoadSource { .. }));
}

#[test]
fn a_missing_output_precedes_missing_environment_capabilities() {
    let missing_output = compile_source_files_with_options(
        ["source-need-not-exist.lace"],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::Executable,
        ),
    )
    .expect_err("an executable request without an output must fail structurally");

    assert_eq!(missing_output.class(), CompileFailureClass::Invocation);
    assert_eq!(missing_output.domain(), CompileFailureDomain::Invocation);
    assert!(matches!(
        missing_output.error(),
        CompileError::MissingOutput {
            emit: EmitKind::Executable
        }
    ));
}

#[test]
fn a_minimal_executable_fails_with_a_typed_missing_provider_before_source_loading() {
    let failure = compile_source_files_with_options(
        ["source-need-not-exist.lace"],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::Executable,
        )
        .with_output_path("program-need-not-exist"),
    )
    .expect_err("the minimal profile must reject executable linking");

    assert_eq!(failure.target(), Target::Host);
    assert_eq!(
        failure.environment_profile(),
        EnvironmentProfile::MinimalHostTest
    );
    assert_eq!(failure.class(), CompileFailureClass::Unsupported);
    assert_eq!(
        failure.domain(),
        CompileFailureDomain::EnvironmentResolution
    );
    let CompileError::MissingEnvironmentCapability {
        profile,
        capability,
    } = failure.error()
    else {
        panic!("the failure should retain the missing provider capability");
    };
    assert_eq!(*profile, EnvironmentProfile::MinimalHostTest);
    assert_eq!(*capability, EnvironmentCapability::ExecutableLinkProvider);
    assert_eq!(
        failure.to_string(),
        "environment profile `minimal-host-test` does not provide required capability `executable-link-provider`"
    );
    assert!(failure.diagnostics().is_empty());
}
