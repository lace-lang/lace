//! Driver contracts for the compiler-distributed automatic test core.
//!
//! These tests observe the complete public pipeline rather than constructing
//! semantic input by hand. They prove that profile policy activates one
//! ordinary source component, that semantic checking records a normal
//! automatic import edge, and that the component can reach native object code
//! without acquiring any runtime, foreign, or linker dependency.

use std::fs;

use lace_driver::{
    compile_source_files_with_options, CompileOptions, EmitKind, EnvironmentModuleRole,
    EnvironmentProfile,
};
use lace_sema::{CheckedModuleImportProvenance, CheckedModuleProvenance};
use lace_target::Target;

const PRIMARY_SOURCE: &str = "func main() -> Int32\n{\n    return TestCore.answer()\n}\n";

#[test]
fn driver_retains_the_activated_component_and_exact_automatic_edge() {
    let sandbox = tempfile::tempdir().expect("automatic-core driver sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, PRIMARY_SOURCE).expect("write no-import Lace source");

    let compiled = compile_source_files_with_options(
        [&source_path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::HIR,
        ),
    )
    .expect("the minimal profile should activate and check its automatic core");

    let [component] = compiled.embedded_environment_modules() else {
        panic!("the profile should activate exactly one environment component");
    };
    assert_eq!(component.role(), EnvironmentModuleRole::TestCore);
    assert_eq!(component.name().as_str(), "TestCore");
    let component_source = compiled
        .source_manager()
        .source(component.source_id())
        .expect("the compile result should retain the component source");
    assert_eq!(component_source.name(), "<lace-test-core>");
    assert!(component_source
        .text()
        .as_str()
        .contains("func answer() -> Int32"));
    assert_eq!(component.source_id().index(), 2);
    assert_eq!(compiled.inputs()[0].source_id().index(), 3);

    let [checked] = compiled.checked_programs() else {
        panic!("one input should produce one semantic program");
    };
    let core = checked
        .environment_module(EnvironmentModuleRole::TestCore)
        .expect("the activated component should have one exact module identity");
    assert_eq!(
        core.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::TestCore)
    );
    let primary = checked.primary_module();
    let edge = checked
        .module_inventory()
        .module_imports()
        .edge(primary.id(), core.id())
        .expect("automatic policy should become a checked direct edge");
    assert_eq!(edge.module_name().as_str(), "TestCore");
    assert_eq!(
        edge.provenances(),
        &[CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::TestCore,
        }]
    );

    let closures = checked.module_inventory().provider_closures();
    let core_closure = closures
        .closure_for_module(core.id())
        .expect("the ordinary core should own a provider closure");
    let primary_closure = closures
        .closure_for_module(primary.id())
        .expect("the primary should own a provider closure");
    assert_eq!(
        core_closure.provider_modules(),
        [
            checked
                .prelude_module()
                .expect("the profile supplies a prelude")
                .id(),
            core.id(),
        ]
    );
    assert_eq!(
        primary_closure.provider_modules(),
        [
            checked
                .prelude_module()
                .expect("the profile supplies a prelude")
                .id(),
            core.id(),
            primary.id(),
        ]
    );
}

#[test]
fn automatic_core_reaches_object_code_without_runtime_or_link_dependencies() {
    let sandbox = tempfile::tempdir().expect("automatic-core object sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, PRIMARY_SOURCE).expect("write no-import Lace source");

    for profile in [
        EnvironmentProfile::MinimalHostTest,
        EnvironmentProfile::HostedNativeTest,
    ] {
        let compiled = compile_source_files_with_options(
            [&source_path],
            CompileOptions::new(Target::Host, profile, EmitKind::Object),
        )
        .unwrap_or_else(|error| {
            panic!(
                "profile `{}` should compile the automatic core to an object: {error}",
                profile.name()
            )
        });
        assert!(
            compiled.object().is_some_and(|object| !object.is_empty()),
            "object emission should produce native bytes",
        );
        assert_eq!(compiled.embedded_environment_modules().len(), 1);

        let environment = compiled.resolved_environment();
        assert!(environment.required_runtime_contracts().is_empty());
        assert!(environment.runtime_provider_selections().is_empty());
        assert!(environment.profile_prefix_native_inputs().is_empty());
        assert!(environment.profile_suffix_native_inputs().is_empty());
    }
}

#[test]
fn native_lowering_reaches_only_called_core_code_and_introduces_no_external_symbol() {
    let sandbox = tempfile::tempdir().expect("automatic-core LLVM sandbox");
    let called_path = sandbox.path().join("called.lace");
    let unused_path = sandbox.path().join("unused.lace");
    fs::write(&called_path, PRIMARY_SOURCE).expect("write called-core source");
    fs::write(&unused_path, "func main() -> Int32\n{\n    return 0\n}\n")
        .expect("write source that leaves the automatic core unused");

    let compile_llvm = |path: &std::path::Path| {
        compile_source_files_with_options(
            [path],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::MinimalHostTest,
                EmitKind::LLVMIR,
            ),
        )
        .expect("the automatic core should not require executable-link capability")
        .llvm_ir()
        .expect("LLVM-IR emission should retain text")
        .to_owned()
    };

    let called = compile_llvm(&called_path);
    assert_eq!(called.matches("define ").count(), 2);
    assert!(called.contains("call i32 @lace_fn_"));
    assert!(!called.contains("declare "));

    let unused = compile_llvm(&unused_path);
    assert_eq!(
        unused.matches("define ").count(),
        1,
        "an unused environment helper must not become a native root",
    );
    assert!(!unused.contains("call "));
    assert!(!unused.contains("declare "));
}

#[test]
fn a_virtual_looking_user_filename_cannot_forge_environment_provenance() {
    let sandbox = tempfile::tempdir().expect("automatic-core provenance sandbox");
    let source_path = sandbox.path().join("<lace-test-core>.lace");
    fs::write(
        &source_path,
        "func localAnswer() -> Int32 { return 23 }\n\
         func main() -> Int32 { return localAnswer() }\n",
    )
    .expect("write virtual-looking user source");

    let compiled = compile_source_files_with_options(
        [&source_path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::HIR,
        ),
    )
    .expect("display-name coincidence must not disturb ordinary compilation");
    let [checked] = compiled.checked_programs() else {
        panic!("one user input should produce one semantic program");
    };
    let core = checked
        .environment_module(EnvironmentModuleRole::TestCore)
        .expect("the genuine environment component should remain distinct");
    let primary = checked.primary_module();

    assert_eq!(
        core.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::TestCore)
    );
    assert_eq!(primary.provenance(), CheckedModuleProvenance::PrimarySource);
    assert_ne!(core.id(), primary.id());
    assert_ne!(core.declaration_scope(), primary.declaration_scope());
    assert_ne!(
        compiled.embedded_environment_modules()[0].source_id(),
        compiled.inputs()[0].source_id(),
    );
}
