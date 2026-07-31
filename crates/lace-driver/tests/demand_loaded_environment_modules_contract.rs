//! Public driver contracts for demand-loaded C and POSIX target facilities.
//!
//! The physical modules declare authenticated carriers and operations. POSIX
//! also publishes ordinary one-shot and partial-transfer wrappers backed by
//! private foreign declarations, but those declarations remain dormant until a
//! wrapper call is reachable. These tests therefore concentrate on the
//! environment boundary:
//! catalog knowledge, profile availability, activation, source and semantic
//! identity, checked import provenance, and the absence of runtime or native
//! effects when the facilities remain unused.

use std::fs;
use std::path::Path;

use lace_driver::{
    compile_source_files_with_options, CompileFailureClass, CompileFailureDomain, CompileOptions,
    EmitKind, EnvironmentModuleRole, EnvironmentProfile, NativeLinkInput,
};
use lace_sema::{
    CheckedModuleImportProvenance, CheckedModuleProvenance, TargetCarrier, TargetOperation,
};
use lace_source::Span;
use lace_target::{resolve_target, Target};

const MAIN: &str = "func main() -> Int32\n{\n    return 0\n}\n";

fn host_provides_foreign_module_shells() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some() && target.posix_abi().is_some()
}

#[test]
fn hosted_activation_follows_only_explicit_first_demand() {
    if !host_provides_foreign_module_shells() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("demand-loaded module sandbox");

    let pure = compile_hir(
        sandbox.path(),
        "pure",
        MAIN,
        EnvironmentProfile::HostedNativeTest,
    );
    assert_activated_roles(
        &pure,
        &[EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8],
    );
    let pure_program = &pure.checked_programs()[0];
    assert!(pure_program
        .environment_module(EnvironmentModuleRole::C)
        .is_none());
    assert!(pure_program
        .environment_module(EnvironmentModuleRole::POSIX)
        .is_none());

    let c = compile_hir(
        sandbox.path(),
        "only-c",
        &format!("import C\n{MAIN}"),
        EnvironmentProfile::HostedNativeTest,
    );
    assert_activated_roles(
        &c,
        &[
            EnvironmentModuleRole::Core,
            EnvironmentModuleRole::UTF8,
            EnvironmentModuleRole::C,
        ],
    );
    let c_program = &c.checked_programs()[0];
    assert_eq!(c_program.target_facilities().carriers().count(), 3);
    assert!(c_program
        .target_facilities()
        .carrier(TargetCarrier::POSIXSSize)
        .is_none());

    let posix = compile_hir(
        sandbox.path(),
        "only-posix",
        &format!("import POSIX\n{MAIN}"),
        EnvironmentProfile::HostedNativeTest,
    );
    assert_activated_roles(
        &posix,
        &[
            EnvironmentModuleRole::Core,
            EnvironmentModuleRole::UTF8,
            EnvironmentModuleRole::POSIX,
            EnvironmentModuleRole::C,
        ],
    );
    let posix_program = &posix.checked_programs()[0];
    assert_eq!(posix_program.target_facilities().carriers().count(), 4);
    assert!(posix_program
        .target_facilities()
        .carrier(TargetCarrier::CInt)
        .is_some());
    let posix_module = posix_program
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("the explicit import activates POSIX");
    let c_module = posix_program
        .environment_module(EnvironmentModuleRole::C)
        .expect("the public POSIX interface imports its C vocabulary");
    let posix_to_c = posix_program
        .module_inventory()
        .module_imports()
        .edge(posix_module.id(), c_module.id())
        .expect("POSIX should retain one exact component-to-component import");
    let import_source_ids = posix_to_c
        .provenances()
        .iter()
        .map(|provenance| match provenance {
            CheckedModuleImportProvenance::Explicit {
                module_name_span, ..
            } => module_name_span.source_id(),
            CheckedModuleImportProvenance::Automatic { .. } => {
                panic!("POSIX-to-C imports must retain only written provenance")
            }
        })
        .collect::<Vec<_>>();
    let posix_component = posix
        .embedded_environment_modules()
        .iter()
        .find(|component| component.role() == EnvironmentModuleRole::POSIX)
        .expect("the POSIX component remains embedded");
    assert_eq!(
        import_source_ids,
        [
            posix_component.public_interface_source_id(),
            posix_component
                .private_implementation()
                .expect("POSIX retains its private implementation")
                .source_id(),
        ],
        "public and private POSIX parts retain both written C-import origins",
    );

    let both = compile_hir(
        sandbox.path(),
        "both",
        &format!("import C\nimport POSIX\n{MAIN}"),
        EnvironmentProfile::HostedNativeTest,
    );
    assert_activated_roles(
        &both,
        &[
            EnvironmentModuleRole::Core,
            EnvironmentModuleRole::UTF8,
            EnvironmentModuleRole::C,
            EnvironmentModuleRole::POSIX,
        ],
    );

    let components = both.embedded_environment_modules();
    assert_eq!(components[2].name().as_str(), "C");
    assert_eq!(components[3].name().as_str(), "POSIX");
    assert_eq!(
        both.source_manager()
            .source(components[2].public_interface_source_id())
            .expect("C source should be retained")
            .name(),
        "<lace-c>",
    );
    assert_eq!(
        both.source_manager()
            .source(components[3].public_interface_source_id())
            .expect("POSIX source should be retained")
            .name(),
        "<lace-posix>",
    );
    assert_ne!(
        components[2].public_interface_source_id(),
        components[3].public_interface_source_id(),
    );
    assert_eq!(
        components[2].public_interface_module().declarations().len(),
        15,
    );
    assert_eq!(
        components[3].public_interface_module().declarations().len(),
        16,
    );

    let program = &both.checked_programs()[0];
    let c_module = program
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should receive one semantic identity");
    let posix_module = program
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("POSIX should receive one semantic identity");
    assert_eq!(
        c_module.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::C),
    );
    assert_eq!(
        posix_module.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::POSIX),
    );
    assert_ne!(c_module.id(), posix_module.id());
    assert_ne!(
        c_module.declaration_scope(),
        posix_module.declaration_scope()
    );
    assert_eq!(
        c_module
            .hir()
            .expect("C should retain semantic presentation")
            .target_carriers()
            .len(),
        3,
    );
    assert_eq!(
        c_module
            .hir()
            .expect("C should retain semantic presentation")
            .compiler_operations()
            .len(),
        5,
    );
    assert_eq!(
        posix_module
            .hir()
            .expect("POSIX should retain semantic presentation")
            .target_carriers()
            .len(),
        1,
    );
    assert_eq!(
        posix_module
            .hir()
            .expect("POSIX should retain semantic presentation")
            .compiler_operations()
            .len(),
        2,
    );
    assert!(program
        .target_facilities()
        .carrier(TargetCarrier::CInt)
        .is_some());
    assert!(program
        .target_facilities()
        .carrier(TargetCarrier::POSIXSSize)
        .is_some());
    assert!(program
        .target_facilities()
        .operation(TargetOperation::CEqual)
        .is_some());

    let primary = program.primary_module();
    for module in [c_module, posix_module] {
        let edge = program
            .module_inventory()
            .module_imports()
            .edge(primary.id(), module.id())
            .expect("each written import should create one exact direct edge");
        let [CheckedModuleImportProvenance::Explicit {
            module_name_span, ..
        }] = edge.provenances()
        else {
            panic!("C and POSIX imports should retain only written provenance");
        };
        assert_eq!(module_name_span.source_id(), both.inputs()[0].source_id());
    }
}

#[test]
fn duplicate_imports_load_one_component_and_retain_each_written_origin() {
    if !host_provides_foreign_module_shells() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("duplicate import sandbox");
    let compiled = compile_hir(
        sandbox.path(),
        "duplicates",
        &format!("import C\nimport C;\n{MAIN}"),
        EnvironmentProfile::HostedNativeTest,
    );

    assert_activated_roles(
        &compiled,
        &[
            EnvironmentModuleRole::Core,
            EnvironmentModuleRole::UTF8,
            EnvironmentModuleRole::C,
        ],
    );
    let program = &compiled.checked_programs()[0];
    let c = program
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be loaded once");
    let edge = program
        .module_inventory()
        .module_imports()
        .edge(program.primary_module().id(), c.id())
        .expect("duplicate declarations should canonicalize to one edge");
    assert_eq!(edge.provenances().len(), 2);
    assert!(edge
        .provenances()
        .iter()
        .all(|provenance| matches!(provenance, CheckedModuleImportProvenance::Explicit { .. })));
}

#[test]
fn minimal_imports_distinguish_known_unavailable_modules_from_unknown_names() {
    let sandbox = tempfile::tempdir().expect("unavailable module sandbox");
    let target_description = resolve_target(Target::Host);
    for (name, expected_message) in [
        (
            "C",
            target_description.c_abi().map_or_else(
                || {
                    format!(
                        "module `C` is unavailable for target configuration `{}`",
                        target_description.configuration()
                    )
                },
                |_| "module `C` is unavailable in the selected environment".to_owned(),
            ),
        ),
        (
            "POSIX",
            target_description.posix_abi().map_or_else(
                || {
                    format!(
                        "module `POSIX` is unavailable for target configuration `{}`",
                        target_description.configuration()
                    )
                },
                |_| "module `POSIX` is unavailable in the selected environment".to_owned(),
            ),
        ),
        ("Missing", "unknown module `Missing`".to_owned()),
    ] {
        let path = sandbox.path().join(format!("{name}.lace"));
        let source = format!("import {name}\n{MAIN}");
        fs::write(&path, &source).expect("write unavailable-import source");
        let failure = compile_source_files_with_options(
            [&path],
            CompileOptions::new(
                Target::Host,
                EnvironmentProfile::MinimalHostTest,
                EmitKind::HIR,
            ),
        )
        .expect_err("the import should fail semantic resolution");

        assert_eq!(failure.class(), CompileFailureClass::Source);
        assert_eq!(failure.domain(), CompileFailureDomain::SemanticAnalysis);
        let [diagnostic] = failure.diagnostics() else {
            panic!("the failed import should have one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
        assert_span_text(diagnostic.primary().span(), &source, name);
        assert_eq!(
            failure
                .source_manager()
                .source(diagnostic.primary().span().source_id())
                .expect("the diagnostic source should be retained")
                .name(),
            path.display().to_string(),
        );
    }
}

#[test]
fn unused_target_metadata_leaves_llvm_and_native_dependencies_unchanged() {
    if !host_provides_foreign_module_shells() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("unused-carrier native sandbox");
    let pure_path = sandbox.path().join("pure.lace");
    let imported_path = sandbox.path().join("imported.lace");
    fs::write(&pure_path, MAIN).expect("write pure source");
    fs::write(&imported_path, format!("import C\nimport POSIX\n{MAIN}"))
        .expect("write shell-importing source");

    let llvm = |path: &Path, profile| {
        compile_source_files_with_options(
            [path],
            CompileOptions::new(Target::Host, profile, EmitKind::LLVMIR),
        )
        .expect("unused target-type metadata should lower")
    };
    let minimal_pure = llvm(&pure_path, EnvironmentProfile::MinimalHostTest);
    let hosted_pure = llvm(&pure_path, EnvironmentProfile::HostedNativeTest);
    let hosted_imported = llvm(&imported_path, EnvironmentProfile::HostedNativeTest);
    let minimal_ir = minimal_pure.llvm_ir().expect("minimal LLVM text");
    let hosted_ir = hosted_pure.llvm_ir().expect("hosted LLVM text");
    let imported_ir = hosted_imported.llvm_ir().expect("imported LLVM text");

    assert_eq!(minimal_ir, hosted_ir);
    assert_eq!(hosted_ir, imported_ir);
    assert_eq!(imported_ir.matches("define ").count(), 1);
    assert!(!imported_ir.contains("declare "));
    assert!(!imported_ir.contains("call "));
    assert_activated_roles(
        &hosted_imported,
        &[
            EnvironmentModuleRole::Core,
            EnvironmentModuleRole::UTF8,
            EnvironmentModuleRole::C,
            EnvironmentModuleRole::POSIX,
        ],
    );
    let environment = hosted_imported.resolved_environment();
    assert!(environment.required_runtime_contracts().is_empty());
    assert!(environment.runtime_provider_selections().is_empty());
    assert!(environment.profile_prefix_native_inputs().is_empty());
    assert!(environment.profile_suffix_native_inputs().is_empty());

    let output_path = sandbox.path().join("program");
    let failure = compile_source_files_with_options(
        [&imported_path],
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
    .expect_err("the deliberate missing artifact should stop before process invocation");
    let link = failure
        .executable_link_failure()
        .expect("the failure should retain typed link evidence");
    assert!(link.profile_prefix_native_inputs().is_empty());
    assert_eq!(link.artifact_native_inputs().len(), 2);
    assert!(link.profile_suffix_native_inputs().is_empty());
    assert!(link.reachable_foreign_symbols().is_empty());
}

#[test]
fn virtual_looking_user_source_cannot_forge_c_component_provenance() {
    if !host_provides_foreign_module_shells() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("C provenance sandbox");
    let path = sandbox.path().join("<lace-c>.lace");
    fs::write(&path, "import C\n").expect("write virtual-looking primary source");
    let compiled = compile_source_files_with_options(
        [&path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::HostedNativeTest,
            EmitKind::HIR,
        ),
    )
    .expect("virtual spelling should not affect provenance");
    let program = &compiled.checked_programs()[0];
    let c = program
        .environment_module(EnvironmentModuleRole::C)
        .expect("the genuine C component should be activated");
    assert_eq!(
        c.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::C),
    );
    assert_eq!(
        program.primary_module().provenance(),
        CheckedModuleProvenance::PrimarySource,
    );
    assert_ne!(c.id(), program.primary_module().id());
    assert_ne!(
        compiled.embedded_environment_modules()[1].public_interface_source_id(),
        compiled.inputs()[0].source_id(),
    );
}

#[test]
fn empty_user_source_remains_primary_and_does_not_activate_optional_modules() {
    let sandbox = tempfile::tempdir().expect("empty primary sandbox");
    let compiled = compile_hir(
        sandbox.path(),
        "empty",
        "",
        EnvironmentProfile::HostedNativeTest,
    );

    assert_activated_roles(
        &compiled,
        &[EnvironmentModuleRole::Core, EnvironmentModuleRole::UTF8],
    );
    let program = &compiled.checked_programs()[0];
    assert_eq!(
        program.primary_module().provenance(),
        CheckedModuleProvenance::PrimarySource,
    );
    assert!(program
        .environment_module(EnvironmentModuleRole::C)
        .is_none());
    assert!(program
        .environment_module(EnvironmentModuleRole::POSIX)
        .is_none());
    assert!(program.primary_module().source_chunks().is_empty());
}

fn compile_hir(
    directory: &Path,
    stem: &str,
    source: &str,
    profile: EnvironmentProfile,
) -> lace_driver::CompileResult {
    let path = directory.join(format!("{stem}.lace"));
    fs::write(&path, source).expect("write driver contract source");
    compile_source_files_with_options(
        [&path],
        CompileOptions::new(Target::Host, profile, EmitKind::HIR),
    )
    .unwrap_or_else(|failure| panic!("{stem} should compile: {failure}"))
}

fn assert_activated_roles(
    compiled: &lace_driver::CompileResult,
    expected: &[EnvironmentModuleRole],
) {
    assert_eq!(
        compiled
            .embedded_environment_modules()
            .iter()
            .map(|component| component.role())
            .collect::<Vec<_>>(),
        expected,
    );
}

fn assert_span_text(span: Span, source: &str, expected: &str) {
    let start = span.start().offset();
    let end = span.end().offset();
    assert_eq!(&source[start..end], expected);
}
