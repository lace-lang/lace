//! Driver contracts for the compiler-distributed automatic Core module.
//!
//! These tests observe the complete public pipeline rather than constructing
//! semantic input by hand. They prove that profile policy activates the
//! ordinary Core and UTF8 components with exact automatic edges, qualified
//! `Result` uses reach checked HIR and Generic LIR through Core's declaration
//! identities, and unused Core vocabulary creates no native or environment
//! dependency root.

use std::fs;

use lace_driver::{
    compile_source_files_with_options, CompileOptions, EmitKind, EnvironmentModuleRole,
    EnvironmentProfile,
};
use lace_ir::{plan_monomorphic_specializations, GenericLIRBindingOrigin};
use lace_sema::{CheckedModuleImportProvenance, CheckedModuleProvenance};
use lace_target::Target;

const QUALIFIED_RESULT_SOURCE: &str = "func success() -> Core.Result<Int32, Bool> {\n\
         return Core.Result<Int32, Bool>.Success(7)\n\
     }\n\
     func failure() -> Core.Result<Int32, Bool> {\n\
         return Core.Result<Int32, Bool>.Failure(false)\n\
     }\n\
     func inspect(value: Core.Result<Int32, Bool>) -> Int32 {\n\
         return match value {\n\
         case .Success(let result): result\n\
         case .Failure(_): 0\n\
         }\n\
     }\n";

const INERT_PRIMARY_SOURCE: &str = "func main() -> Int32\n{\n    return 0\n}\n";

#[test]
fn driver_retains_activated_core_and_utf8_components_with_exact_automatic_edges() {
    let sandbox = tempfile::tempdir().expect("automatic-core driver sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, QUALIFIED_RESULT_SOURCE).expect("write no-import Lace source");

    let compiled = compile_source_files_with_options(
        [&source_path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::HIR,
        ),
    )
    .expect("the minimal profile should activate and check its automatic core");

    let [component, utf8_component] = compiled.embedded_environment_modules() else {
        panic!("the profile should activate Core and UTF8 environment components");
    };
    assert_eq!(component.role(), EnvironmentModuleRole::Core);
    assert_eq!(component.name().as_str(), "Core");
    let component_source = compiled
        .source_manager()
        .source(component.public_interface_source_id())
        .expect("the compile result should retain the component source");
    assert_eq!(component_source.name(), "<lace-core>");
    assert!(component_source
        .text()
        .as_str()
        .contains("enum Result<Value, Error>"));
    assert!(!component_source.text().as_str().contains("func answer"));
    assert_eq!(component.public_interface_source_id().index(), 2);
    assert_eq!(utf8_component.role(), EnvironmentModuleRole::UTF8);
    assert_eq!(utf8_component.name().as_str(), "UTF8");
    assert_eq!(utf8_component.public_interface_source_id().index(), 3);
    assert_eq!(compiled.inputs()[0].source_id().index(), 4);

    let [checked] = compiled.checked_programs() else {
        panic!("one input should produce one semantic program");
    };
    let core = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the activated component should have one exact module identity");
    let utf8 = checked
        .environment_module(EnvironmentModuleRole::UTF8)
        .expect("the UTF8 alias namespace should have one exact module identity");
    assert_eq!(
        core.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::Core)
    );
    let primary = checked.primary_module();
    let edge = checked
        .module_inventory()
        .module_imports()
        .edge(primary.id(), core.id())
        .expect("automatic policy should become a checked direct edge");
    assert_eq!(edge.module_name().as_str(), "Core");
    assert_eq!(
        edge.provenances(),
        &[CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::Core,
        }]
    );
    let utf8_edge = checked
        .module_inventory()
        .module_imports()
        .edge(primary.id(), utf8.id())
        .expect("automatic policy should import UTF8 directly");
    assert_eq!(utf8_edge.module_name().as_str(), "UTF8");
    assert_eq!(
        utf8_edge.provenances(),
        &[CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::UTF8,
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
            utf8.id(),
            primary.id(),
        ]
    );
}

#[test]
fn qualified_result_reaches_generic_lir_with_ordinary_environment_provenance() {
    let sandbox = tempfile::tempdir().expect("automatic-core LIR sandbox");
    let source_path = sandbox.path().join("result.lace");
    fs::write(&source_path, QUALIFIED_RESULT_SOURCE).expect("write qualified Result source");

    let compiled = compile_source_files_with_options(
        [&source_path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::LIR,
        ),
    )
    .expect("qualified Result construction and matching should lower");
    let [program] = compiled
        .lowered_programs()
        .expect("LIR emission should retain one generic program")
    else {
        panic!("one input should produce one generic program");
    };
    let result = program
        .enum_definitions()
        .iter()
        .find(|definition| {
            let declaration = program
                .declaration(definition.declaration())
                .expect("the Result declaration should belong to its program");
            matches!(
                program
                    .binding(declaration.binding())
                    .expect("the Result binding should belong to its program")
                    .origin(),
                GenericLIRBindingOrigin::Environment {
                    role: EnvironmentModuleRole::Core,
                    ..
                }
            )
        })
        .expect("Core.Result should publish one ordinary environment enum template");
    let [success, failure] = result.cases() else {
        panic!("Core.Result should retain its two source cases");
    };

    assert_eq!(success.name(), "Success");
    assert_eq!(failure.name(), "Failure");
    assert_eq!(success.payload().len(), 1);
    assert_eq!(failure.payload().len(), 1);
    assert_eq!(success.payload()[0].external_label(), None);
    assert_eq!(failure.payload()[0].external_label(), None);
    let dump = compiled
        .lir_dump()
        .expect("LIR emission should retain its diagnostic presentation");
    for expected in [
        "construct case Result.Success",
        "construct case Result.Failure",
        "switch_enum",
        "case Result.Success",
        "case Result.Failure",
    ] {
        assert!(dump.contains(expected), "missing `{expected}` in:\n{dump}");
    }
}

#[test]
fn unused_result_is_inert_through_planning_native_lowering_and_profile_inventories() {
    let sandbox = tempfile::tempdir().expect("automatic-core inertness sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, INERT_PRIMARY_SOURCE).expect("write source that leaves Result unused");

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
                "profile `{}` should compile with an unused Core.Result: {error}",
                profile.name()
            )
        });
        let [generic] = compiled
            .lowered_programs()
            .expect("object emission should retain one generic program")
        else {
            panic!("one input should produce one generic program");
        };
        let plan = plan_monomorphic_specializations(generic)
            .expect("unused Result metadata should permit a finite plan");
        let [monomorphic] = compiled
            .monomorphic_programs()
            .expect("object emission should retain one sealed program")
        else {
            panic!("one input should produce one sealed program");
        };

        assert_eq!(
            generic.enum_definitions().len(),
            2,
            "checked Core.Result and IntegerConversionError remain inert Generic-LIR metadata",
        );
        assert_eq!(plan.roots().len(), 1);
        assert_eq!(plan.instances().len(), 1);
        assert!(plan.enum_instances().is_empty());
        assert!(plan.struct_instances().is_empty());
        assert!(plan.foreign_functions().is_empty());
        assert!(plan.compiler_operations().is_empty());
        assert!(plan.external_callables().is_empty());
        assert!(monomorphic.enum_definitions().is_empty());
        assert!(monomorphic.struct_definitions().is_empty());
        assert_eq!(monomorphic.functions().len(), 1);
        assert!(monomorphic.reachable_external_callables().is_empty());
        assert!(monomorphic.reachable_foreign_symbol_contracts().is_empty());
        assert!(
            compiled.object().is_some_and(|object| !object.is_empty()),
            "object emission should produce native bytes",
        );
        assert!(compiled.reachable_foreign_symbols().is_empty());
        assert_eq!(compiled.embedded_environment_modules().len(), 2);

        let environment = compiled.resolved_environment();
        assert!(environment.required_runtime_contracts().is_empty());
        assert!(environment.runtime_provider_selections().is_empty());
        assert!(environment.profile_prefix_native_inputs().is_empty());
        assert!(environment.profile_suffix_native_inputs().is_empty());
    }

    let llvm = compile_source_files_with_options(
        [&source_path],
        CompileOptions::new(
            Target::Host,
            EnvironmentProfile::MinimalHostTest,
            EmitKind::LLVMIR,
        ),
    )
    .expect("unused Result should not block LLVM lowering")
    .llvm_ir()
    .expect("LLVM emission should retain text")
    .to_owned();
    assert_eq!(llvm.matches("define ").count(), 1);
    assert!(!llvm.contains("declare "));
    assert!(!llvm.contains("Result"));
}

#[test]
fn a_virtual_looking_user_filename_cannot_forge_environment_provenance() {
    let sandbox = tempfile::tempdir().expect("automatic-core provenance sandbox");
    let source_path = sandbox.path().join("<lace-core>.lace");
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
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the genuine environment component should remain distinct");
    let primary = checked.primary_module();

    assert_eq!(
        core.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::Core)
    );
    assert_eq!(primary.provenance(), CheckedModuleProvenance::PrimarySource);
    assert_ne!(core.id(), primary.id());
    assert_ne!(core.declaration_scope(), primary.declaration_scope());
    assert_ne!(
        compiled.embedded_environment_modules()[0].public_interface_source_id(),
        compiled.inputs()[0].source_id(),
    );
}
