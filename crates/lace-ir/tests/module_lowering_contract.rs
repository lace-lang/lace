//! Contracts for preserving semantic module roles across generic lowering.
//!
//! Dependency HIR must be preindexed so calls and types can reach it, but only
//! primary-source HIR is presentation and root-discovery input. Binding origin
//! retains the environment role independently of either property.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{plan_monomorphic_specializations, GenericLIRBindingOrigin};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::SourceManager;

const C_CARRIERS: &str = "target(c_int) type Int;\n\
                          target(c_size) type Size;\n\
                          target(c_raw_pointer) type RawPtr;\n\
                          target(c_pointer) type Ptr<T>;\n\
                          target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn environment_hir_is_a_hidden_dependency_with_typed_binding_origin() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let environment = parse_plain_module(
        &mut sources,
        "environment-c.lace",
        [
            C_CARRIERS,
            "struct Carrier { let value: Int32 }\n\
         func main() -> Int32 { return 1 }\n\
         func environment_helper(value: Int32) -> Int32 { return value }\n",
        ]
        .concat(),
    )
    .expect("the environment fixture should parse");
    let primary = parse_plain_module(
        &mut sources,
        "primary.lace",
        "struct Carrier { let value: Int32 }\n\
         func main() -> Int32 { return 0 }\n",
    )
    .expect("the primary fixture should parse");
    let environment_chunks = [ModuleSyntaxInput::new(0, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &environment_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect("both sibling modules should check");

    let lowered = lace_ir::lower_checked_program(&checked)
        .expect("the structured semantic program should lower");

    assert_eq!(
        lowered.modules().len(),
        1,
        "only primary HIR becomes generic-LIR presentation",
    );
    assert!(lowered.bindings().iter().any(|binding| matches!(
        binding.origin(),
        GenericLIRBindingOrigin::Environment {
            role: EnvironmentModuleRole::C,
            ..
        }
    )));
    let carrier_definitions = lowered
        .struct_definitions()
        .iter()
        .filter(|definition| {
            let declaration = lowered
                .declaration(definition.declaration())
                .expect("a nominal definition should resolve its declaration");
            lowered
                .binding(declaration.binding())
                .expect("a nominal declaration should resolve its binding")
                .name()
                .text()
                == Some("Carrier")
        })
        .collect::<Vec<_>>();
    assert_eq!(carrier_definitions.len(), 2);
    assert_ne!(carrier_definitions[0].id(), carrier_definitions[1].id());
    let origins = carrier_definitions
        .iter()
        .map(|definition| {
            let declaration = lowered
                .declaration(definition.declaration())
                .expect("a retained carrier definition should resolve its declaration");
            lowered
                .binding(declaration.binding())
                .expect("a retained carrier declaration should resolve its binding")
                .origin()
        })
        .collect::<Vec<_>>();
    assert!(origins.iter().any(|origin| matches!(
        origin,
        GenericLIRBindingOrigin::Environment {
            role: EnvironmentModuleRole::C,
            ..
        }
    )));
    assert!(origins
        .iter()
        .any(|origin| matches!(origin, GenericLIRBindingOrigin::PrimarySource { .. })));
    assert_eq!(
        lowered.modules()[0].structs().len(),
        1,
        "only the primary same-named nominal is presentation membership",
    );
    let presented_names = lowered.modules()[0]
        .bindings()
        .iter()
        .filter_map(|binding| {
            lowered
                .binding(*binding)
                .and_then(|binding| binding.name().text())
        })
        .collect::<Vec<_>>();
    assert_eq!(
        presented_names
            .iter()
            .filter(|name| **name == "main")
            .count(),
        1,
        "an environment main remains a hidden dependency rather than an executable root",
    );
    let plan = plan_monomorphic_specializations(&lowered)
        .expect("only the primary main should form a valid closed root plan");
    let [root] = plan.roots() else {
        panic!("exactly one primary-source main should be reserved as a root");
    };
    let instance = plan
        .instance(*root)
        .expect("the root identity should resolve in its plan");
    let function = lowered
        .function(instance.key().template())
        .expect("the root template should resolve in generic LIR");
    let declaration = lowered
        .declaration(function.declaration())
        .expect("the root function should resolve its declaration");
    assert!(matches!(
        lowered
            .binding(declaration.binding())
            .expect("the root declaration should resolve its binding")
            .origin(),
        GenericLIRBindingOrigin::PrimarySource { .. }
    ));
}
