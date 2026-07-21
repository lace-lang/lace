//! Black-box semantic contracts for an automatically imported core module.
//!
//! Automatic import is profile policy expressed as an ordinary checked module
//! edge. It must resolve a qualified call to the exact environment-owned
//! declaration without flattening that declaration into primary lexical scope
//! or granting the component bootstrap authority.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedModuleImportProvenance, DeclRef, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, HIRDeclaration, HIRExpression, HIRFunction, HIRModule,
    HIRStatement, KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    SemanticProgramInput, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

#[test]
fn automatic_core_policy_resolves_an_exact_qualified_call_without_lexical_injection() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude should parse");
    let core = parse_plain_module(
        &mut sources,
        "<lace-test-core>",
        "func answer() -> Int32 { return 17 }\n",
    )
    .expect("the ordinary test core should parse");
    let primary = parse_plain_module(
        &mut sources,
        "automatic-core-primary.lace",
        "func main() -> Int32 { return TestCore.answer() }\n",
    )
    .expect("the no-import primary source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::TestCore,
        LogicalModuleSyntaxInput::new("TestCore", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::TestCore,
        "TestCore",
    )];
    let roles = [EnvironmentModuleRole::TestCore];

    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("automatic policy should make the core namespace directly visible");

    let core = checked
        .environment_module(EnvironmentModuleRole::TestCore)
        .expect("the exact automatic target should remain in the inventory");
    let primary = checked.primary_module();
    let edge = checked
        .module_inventory()
        .module_imports()
        .edge(primary.id(), core.id())
        .expect("automatic policy should create an ordinary direct edge");
    assert_eq!(edge.module_name().as_str(), "TestCore");
    assert_eq!(
        edge.provenances(),
        &[CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::TestCore,
        }]
    );
    assert_eq!(
        checked
            .module_inventory()
            .module_imports()
            .visible_module(primary.id(), "TestCore"),
        Some(core.id())
    );

    let core_hir = core.hir().expect("the core should retain ordinary HIR");
    let answer = function_named(core_hir, "answer");
    let main = function_named(
        primary.hir().expect("the primary should retain HIR"),
        "main",
    );
    let call = returned_call(main);
    assert_eq!(call.callee(), answer.declaration());
    assert_eq!(declaration_owner(&checked, call.callee()), core.id());
    assert_eq!(
        checked
            .declarations()
            .lookup(primary.declaration_scope(), "answer"),
        NameLookup::NotFound,
        "automatic import must not flatten core declarations into lexical lookup",
    );
}

fn function_named<'module>(module: &'module HIRModule, name: &str) -> &'module HIRFunction {
    module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn returned_call(function: &HIRFunction) -> &lace_sema::HIRCallExpression {
    let HIRStatement::Return(statement) = function
        .body()
        .statements()
        .last()
        .expect("the fixture function should end in a return")
    else {
        panic!("the fixture function should end in a return statement");
    };
    let mut expression = statement.expression();
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture return should contain a checked direct call");
    };
    call
}

fn declaration_owner(
    program: &lace_sema::CheckedProgram,
    declaration: DeclRef,
) -> lace_sema::ModuleID {
    program
        .declarations()
        .binding_for_reference(declaration)
        .expect("the selected declaration should remain indexed")
        .module()
}
