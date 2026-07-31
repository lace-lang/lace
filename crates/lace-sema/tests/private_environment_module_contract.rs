//! Public/private composition contracts for one compiler environment module.
//!
//! An environment module may need a repository-owned declaration to implement
//! its public operations without making that declaration part of client
//! vocabulary. These tests describe that distinction at sema's structured
//! module-input boundary. The public and private parts share one logical module
//! and one internal namespace; the checked export inventory and qualified
//! client lookup contain only declarations from the public part.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, dump_hir_module, EnvironmentModuleRole,
    EnvironmentModuleSourcePartRole, EnvironmentModuleSyntaxInput, HIRDeclaration,
    KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
    ParsedScrapSyntaxInput, PreludeSyntaxInput, SemanticProgramCheckError, SemanticProgramInput,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const POSIX_SOURCE: &str = include_str!("../../../stdlib/posix.lace");

#[test]
fn private_part_implements_public_wrapper_without_entering_exports() {
    let checked = check_posix_parts(
        "func public_wrapper(value: Int32) -> Int32\n\
         {\n\
             return hidden_increment(value)\n\
         }\n\
         func public_overload(value: Int32) -> Int32\n\
         {\n\
             return value\n\
         }\n",
        "func hidden_increment(value: Int32) -> Int32\n\
         {\n\
             return value\n\
         }\n\
         func public_overload(value: Bool) -> Int32\n\
         {\n\
             if value { return 7 }\n\
             return 9\n\
         }\n\
         func exercise_private_overload() -> Int32\n\
         {\n\
             return public_overload(true)\n\
         }\n\
         foreign(\"C\", symbol: \"lace_private_hir_contract\")\n\
         unsafe func hidden_foreign();\n",
        "import POSIX\n\
         func main() -> Int32\n\
         {\n\
             return POSIX.public_wrapper(4)\n\
         }\n",
    )
    .expect("same-module bodies should resolve private implementation declarations");
    let posix = checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("the fixture activates POSIX");

    assert_eq!(posix.source_chunks().len(), 2);
    assert_eq!(
        posix.source_chunks()[0].part_role(),
        Some(EnvironmentModuleSourcePartRole::PublicInterface),
    );
    assert_eq!(
        posix.source_chunks()[1].part_role(),
        Some(EnvironmentModuleSourcePartRole::PrivateImplementation),
    );

    let declarations = checked.declarations();
    let exported_names = posix
        .exported_declarations()
        .iter()
        .map(|declaration| {
            declarations
                .binding_for_reference(*declaration)
                .and_then(|binding| binding.name().text())
                .expect("an exported declaration has a written name")
        })
        .collect::<Vec<_>>();
    assert!(exported_names.contains(&"public_wrapper"));
    assert_eq!(
        exported_names
            .iter()
            .filter(|name| **name == "public_overload")
            .count(),
        1,
        "a private same-name function must not join the public overload inventory",
    );
    assert!(!exported_names.contains(&"hidden_increment"));
    assert!(!exported_names.contains(&"exercise_private_overload"));
    assert!(!exported_names.contains(&"hidden_foreign"));

    let hidden = posix
        .hir()
        .expect("environment source retains HIR")
        .declarations()
        .iter()
        .find_map(|declaration| {
            let function = match declaration {
                HIRDeclaration::Function(function) => function,
                HIRDeclaration::Generic(generic) => {
                    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
                        return None;
                    };
                    function
                }
            };
            (function.name() == "hidden_increment").then_some(function)
        })
        .expect("private declarations remain in the module's executable HIR");
    let hidden_binding = declarations
        .content(hidden.declaration_content())
        .expect("the private HIR function retains declaration content")
        .binding();
    assert_eq!(
        declarations.environment_source_part_role(hidden_binding),
        Some(EnvironmentModuleSourcePartRole::PrivateImplementation),
    );
    let hir_dump = dump_hir_module(&checked, posix.hir().expect("the POSIX module retains HIR"));
    assert!(
        hir_dump.contains("private implementation source\n  function hidden_increment"),
        "HIR presentation should identify declarations from the private source part",
    );
    assert!(
        hir_dump.contains(
            "private implementation source\n  unsafe foreign function hidden_foreign \
             [c symbol: \"lace_private_hir_contract\"]",
        ),
        "foreign HIR must use the same private-source annotation as ordinary declarations:\n{hir_dump}",
    );
}

#[test]
fn qualified_client_lookup_cannot_name_a_private_declaration() {
    let error = check_posix_parts(
        "func public_wrapper(value: Int32) -> Int32 { return hidden_increment(value) }\n",
        "func hidden_increment(value: Int32) -> Int32 { return value }\n",
        "import POSIX\n\
         func main() -> Int32\n\
         {\n\
             return POSIX.hidden_increment(4)\n\
         }\n",
    )
    .expect_err("a client import must expose no private declaration candidate");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the fixture has valid structured component input");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("private client lookup should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "module `POSIX` has no direct member `hidden_increment`",
    );
    assert!(
        diagnostic.secondary_labels().is_empty(),
        "the diagnostic must not reveal a private declaration location",
    );
}

#[test]
fn public_and_private_non_function_names_share_one_internal_namespace() {
    let error = check_posix_parts(
        "alias Collision = Int32;\n",
        "alias Collision = Bool;\n",
        "import POSIX\nfunc main() -> Int32 { return 0 }\n",
    )
    .expect_err("private implementation declarations share the module namespace");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the fixture has valid structured component input");
    };

    assert!(error
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "duplicate declaration `Collision`"));
}

#[test]
fn private_parts_cannot_silently_contribute_provider_semantics() {
    let error = check_posix_parts(
        "interface Marker {}\n",
        "implement Marker for Int32 {}\n",
        "import POSIX\nfunc main() -> Int32 { return 0 }\n",
    )
    .expect_err("private conformances must not enter an importing module's provider closure");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the fixture has valid structured component input");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "private environment source cannot contribute provider declarations"
    }));
}

fn check_posix_parts(
    appended_public: &str,
    private_implementation: &str,
    primary_source: &str,
) -> Result<lace_sema::CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    // Public/private composition is tested with the complete Core source, so
    // retain the standard prelude available to ordinary Core bodies.
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<contract-core>", CORE_SOURCE)
        .expect("the Core component fixture should parse");
    let public_source = format!("{POSIX_SOURCE}\n{appended_public}");
    let public = parse_plain_module(&mut sources, "<contract-posix>", public_source)
        .expect("the public POSIX component fixture should parse");
    let private = parse_plain_module(
        &mut sources,
        "<contract-posix-implementation>",
        private_implementation,
    )
    .expect("the private POSIX component fixture should parse");
    let primary = parse_plain_module(&mut sources, "application.lace", primary_source)
        .expect("the primary fixture should parse");

    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let public_chunks = [ModuleSyntaxInput::new(0, public.module())];
    let private_chunks = [ModuleSyntaxInput::new(0, private.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::Core,
            LogicalModuleSyntaxInput::new("Core", &core_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &public_chunks),
        )
        .with_private_implementation_chunks(&private_chunks),
    ];
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available = [EnvironmentModuleRole::Core, EnvironmentModuleRole::POSIX];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
}
