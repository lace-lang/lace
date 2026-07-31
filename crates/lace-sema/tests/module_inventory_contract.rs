//! Public contracts for logical module identity and semantic ownership.
//!
//! A semantic program is assembled from trusted kernel and prelude components,
//! optional compiler-selected environment components, and one primary source
//! module. Physical syntax chunks are presentation fragments of those logical
//! modules; they are not independent namespaces or output modules.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelEnvironment};
use lace_frontend_test_support::parse_plain_module;
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_semantic_program, CheckedModuleProvenance, DeclContentKind, EnvironmentModuleKind,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleName, ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramCheckError, SemanticProgramInput, SemanticProgramInputError,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{parse_resolved_declaration_scrap_reference, DeclarationSyntax, OperatorFixity};

const C_CARRIERS: &str = "target(c_int) type Int;\n\
                          target(c_size) type Size;\n\
                          target(c_raw_pointer) type RawPtr;\n\
                          target(c_pointer) type Ptr<T>;\n\
                          target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn syntax_chunks_aggregate_into_one_primary_module() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let first = parse_plain_module(
        &mut sources,
        "first.lace",
        "func first() -> Int32 { return 1 }\n",
    )
    .expect("the first module chunk should parse");
    let second = parse_plain_module(
        &mut sources,
        "second.lace",
        "func second() -> Int32 { return first() }\n",
    )
    .expect("the second module chunk should parse");
    let chunks = [
        ModuleSyntaxInput::new(3, first.module()),
        ModuleSyntaxInput::new(8, second.module()),
    ];

    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &[],
            LogicalModuleSyntaxInput::new("application", &chunks),
            ParsedScrapSyntaxInput::empty(),
        ),
    )
    .expect("both chunks should inhabit one unordered declaration scope");

    let primary = checked.primary_module();
    assert_eq!(primary.name().as_str(), "application");
    assert_eq!(primary.provenance(), CheckedModuleProvenance::PrimarySource);
    assert_eq!(primary.source_chunks().len(), 2);
    assert_eq!(primary.source_chunks()[0].code_block_index(), 3);
    assert_eq!(primary.source_chunks()[1].code_block_index(), 8);
    assert_eq!(
        primary
            .hir()
            .expect("the primary source module should retain HIR")
            .declarations()
            .len(),
        2,
        "chunk boundaries must not survive as output-module boundaries",
    );
    assert_eq!(
        checked.primary_hir_module().module(),
        checked.primary_module().id()
    );
}

#[test]
fn module_ids_are_program_owned_and_roles_are_exact() {
    let first = check_minimal("first");
    let second = check_minimal("second");
    let first_primary = first.primary_module().id();

    assert!(first.module(first_primary).is_some());
    assert!(
        second.module(first_primary).is_none(),
        "an equal arena position from another semantic program is not identity",
    );
    assert_eq!(
        first.kernel_module().provenance(),
        CheckedModuleProvenance::Kernel
    );
    assert_eq!(
        first.primary_module().provenance(),
        CheckedModuleProvenance::PrimarySource
    );
}

#[test]
fn provider_closures_are_owner_qualified_and_derive_exact_scope_contexts() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude should parse");
    let environment = parse_plain_module(&mut sources, "provider-c.lace", C_CARRIERS)
        .expect("the complete environment module should parse");
    let primary = parse_plain_module(
        &mut sources,
        "provider-primary.lace",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect("the primary provider fixture should parse");
    let environment_chunks = [ModuleSyntaxInput::new(0, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &environment_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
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
    .expect("the provider-closure fixture should check");

    let inventory = checked.module_inventory();
    let closures = inventory.provider_closures();
    let prelude = checked
        .prelude_module()
        .expect("the fixture supplies the standard prelude");
    let environment = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("the fixture activates the C environment");
    let primary = checked.primary_module();
    let prelude_closure = closures
        .closure_for_module(prelude.id())
        .expect("the prelude should own a provider closure");
    let environment_closure = closures
        .closure_for_module(environment.id())
        .expect("the environment should own a provider closure");
    let primary_closure = closures
        .closure_for_module(primary.id())
        .expect("the primary should own a provider closure");

    assert_eq!(prelude_closure.id().index(), 0);
    assert_eq!(environment_closure.id().index(), 1);
    assert_eq!(primary_closure.id().index(), 2);
    assert_eq!(prelude_closure.provider_modules(), [prelude.id()]);
    assert_eq!(
        environment_closure.provider_modules(),
        [prelude.id(), environment.id()],
    );
    assert_eq!(
        primary_closure.provider_modules(),
        [prelude.id(), primary.id()],
    );
    assert!(closures
        .closure_for_module(checked.kernel_module().id())
        .is_none());

    let NameLookup::Unique(main) = checked
        .declarations()
        .lookup_direct(primary.declaration_scope(), "main")
    else {
        panic!("the primary main declaration should resolve directly");
    };
    let DeclContentKind::Function(main) = checked
        .declarations()
        .content(main.declaration().content())
        .expect("the main declaration should retain content")
        .kind()
    else {
        panic!("the main declaration should retain function content");
    };
    let context = checked
        .provider_visibility_context(main.body_scope())
        .expect("a nested primary scope should derive provider visibility");
    assert_eq!(context.lexical_scope(), main.body_scope());
    assert_eq!(context.module_closure(), primary_closure.id());

    let foreign = check_minimal("foreign");
    let foreign_closure = foreign
        .module_inventory()
        .provider_closures()
        .closure_for_module(foreign.primary_module().id())
        .expect("the foreign primary should own a provider closure");
    assert!(closures.closure(foreign_closure.id()).is_none());
    assert!(checked
        .provider_visibility_context(foreign.module_scope())
        .is_none());
}

#[test]
fn environment_catalog_and_availability_are_retained_without_activation() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(
        &mut sources,
        "catalog-primary.lace",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect("the catalog fixture should parse");
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &[],
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect("source-free catalog and availability should not activate a module");

    assert_eq!(
        checked.module_inventory().known_environment_modules(),
        catalog,
    );
    assert_eq!(
        checked.module_inventory().available_environment_modules(),
        available,
    );
    assert!(checked
        .module_inventory()
        .automatic_environment_imports()
        .is_empty());
    assert!(checked
        .environment_module(EnvironmentModuleRole::C)
        .is_none());
    assert_eq!(
        EnvironmentModuleRole::Core.kind(),
        EnvironmentModuleKind::Core
    );
    assert_eq!(
        EnvironmentModuleRole::C.kind(),
        EnvironmentModuleKind::Foreign
    );
    assert_eq!(
        EnvironmentModuleRole::POSIX.kind(),
        EnvironmentModuleKind::Platform,
    );
}

#[test]
fn automatic_import_policy_creates_one_checked_primary_edge() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let environment = parse_plain_module(&mut sources, "automatic-c.lace", C_CARRIERS)
        .expect("the complete C component should parse");
    let primary = parse_plain_module(&mut sources, "automatic-primary.lace", "")
        .expect("the empty primary should parse");
    let environment_chunks = [ModuleSyntaxInput::new(0, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &environment_chunks),
    )];

    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available)
        .with_automatic_environment_imports(&available),
    )
    .expect("automatic policy should resolve to the activated exact module");

    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("the automatic target should remain active");
    assert_eq!(
        checked
            .module_inventory()
            .module_imports()
            .visible_module(checked.primary_module().id(), "C"),
        Some(c.id()),
    );
    assert_eq!(
        checked.module_inventory().automatic_environment_imports(),
        available,
    );
}

#[test]
fn malformed_component_inventories_return_typed_integration_errors() {
    let empty_chunks = [];
    let primary = || LogicalModuleSyntaxInput::new("application", &empty_chunks);
    let known_c = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let activated_chunks = [];
    let duplicate_activated = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &activated_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &activated_chunks),
        ),
    ];
    let available_c = [EnvironmentModuleRole::C];
    assert_eq!(
        SemanticProgramInput::new(
            None,
            &duplicate_activated,
            primary(),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_c)
        .with_available_environment_modules(&available_c)
        .validate(),
        Err(SemanticProgramInputError::DuplicateActivatedRole {
            role: EnvironmentModuleRole::C,
        }),
    );

    let duplicate_available = [EnvironmentModuleRole::C, EnvironmentModuleRole::C];
    assert_eq!(
        SemanticProgramInput::new(None, &[], primary(), ParsedScrapSyntaxInput::empty())
            .with_known_environment_modules(&known_c)
            .with_available_environment_modules(&duplicate_available)
            .validate(),
        Err(SemanticProgramInputError::DuplicateAvailableRole {
            role: EnvironmentModuleRole::C,
        }),
    );

    let duplicate_known_role = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "OtherC"),
    ];
    assert!(matches!(
        SemanticProgramInput::new(None, &[], primary(), ParsedScrapSyntaxInput::empty())
            .with_known_environment_modules(&duplicate_known_role)
            .validate(),
        Err(SemanticProgramInputError::DuplicateKnownRole {
            role: EnvironmentModuleRole::C,
        })
    ));

    let duplicate_known_name = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "Shared"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "Shared"),
    ];
    assert_eq!(
        SemanticProgramInput::new(None, &[], primary(), ParsedScrapSyntaxInput::empty())
            .with_known_environment_modules(&duplicate_known_name)
            .validate(),
        Err(SemanticProgramInputError::DuplicateKnownName {
            name: "Shared".to_owned(),
            first_role: EnvironmentModuleRole::C,
            duplicate_role: EnvironmentModuleRole::POSIX,
        }),
    );

    let activated_c = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &activated_chunks),
    )];
    assert_eq!(
        SemanticProgramInput::new(
            None,
            &activated_c,
            primary(),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_c)
        .validate(),
        Err(SemanticProgramInputError::ActivatedRoleUnavailable {
            role: EnvironmentModuleRole::C,
        }),
    );

    let wrong_name = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("NotC", &activated_chunks),
    )];
    assert_eq!(
        SemanticProgramInput::new(
            None,
            &wrong_name,
            primary(),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_c)
        .with_available_environment_modules(&available_c)
        .validate(),
        Err(SemanticProgramInputError::ActivatedNameMismatch {
            role: EnvironmentModuleRole::C,
            known_name: ModuleName::new("C"),
            activated_name: ModuleName::new("NotC"),
        }),
    );

    let duplicate_automatic = [EnvironmentModuleRole::C, EnvironmentModuleRole::C];
    assert_eq!(
        SemanticProgramInput::new(None, &[], primary(), ParsedScrapSyntaxInput::empty())
            .with_known_environment_modules(&known_c)
            .with_available_environment_modules(&available_c)
            .with_automatic_environment_imports(&duplicate_automatic)
            .validate(),
        Err(SemanticProgramInputError::DuplicateAutomaticImportRole {
            role: EnvironmentModuleRole::C,
        }),
    );

    let unavailable_automatic = [EnvironmentModuleRole::POSIX];
    assert_eq!(
        SemanticProgramInput::new(None, &[], primary(), ParsedScrapSyntaxInput::empty())
            .with_known_environment_modules(&known_c)
            .with_automatic_environment_imports(&unavailable_automatic)
            .validate(),
        Err(SemanticProgramInputError::AutomaticImportRoleUnavailable {
            role: EnvironmentModuleRole::POSIX,
        }),
    );

    let unknown_available = [EnvironmentModuleRole::POSIX];
    assert_eq!(
        SemanticProgramInput::new(None, &[], primary(), ParsedScrapSyntaxInput::empty())
            .with_known_environment_modules(&known_c)
            .with_available_environment_modules(&unknown_available)
            .validate(),
        Err(SemanticProgramInputError::AvailableRoleUnknown {
            role: EnvironmentModuleRole::POSIX,
        }),
    );
}

#[test]
fn one_environment_source_cannot_claim_public_and_private_part_roles() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let shared = parse_plain_module(
        &mut sources,
        "shared-component.lace",
        "func helper() -> Int32 { return 0 }\n",
    )
    .expect("the shared physical fixture should parse");
    let public_chunks = [ModuleSyntaxInput::new(0, shared.module())];
    let private_chunks = [ModuleSyntaxInput::new(1, shared.module())];
    let environment = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &public_chunks),
    )
    .with_private_implementation_chunks(&private_chunks)];
    let known = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let available = [EnvironmentModuleRole::Core];
    let primary_chunks = [];

    let error = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&available),
    )
    .expect_err("malformed source-part identity must fail before declaration indexing");
    let SemanticProgramCheckError::InvalidInput(error) = error else {
        panic!("source-part identity is structured integration input, not Lace source");
    };
    assert_eq!(
        error,
        SemanticProgramInputError::ConflictingEnvironmentSourcePartRoles {
            source: shared.source_id(),
            public_role: EnvironmentModuleRole::Core,
            private_role: EnvironmentModuleRole::Core,
        },
    );
}

#[test]
fn environment_and_primary_modules_are_siblings_beneath_the_prelude() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let environment = parse_plain_module(
        &mut sources,
        "environment-c.lace",
        [
            C_CARRIERS,
            "func identity(value: Int32) -> Int32 { return value }\n",
        ]
        .concat(),
    )
    .expect("the environment fixture should parse");
    let primary = parse_plain_module(
        &mut sources,
        "primary.lace",
        "func identity(value: Int32) -> Int32 { return value }\n",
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
    .expect("same-named declarations in sibling modules must not redeclare each other");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("the selected environment component should be present");
    let primary = checked.primary_module();
    let declarations = checked.declarations();

    assert_eq!(
        c.provenance(),
        CheckedModuleProvenance::Environment(EnvironmentModuleRole::C)
    );
    assert_eq!(c.source_chunks().len(), 1);
    assert_eq!(c.source_chunks()[0].code_block_index(), 0);
    assert_eq!(c.source_chunks()[0].span(), environment.module().span());
    assert_ne!(c.declaration_scope(), primary.declaration_scope());
    assert_eq!(
        declarations
            .scope(c.declaration_scope())
            .expect("the environment root scope should resolve")
            .parent(),
        declarations
            .scope(primary.declaration_scope())
            .expect("the primary root scope should resolve")
            .parent(),
        "environment and primary roots should share the prelude as parent",
    );
    let NameLookup::Unique(c_identity) =
        declarations.lookup_direct(c.declaration_scope(), "identity")
    else {
        panic!("the environment identity declaration should resolve directly");
    };
    let NameLookup::Unique(primary_identity) =
        declarations.lookup_direct(primary.declaration_scope(), "identity")
    else {
        panic!("the primary identity declaration should resolve directly");
    };
    assert_eq!(
        declarations
            .binding_for_reference(c_identity.declaration())
            .expect("the environment declaration should retain provenance")
            .module(),
        c.id(),
    );
    assert_eq!(
        declarations
            .binding_for_reference(primary_identity.declaration())
            .expect("the primary declaration should retain provenance")
            .module(),
        primary.id(),
    );
}

#[test]
fn sibling_modules_do_not_resolve_each_others_declarations_without_imports() {
    for (environment_text, primary_text, missing_name) in [
        (
            "func environment_only() -> Int32 { return 1 }\n",
            "func use_environment() -> Int32 { return environment_only() }\n",
            "environment_only",
        ),
        (
            "func use_primary() -> Int32 { return primary_only() }\n",
            "func primary_only() -> Int32 { return 1 }\n",
            "primary_only",
        ),
    ] {
        let error = check_c_environment(environment_text, primary_text)
            .expect_err("a sibling declaration requires an explicit import edge");
        assert_eq!(
            error
                .diagnostics()
                .iter()
                .map(|diagnostic| diagnostic.message())
                .collect::<Vec<_>>(),
            [format!("unknown name `{missing_name}`")],
        );
    }
}

#[test]
fn environment_modules_hide_kernel_only_callable_names() {
    let error = check_c_environment(
        "func hidden() -> Int32 { return __lace_checked_add_int32(1, 2) }\n",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect_err("environment modules must not inherit kernel-only callable lookup");

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["unknown name `__lace_checked_add_int32`"],
    );
}

#[test]
fn environment_scrap_references_cannot_enter_the_primary_literate_domain() {
    let error = check_c_environment(
        "<<environment declarations>>\n",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect_err("an environment component has no paired literate scrap inventory");

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["unresolved declaration scrap reference `environment declarations`"],
    );
}

#[test]
fn shared_syntax_keeps_primary_scrap_authority_owner_qualified() {
    let texts = [
        "<<shared declarations>>\n",
        "<<shared declarations>>=\nfunc helper() -> Int32 { return 1 }\n",
    ];
    let mut environment = StandardKernelEnvironment::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = environment
                .sources_mut()
                .add_source(format!("shared-module-{index}.lace"), *text);
            let source = environment
                .sources()
                .source(source_id)
                .expect("the shared source block should be registered");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the shared source block should form a valid span");
            lace_lex::lex_code_block(source, span).expect("the shared source block should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect::<Vec<_>>();
    let graph = lace_literate::resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("the shared declaration scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the shared primary block should contain module syntax"),
    )
    .expect("the shared declaration reference should parse");
    let [DeclarationSyntax::ScrapReference(reference)] = module.declarations() else {
        panic!("the shared module should retain one declaration scrap reference");
    };
    let parsed_reference = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the primary scrap inventory should retain the resolved definition");

    // Reusing one parsed module in two logical owners is a valid integration
    // stress case. The environment owner must reject its reference, while the
    // primary owner must still consume the supplied primary scrap inventory.
    // One diagnostic therefore proves that authority follows ModuleID rather
    // than either the CST object's address or its SourceID.
    let carrier_component = parse_plain_module(
        environment.sources_mut(),
        "shared-module-carriers.lace",
        C_CARRIERS,
    )
    .expect("the C carrier chunk should parse");
    let shared_chunks = [ModuleSyntaxInput::new(0, &module)];
    let environment_chunks = [
        ModuleSyntaxInput::new(0, &module),
        ModuleSyntaxInput::new(1, carrier_component.module()),
    ];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &environment_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let declaration_scraps = [parsed_reference];
    let error = check_semantic_program(
        environment.kernel_input(),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &shared_chunks),
            ParsedScrapSyntaxInput::new(&declaration_scraps, &[], &[]),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect_err("only the environment owner should reject the primary-owned scrap reference");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the owner-qualified fixture should have valid integration structure");
    };

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["unresolved declaration scrap reference `shared declarations`"],
    );
}

#[test]
fn primary_spelling_never_confers_environment_provenance() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(
        &mut sources,
        "<lace-c>",
        "func same_shape() -> Int32 { return 0 }\n",
    )
    .expect("the virtual-looking primary fixture should parse");
    let chunks = [ModuleSyntaxInput::new(7, primary.module())];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &[],
            LogicalModuleSyntaxInput::new("C", &chunks),
            ParsedScrapSyntaxInput::empty(),
        ),
    )
    .expect("primary spelling must not activate an environment role");

    assert_eq!(
        checked.primary_module().provenance(),
        CheckedModuleProvenance::PrimarySource,
    );
    assert_eq!(
        checked.primary_module().source_chunks()[0].span(),
        primary.module().span()
    );
    assert!(checked
        .environment_module(EnvironmentModuleRole::C)
        .is_none());
}

#[test]
fn sibling_modules_receive_independent_operator_base_closures() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let shared = parse_plain_module(
        &mut sources,
        "shared-operators.lace",
        "precedence Addition {}\n\
         infix operator + : Addition\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
    )
    .expect("the shared operator fixture should parse");
    let carrier_component =
        parse_plain_module(&mut sources, "shared-operators-carriers.lace", C_CARRIERS)
            .expect("the C carrier chunk should parse");
    let environment_chunks = [
        ModuleSyntaxInput::new(0, shared.module()),
        ModuleSyntaxInput::new(1, carrier_component.module()),
    ];
    let primary_chunks = [ModuleSyntaxInput::new(0, shared.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &environment_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .expect("identical metadata in sibling modules should not redeclare across owners");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("the C component should be selected");
    let provider_closures = checked.module_inventory().provider_closures();
    let c_closure = provider_closures
        .closure_for_module(c.id())
        .expect("the environment module should have a base closure")
        .id();
    let primary_closure = provider_closures
        .closure_for_module(checked.primary_module().id())
        .expect("the primary module should have a base closure")
        .id();
    let metadata = checked.operator_metadata();

    assert_ne!(c_closure, primary_closure);
    let c_operator = metadata
        .operator_declared(c_closure, OperatorFixity::Infix, "+")
        .expect("the environment closure should resolve")
        .expect("the environment closure should contain plus");
    let primary_operator = metadata
        .operator_declared(primary_closure, OperatorFixity::Infix, "+")
        .expect("the primary closure should resolve")
        .expect("the primary closure should contain plus");
    assert_ne!(c_operator, primary_operator);
    // The environment has one shared metadata-bearing chunk plus the
    // carrier-only chunk required by its C role. Both retain provider identity,
    // but only the former contributes the operator resolved above.
    assert_eq!(metadata.providers_for_module(c.id()).count(), 2);
    assert_eq!(
        metadata
            .providers_for_module(checked.primary_module().id())
            .count(),
        1,
    );
}

fn check_c_environment(
    environment_text: &str,
    primary_text: &str,
) -> Result<lace_sema::CheckedProgram, lace_sema::SemanticError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let environment = parse_plain_module(
        &mut sources,
        "environment-c.lace",
        format!("{C_CARRIERS}{environment_text}"),
    )
    .expect("the environment fixture should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_text)
        .expect("the primary fixture should parse");
    let environment_chunks = [ModuleSyntaxInput::new(0, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &environment_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&available),
    )
    .map_err(|error| match error {
        SemanticProgramCheckError::Semantic(error) => error,
        SemanticProgramCheckError::InvalidInput(error) => {
            panic!("the test constructed invalid component inventory: {error}")
        }
    })
}

fn check_minimal(module_name: &str) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(
        &mut sources,
        format!("{module_name}.lace"),
        "func main() -> Int32 { return 0 }\n",
    )
    .expect("the minimal primary module should parse");
    let chunks = [ModuleSyntaxInput::new(0, primary.module())];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &[],
            LogicalModuleSyntaxInput::new(module_name, &chunks),
            ParsedScrapSyntaxInput::empty(),
        ),
    )
    .expect("the minimal semantic program should check")
}
