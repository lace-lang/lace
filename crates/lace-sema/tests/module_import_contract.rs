//! Black-box contracts for checked module-import edges and namespaces.
//!
//! A source import resolves once to an exact owner/target edge. Repeated source
//! occurrences and automatic policy remain provenance of that one edge; they
//! do not manufacture declaration bindings or duplicate provider membership.
//! Namespace visibility is direct, while provider reachability is transitive.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedModuleImportProvenance, CheckedProgram, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, SemanticError,
    SemanticProgramCheckError, SemanticProgramInput,
};
use lace_source::SourceManager;

#[test]
fn duplicate_explicit_and_automatic_imports_seal_one_exact_edge() {
    let checked = check_activated_modules(
        "",
        "",
        &["import C\n", "import C\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[EnvironmentModuleRole::C],
    )
    .expect("duplicate contributions should preserve one checked import edge");
    let primary = checked.primary_module();
    let imported = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("the C test component should be active");
    let imports = checked.module_inventory().module_imports();
    let edge = imports
        .edge(primary.id(), imported.id())
        .expect("the primary module should import the exact C identity");

    assert_eq!(imports.iter().count(), 1);
    assert_eq!(imports.direct_imports(primary.id()).count(), 1);
    assert_eq!(
        imports.visible_module(primary.id(), "C"),
        Some(imported.id())
    );
    assert_eq!(edge.importer(), primary.id());
    assert_eq!(edge.imported(), imported.id());
    assert_eq!(edge.module_name().as_str(), "C");
    assert_eq!(edge.provenances().len(), 3);

    let [first, second, automatic] = edge.provenances() else {
        panic!("two written imports plus automatic policy should retain three origins");
    };
    let CheckedModuleImportProvenance::Explicit {
        origin: first_origin,
        module_name_span: first_name,
    } = first
    else {
        panic!("the first provenance should be written source");
    };
    let CheckedModuleImportProvenance::Explicit {
        origin: second_origin,
        module_name_span: second_name,
    } = second
    else {
        panic!("the second provenance should be written source");
    };
    assert_eq!(first_origin.code_block_index(), 7);
    assert_eq!(second_origin.code_block_index(), 8);
    assert_eq!(first_name.start().offset(), "import ".len());
    assert_eq!(second_name.start().offset(), "import ".len());
    assert_ne!(first_name.source_id(), second_name.source_id());
    assert_eq!(
        automatic,
        &CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::C,
        },
    );

    let closure = checked
        .module_inventory()
        .provider_closures()
        .closure_for_module(primary.id())
        .expect("the primary should own a provider closure");
    assert_eq!(
        closure
            .provider_modules()
            .iter()
            .filter(|module| **module == imported.id())
            .count(),
        1,
    );
}

#[test]
fn namespace_edges_stay_direct_while_provider_closures_cross_cycles() {
    let checked = check_activated_modules(
        "import POSIX\n",
        "import C\n",
        &["import C\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[],
    )
    .expect("a cyclic import graph should terminate and deduplicate");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    let posix = checked
        .environment_module(EnvironmentModuleRole::POSIX)
        .expect("POSIX should be active");
    let primary = checked.primary_module();
    let imports = checked.module_inventory().module_imports();

    assert!(imports.edge(c.id(), posix.id()).is_some());
    assert!(imports.edge(posix.id(), c.id()).is_some());
    assert!(imports.edge(primary.id(), c.id()).is_some());
    assert_eq!(imports.visible_module(primary.id(), "C"), Some(c.id()));
    assert_eq!(imports.visible_module(primary.id(), "POSIX"), None);

    let closure = checked
        .module_inventory()
        .provider_closures()
        .closure_for_module(primary.id())
        .expect("the primary should own a provider closure");
    for expected in [primary.id(), c.id(), posix.id()] {
        assert_eq!(
            closure
                .provider_modules()
                .iter()
                .filter(|module| **module == expected)
                .count(),
            1,
            "each reachable ordinary module should occur exactly once",
        );
    }
    assert!(!closure
        .provider_modules()
        .contains(&checked.kernel_module().id()));
}

#[test]
fn unknown_unavailable_and_inactive_import_targets_are_distinct() {
    let unknown = check_catalog_case("import Missing\n", &[], &[], false)
        .expect_err("a spelling absent from the catalog should fail");
    assert_eq!(
        only_diagnostic(unknown).message(),
        "unknown module `Missing`"
    );

    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let unavailable = check_catalog_case("import C\n", &catalog, &[], false)
        .expect_err("a known module excluded by the profile should fail");
    assert_eq!(
        only_diagnostic(unavailable).message(),
        "module `C` is unavailable in the selected environment",
    );

    let available = [EnvironmentModuleRole::C];
    let inactive = check_catalog_case("import C\n", &catalog, &available, false)
        .expect_err("availability without an activated component has no target identity");
    assert_eq!(
        only_diagnostic(inactive).message(),
        "module `C` is available but its source component is not active",
    );
}

#[test]
fn automatic_import_requires_an_activated_target() {
    let primary_chunks = [];
    let catalog = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let input = SemanticProgramInput::new(
        None,
        &[],
        LogicalModuleSyntaxInput::new("application", &primary_chunks),
        ParsedScrapSyntaxInput::empty(),
    )
    .with_known_environment_modules(&catalog)
    .with_available_environment_modules(&available)
    .with_automatic_environment_imports(&available);

    assert!(matches!(
        input.validate(),
        Err(
            lace_sema::SemanticProgramInputError::AutomaticImportRoleNotActivated {
                role: EnvironmentModuleRole::C,
            }
        )
    ));
}

#[test]
fn a_module_namespace_conflicts_with_a_same_root_declaration() {
    let error = check_activated_modules(
        "",
        "",
        &["import C\nfunc C() -> Unit { return }\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[],
    )
    .expect_err("one module root cannot bind C as both namespace and function");
    let semantic = semantic_error(error);
    let diagnostic = semantic
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic.message()
                == "module namespace `C` conflicts with a declaration of the same name"
        })
        .expect("the namespace collision should own a focused diagnostic");
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        "import ".len()
    );
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .any(|label| label.message() == "same-root declaration is here"));
}

#[test]
fn automatic_and_explicit_imports_share_the_same_namespace_collision_rule() {
    let error = check_activated_modules(
        "",
        "",
        &["func C() -> Unit { return }\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[EnvironmentModuleRole::C],
    )
    .expect_err("automatic policy cannot override a same-root declaration");
    let semantic = semantic_error(error);
    let diagnostic = semantic
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic.message()
                == "module namespace `C` conflicts with a declaration of the same name"
        })
        .expect("automatic namespace collision should be diagnosed");
    assert_eq!(diagnostic.primary().span().start().offset(), "func ".len());
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("automatically imports")));
}

#[test]
fn imported_ordinary_functions_do_not_enter_unqualified_lookup() {
    let checked = check_activated_modules(
        "func helper() -> Unit { return }\n",
        "",
        &["import C\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[],
    )
    .expect("an unused imported function should not affect ordinary lookup");
    let c = checked
        .environment_module(EnvironmentModuleRole::C)
        .expect("C should be active");
    assert!(matches!(
        checked
            .declarations()
            .lookup_direct(c.declaration_scope(), "helper"),
        NameLookup::Unique(_),
    ));
    assert_eq!(
        checked
            .declarations()
            .lookup(checked.primary_module().declaration_scope(), "helper"),
        NameLookup::NotFound,
    );

    let error = check_activated_modules(
        "func helper() -> Unit { return }\n",
        "",
        &["import C\nfunc use() -> Unit { return helper() }\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[],
    )
    .expect_err("unqualified lookup must not flatten an imported module");
    assert!(semantic_error(error)
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "unknown name `helper`"));
}

#[test]
fn visible_module_syntax_has_namespace_specific_staging_diagnostics() {
    for (source, expected) in [
        (
            "import C\nfunc use() -> Unit { C }\n",
            "module namespace `C` is not a runtime value",
        ),
        (
            "import C\nfunc use() -> Unit { C.helper() }\n",
            "qualified module member lookup is not implemented yet",
        ),
        (
            "import C\nfunc use(value: C.Item) -> Unit { return }\n",
            "qualified module member lookup is not implemented yet",
        ),
        (
            "import C\nfunc use() -> Unit { C = Unit }\n",
            "module namespace `C` is not an assignment destination",
        ),
        (
            "import C\nfunc use() -> Unit { C<Int32>() }\n",
            "module namespace `C` is not a callable value",
        ),
        (
            "import C\nfunc identity<T>(value: T) -> T { return value }\n\
             func use(value: Int32) -> Int32 { return identity<C.Item>(value) }\n",
            "qualified module member lookup is not implemented yet",
        ),
    ] {
        let error = check_activated_modules(
            "func helper() -> Unit { return }\nstruct Item {}\n",
            "",
            &[source],
            &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
            &[],
        )
        .expect_err("later implementation still owns qualified member elaboration");
        assert!(semantic_error(error)
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message() == expected));
    }
}

#[test]
fn a_local_value_shadows_a_visible_module_namespace() {
    check_activated_modules(
        "",
        "",
        &["import C\n\
             struct Holder { let value: Int32 }\n\
             func read(C: Holder) -> Int32 { return C.value }\n"],
        &[EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX],
        &[],
    )
    .expect("a parameter should keep ordinary stored-field meaning ahead of a module namespace");
}

fn check_activated_modules(
    c_source: &str,
    posix_source: &str,
    primary_sources: &[&str],
    available: &[EnvironmentModuleRole],
    automatic: &[EnvironmentModuleRole],
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "import-c.lace", c_source)
        .expect("the C fixture should parse");
    let posix = parse_plain_module(&mut sources, "import-posix.lace", posix_source)
        .expect("the POSIX fixture should parse");
    let primary = primary_sources
        .iter()
        .enumerate()
        .map(|(index, source)| {
            parse_plain_module(
                &mut sources,
                format!("import-primary-{index}.lace"),
                *source,
            )
            .expect("the primary fixture should parse")
        })
        .collect::<Vec<_>>();
    let c_chunks = [ModuleSyntaxInput::new(3, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(4, posix.module())];
    let primary_chunks = primary
        .iter()
        .enumerate()
        .map(|(index, module)| ModuleSyntaxInput::new(7 + index, module.module()))
        .collect::<Vec<_>>();
    let environments = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(available)
        .with_automatic_environment_imports(automatic),
    )
}

fn check_catalog_case(
    primary_source: &str,
    catalog: &[KnownEnvironmentModule],
    available: &[EnvironmentModuleRole],
    activate_c: bool,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(&mut sources, "catalog-import-primary.lace", primary_source)
        .expect("the import fixture should parse");
    let c = parse_plain_module(&mut sources, "catalog-import-c.lace", "")
        .expect("the empty C component should parse");
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let activated = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let environment_modules = if activate_c { &activated[..] } else { &[] };

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(catalog)
        .with_available_environment_modules(available),
    )
}

fn semantic_error(error: SemanticProgramCheckError) -> SemanticError {
    match error {
        SemanticProgramCheckError::Semantic(error) => error,
        other => panic!("the fixture expected a source diagnostic, found {other}"),
    }
}

fn only_diagnostic(error: SemanticProgramCheckError) -> lace_diagnostics::Diagnostic {
    let semantic = semantic_error(error);
    let [diagnostic] = semantic.diagnostics() else {
        panic!("the fixture should produce one focused diagnostic");
    };
    diagnostic.clone()
}
