//! Placement and failure contracts for parsed import declarations.
//!
//! Import syntax enters semantic analysis only at module scope. Resolution then
//! distinguishes missing environment catalog entries from unavailable or
//! inactive components; silently dropping a declaration is never recovery.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, discover_effective_module_imports,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
};
use lace_source::BytePosition;
use lace_syntax::{parse_resolved_declaration_scrap_reference, DeclarationSyntax};

#[test]
fn an_import_absent_from_the_environment_catalog_is_unknown() {
    let module =
        StandardKernelModule::parse(file!(), "import C\nfunc ordinary() -> Unit { return }\n");
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("semantic checking must reject an unknown module import");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unresolved import should produce one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown module `C`");
    assert_eq!(
        diagnostic.primary().message(),
        "no module with this name exists in the selected language environment"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        "import ".len()
    );
    assert_eq!(diagnostic.primary().span().end().offset(), "import C".len());
}

#[test]
fn an_import_from_an_implementation_scrap_cannot_escape_nested_placement() {
    let texts = [
        "implement Unit { <<members>> }\n",
        "<<members>>=\nimport C\n",
    ];
    let mut environment = StandardKernelEnvironment::new();

    // Keep the kernel, reference, and definition in one source-identity domain,
    // then resolve the literate graph before choosing a syntax grammar for the
    // reference and its definition.
    //
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = environment
                .sources_mut()
                .add_source(format!("nested-import-{index}.lace"), *text);
            let source = environment
                .sources()
                .source(source_id)
                .expect("the registered code block should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the code block should form a valid span");
            lace_lex::lex_code_block(source, span).expect("the code block should lex")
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
    .expect("the implementation scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the primary block should contain a module chunk"),
    )
    .expect("the implementation and its reference should parse");
    let [DeclarationSyntax::Implementation(implementation)] = module.declarations() else {
        panic!("the primary module should retain its implementation");
    };
    let [DeclarationSyntax::ScrapReference(reference)] = implementation.body().declarations()
    else {
        panic!("the implementation should retain its declaration scrap reference");
    };

    // Declaration-scrap parsing deliberately preserves the broad declaration
    // shape. Semantic expansion still receives the implementation context and
    // must prevent the preserved import from disappearing or escaping it.
    //
    let parsed_reference = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("broad declaration syntax should preserve the definition import");
    let modules = [ModuleSyntaxInput::new(0, &module)];
    let declaration_scraps = [parsed_reference];
    let scraps = ParsedScrapSyntaxInput::new(&declaration_scraps, &[], &[]);

    assert!(
        discover_effective_module_imports(
            &LogicalModuleSyntaxInput::new("application", &modules),
            scraps,
        )
        .is_empty(),
        "a declaration scrap expanded inside an implementation must not demand activation",
    );

    let error = check_modules_with_scrap_input(environment.kernel_input(), &modules, scraps)
        .expect_err("semantic checking must reject the nested definition import");
    let [diagnostic] = error.diagnostics() else {
        panic!("the nested import should produce one placement diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "`import` declarations are only allowed at module scope"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "move this import to the surrounding module"
    );
    assert_eq!(
        diagnostic.primary().span().source_id(),
        lexed[1].span().source_id()
    );
}

#[test]
fn a_module_scrap_import_is_an_effective_activation_demand() {
    let texts = ["<<dependencies>>\n", "<<dependencies>>=\nimport C\n"];
    let mut environment = StandardKernelEnvironment::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = environment
                .sources_mut()
                .add_source(format!("module-import-{index}.lace"), *text);
            let source = environment.sources().source(source_id).expect("source");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("whole code block span");
            lace_lex::lex_code_block(source, span).expect("code block should lex")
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
    .expect("module scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0].module_chunk().expect("module reference chunk"),
    )
    .expect("module reference should parse");
    let [DeclarationSyntax::ScrapReference(reference)] = module.declarations() else {
        panic!("the module should contain one declaration scrap reference");
    };
    let parsed = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("definition should parse as declarations");
    let chunks = [ModuleSyntaxInput::new(0, &module)];
    let declarations = [parsed];

    let imports = discover_effective_module_imports(
        &LogicalModuleSyntaxInput::new("application", &chunks),
        ParsedScrapSyntaxInput::new(&declarations, &[], &[]),
    );
    let [import] = imports.as_slice() else {
        panic!("the module scrap should expose one effective import");
    };
    assert_eq!(import.module_name().text(), "C");
    assert_eq!(
        import.module_name().span().source_id(),
        lexed[1].source_id()
    );
}
