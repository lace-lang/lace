//! Semantic staging contract for parsed import declarations.
//!
//! Syntax can preserve an import before the environment/module work that gives
//! its name semantic identity. The semantic checker must fail explicitly in
//! that interval: silently dropping the declaration would let unavailable
//! modules and missing namespace bindings masquerade as successful programs.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, ModuleSyntaxInput, ParsedScrapSyntaxInput,
};
use lace_source::BytePosition;
use lace_syntax::{parse_resolved_declaration_scrap_reference, DeclarationSyntax};

#[test]
fn a_parsed_import_is_rejected_until_module_resolution_can_validate_it() {
    let module =
        StandardKernelModule::parse(file!(), "import C\nfunc ordinary() -> Unit { return }\n");
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("semantic checking must not silently discard an unresolved import");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unresolved import should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "module import resolution is not implemented yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this import has no resolved module identity"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), 0);
    assert_eq!(diagnostic.primary().span().end().offset(), "import".len());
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
