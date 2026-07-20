//! Public semantic contracts for nominal struct indexing.
//!
//! A **nominal struct identity** distinguishes a struct by its declaration,
//! while a stored-field identity combines that owner with the field's logical
//! ordinal. Consequently, equal field spellings in different structs do not
//! collide, an empty struct still has an identity, and literate expansion must
//! preserve the same depth-first field order and source provenance as direct
//! syntax.
//!
//! Signature checking builds on these identities without replacing them. The
//! contracts below therefore observe successful checked programs and confirm
//! that the indexed owner and ordinal remain authoritative in the later facts.
//!

use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::{
    check_module, check_modules_with_scrap_input, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticError, StructRuntimeReadiness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_struct_body_scrap_reference, DeclarationSyntax, ModuleSyntax,
    ParsedStructBodyScrapReference, StructBodyElementSyntax,
};

#[test]
fn a_struct_name_is_available_to_type_lookup_during_signature_checking() {
    let source = "struct Point { let x: Int32 }\n\
                  func preserve(value: Point) -> Point { return value }\n";
    let checked = check_module(&parse_module(source))
        .expect("the indexed nominal type should resolve in later annotations");
    let point = checked
        .structs()
        .definitions()
        .find(|definition| definition.name() == "Point")
        .expect("Point should retain one nominal definition");

    assert!(checked.struct_signature(point.id()).is_some());
    assert_eq!(
        checked.struct_runtime_readiness(point.id()),
        Some(&StructRuntimeReadiness::Ready)
    );
}

#[test]
fn a_direct_duplicate_field_points_back_to_the_first_field_without_staging_noise() {
    let source = "struct Invalid {\n\
                      let repeated: Int32\n\
                      var repeated: Bool\n\
                  }\n";
    let error = check_module(&parse_module(source))
        .expect_err("one struct cannot use the same stored-field name twice");

    assert_duplicate_stored_field_diagnostic(
        &error,
        "repeated",
        ExpectedLabel::in_text(source, "repeated: Int32"),
        ExpectedLabel::in_text(source, "repeated: Bool"),
    );
}

#[test]
fn equal_field_spellings_in_distinct_structs_do_not_share_an_owner() {
    let source = "struct First { let value: Int32 }\n\
                  struct Second { var value: Bool }\n";
    let checked = check_module(&parse_module(source))
        .expect("equal owner-local field names should form valid distinct structs");
    let definitions = checked.structs().definitions().collect::<Vec<_>>();
    let [first, second] = definitions.as_slice() else {
        panic!("the fixture should publish exactly two struct definitions");
    };
    let [first_value] = first.fields() else {
        panic!("First should contain its value field");
    };
    let [second_value] = second.fields() else {
        panic!("Second should contain its value field");
    };

    assert_eq!(first_value.name(), second_value.name());
    assert_ne!(first.id(), second.id());
    assert_ne!(first_value.id(), second_value.id());
    assert_eq!(first_value.id().owner(), first.id());
    assert_eq!(second_value.id().owner(), second.id());
}

#[test]
fn an_empty_struct_keeps_nominal_identity_without_field_slots() {
    let source = "struct Empty {}\n";
    let checked = check_module(&parse_module(source))
        .expect("a zero-field nominal declaration should form a checked signature");
    let definitions = checked.structs().definitions().collect::<Vec<_>>();
    let [empty] = definitions.as_slice() else {
        panic!("the fixture should publish exactly one empty struct");
    };

    assert!(empty.fields().is_empty());
    assert!(checked
        .struct_signature(empty.id())
        .expect("Empty should retain its signature")
        .constructor()
        .parameters()
        .is_empty());
}

#[test]
fn appending_struct_scraps_expand_nested_fields_before_the_next_definition() {
    let texts = [
        "struct Point {\n    <<coordinates>>\n}\n",
        "<<coordinates>>+=\nlet x: Int32\n<<tail>>\n",
        "<<coordinates>>+=\nvar y: Bool\n",
        "<<tail>>=\nlet y: Unit\n",
    ];
    let parsed = parse_struct_scrap_document(&texts);
    let modules = [ModuleSyntaxInput::new(0, &parsed.module)];
    let scrap_input = ParsedScrapSyntaxInput::new(&[], &parsed.struct_body_scraps, &[]);
    let error = check_modules_with_scrap_input(&modules, scrap_input)
        .expect_err("the y field in the later appending definition should duplicate nested tail.y");

    assert_duplicate_stored_field_diagnostic(
        &error,
        "y",
        ExpectedLabel::in_code_block(&parsed.lexed_code_blocks[3], texts[3], "y: Unit"),
        ExpectedLabel::in_code_block(&parsed.lexed_code_blocks[2], texts[2], "y: Bool"),
    );
}

fn assert_duplicate_stored_field_diagnostic(
    error: &SemanticError,
    name: &str,
    first: ExpectedLabel,
    duplicate: ExpectedLabel,
) {
    let [diagnostic] = error.diagnostics() else {
        panic!("one duplicate field should produce one focused diagnostic without a staging gate");
    };

    assert_eq!(
        diagnostic.message(),
        format!("duplicate stored field `{name}`")
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this field name is already used by the same struct"
    );
    duplicate.assert_matches(diagnostic.primary().span(), name);
    let [first_label] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first field");
    };
    assert_eq!(first_label.message(), "first declared here");
    first.assert_matches(first_label.span(), name);
}

#[derive(Clone, Copy)]
struct ExpectedLabel {
    source_id: Option<lace_source::SourceID>,
    start: usize,
}

impl ExpectedLabel {
    fn in_text(text: &str, containing_fragment: &str) -> Self {
        Self {
            source_id: None,
            start: text
                .find(containing_fragment)
                .expect("the expected label fragment should occur in the source"),
        }
    }

    fn in_code_block(
        code_block: &lace_lex::LexedCodeBlock,
        text: &str,
        containing_fragment: &str,
    ) -> Self {
        Self {
            source_id: Some(code_block.span().source_id()),
            start: text
                .find(containing_fragment)
                .expect("the expected label fragment should occur in the code block"),
        }
    }

    fn assert_matches(self, actual: Span, field_name: &str) {
        if let Some(expected_source_id) = self.source_id {
            assert_eq!(actual.source_id(), expected_source_id);
        }
        assert_eq!(actual.start().offset(), self.start);
        assert_eq!(actual.end().offset(), self.start + field_name.len());
    }
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-identity-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the test source should form one code block");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}

struct ParsedStructScrapDocument {
    lexed_code_blocks: Vec<lace_lex::LexedCodeBlock>,
    module: ModuleSyntax,
    struct_body_scraps: Vec<ParsedStructBodyScrapReference>,
}

fn parse_struct_scrap_document(texts: &[&str]) -> ParsedStructScrapDocument {
    let mut sources = SourceManager::new();
    let lexed_code_blocks = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("struct-scrap-block-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the test source should form one code block");

            lace_lex::lex_code_block(source, span).expect("test source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed_code_blocks
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect::<Vec<_>>();
    let graph = lace_literate::resolve_scraps_in_document(
        lexed_code_blocks
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("test scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed_code_blocks[0],
        chunks[0]
            .module_chunk()
            .expect("the first code block should contain the struct module"),
    )
    .expect("the struct module should parse");
    let [DeclarationSyntax::Struct(structure)] = module.declarations() else {
        panic!("the module should contain exactly one struct declaration");
    };
    let [StructBodyElementSyntax::ScrapReference(coordinates_reference)] =
        structure.body().elements()
    else {
        panic!("the struct body should contain its coordinates scrap reference");
    };
    let coordinates = parse_resolved_struct_body_scrap_reference(
        &lexed_code_blocks,
        &graph,
        0,
        coordinates_reference,
    )
    .expect("the appending coordinates definitions should parse as struct fields");
    let [first_coordinates, _second_coordinates] = coordinates.definition_bodies() else {
        panic!("coordinates should retain both appending definition bodies");
    };
    let [StructBodyElementSyntax::StoredField(_), StructBodyElementSyntax::ScrapReference(tail_reference)] =
        first_coordinates.body().elements()
    else {
        panic!("the first coordinates definition should contain x and the nested tail reference");
    };
    let tail = parse_resolved_struct_body_scrap_reference(
        &lexed_code_blocks,
        &graph,
        first_coordinates.code_block_index(),
        tail_reference,
    )
    .expect("the nested tail definition should parse as struct fields");

    ParsedStructScrapDocument {
        lexed_code_blocks,
        module,
        struct_body_scraps: vec![coordinates, tail],
    }
}
