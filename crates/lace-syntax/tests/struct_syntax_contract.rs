//! Public syntax contracts for nominal struct declarations.
//!
//! A struct telescope uses the shared generic-parameter grammar, while the body
//! retains its own field-only grammar. Stored fields are neither local bindings
//! nor nested declarations, and a literate scrap referenced there must parse
//! every matching definition under that same field-sequence grammar.
//!

use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    parse_resolved_struct_body_scrap_reference, BodylessFormTerminatorSyntax, DeclarationSyntax,
    ExpressionSyntax, ModuleSyntax, StoredFieldDeclarationSyntax, StoredFieldIntroducerSyntax,
    StructBodyElementSyntax,
};

#[test]
fn struct_declarations_preserve_nominal_heads_and_ordered_stored_fields() {
    let module = parse_module(
        "struct Point {\n\
             let in: Int32;\n\
             var active: Bool\n\
             let marker: Unit\n\
         }\n\
         struct Empty {}\n",
    );
    let [DeclarationSyntax::Struct(point), DeclarationSyntax::Struct(empty)] =
        module.declarations()
    else {
        panic!("the module should contain two struct declarations");
    };

    assert_eq!(point.struct_token().text(), "struct");
    assert_eq!(point.name().text(), "Point");
    assert!(point.generic_parameters().is_none());
    assert_eq!(point.body().left_brace().text(), "{");
    assert_eq!(point.body().right_brace().text(), "}");
    assert_eq!(point.span().start(), point.struct_token().span().start());
    assert_eq!(point.span().end(), point.body().span().end());

    let fields = point.body().elements();
    assert_eq!(fields.len(), 3);
    let first = stored_field(&fields[0]);
    let second = stored_field(&fields[1]);
    let third = stored_field(&fields[2]);

    assert!(matches!(
        first.introducer(),
        StoredFieldIntroducerSyntax::Let(_)
    ));
    assert_eq!(first.name().text(), "in");
    assert_eq!(first.annotation().colon().text(), ":");
    assert!(matches!(
        first.annotation().expression(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Int32"
    ));
    assert_eq!(
        first
            .terminator()
            .semicolon()
            .expect("the first field should preserve its semicolon")
            .text(),
        ";"
    );

    assert!(matches!(
        second.introducer(),
        StoredFieldIntroducerSyntax::Var(_)
    ));
    assert_eq!(second.name().text(), "active");
    assert!(matches!(
        second.annotation().expression(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Bool"
    ));
    assert!(matches!(
        second.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));

    assert!(matches!(
        third.introducer(),
        StoredFieldIntroducerSyntax::Let(_)
    ));
    assert_eq!(third.name().text(), "marker");
    assert!(matches!(
        third.annotation().expression(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Unit"
    ));
    assert!(matches!(
        third.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));

    assert_eq!(empty.name().text(), "Empty");
    assert!(empty.body().elements().is_empty());
}

#[test]
fn generic_structs_preserve_the_shared_telescope_before_the_field_body() {
    let module = parse_module(
        "struct Pair<First, Second: Type,> {\n\
             let first: First\n\
             let second: Second\n\
         }\n",
    );
    let [DeclarationSyntax::Struct(pair)] = module.declarations() else {
        panic!("the module should contain one generic struct declaration");
    };
    let parameters = pair
        .generic_parameters()
        .expect("Pair should retain its written telescope");

    assert_eq!(parameters.left_angle().text(), "<");
    assert_eq!(parameters.right_angle().text(), ">");
    assert_eq!(parameters.comma_tokens().len(), 2);
    let [first, second] = parameters.parameters() else {
        panic!("Pair should retain both generic parameters");
    };
    assert_eq!(first.name().text(), "First");
    assert!(first.annotation().is_none());
    assert_eq!(second.name().text(), "Second");
    assert!(matches!(
        second
            .annotation()
            .expect("Second should preserve its explicit annotation")
            .expression(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Type"
    ));
    assert_eq!(pair.span().start(), pair.struct_token().span().start());
    assert_eq!(pair.span().end(), pair.body().span().end());
}

#[test]
fn struct_body_scraps_parse_appending_and_nested_definitions_as_field_sequences() {
    let texts = [
        "struct Point {\n    <<coordinates>>\n}\n",
        "<<coordinates>>+=\nlet x: Int32\n<<tail>>\n",
        "<<coordinates>>+=\nvar y: Int32\n",
        "<<tail>>=\nlet marker: Unit\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [DeclarationSyntax::Struct(point)] = module.declarations() else {
        panic!("the module should contain one struct declaration");
    };
    let [StructBodyElementSyntax::ScrapReference(coordinates)] = point.body().elements() else {
        panic!("Point should preserve its struct-body scrap reference");
    };

    let parsed = parse_resolved_struct_body_scrap_reference(&lexed, &graph, 0, coordinates)
        .expect("the coordinate definitions should parse as struct-body sequences");
    assert_eq!(parsed.reference_code_block_index(), 0);
    assert_eq!(parsed.reference().raw_name(), "coordinates");
    let [first_definition, second_definition] = parsed.definition_bodies() else {
        panic!("the appending scrap should retain both definition bodies");
    };
    assert_eq!(first_definition.code_block_index(), 1);
    assert_eq!(second_definition.code_block_index(), 2);

    let [StructBodyElementSyntax::StoredField(x), StructBodyElementSyntax::ScrapReference(tail)] =
        first_definition.body().elements()
    else {
        panic!("the first definition should retain one field and its nested reference");
    };
    assert_eq!(x.name().text(), "x");
    let [StructBodyElementSyntax::StoredField(y)] = second_definition.body().elements() else {
        panic!("the second definition should retain the y field");
    };
    assert_eq!(y.name().text(), "y");

    let nested = parse_resolved_struct_body_scrap_reference(&lexed, &graph, 1, tail)
        .expect("the nested definition should use the same struct-body grammar");
    let [nested_definition] = nested.definition_bodies() else {
        panic!("the nested scrap should have one definition");
    };
    let [StructBodyElementSyntax::StoredField(marker)] = nested_definition.body().elements() else {
        panic!("the nested definition should retain the marker field");
    };
    assert_eq!(marker.name().text(), "marker");
    assert_eq!(marker.span().source_id(), lexed[3].span().source_id());
}

#[test]
fn struct_parser_diagnoses_deferred_headers_fields_and_body_members_at_their_boundary() {
    assert_parse_error(
        "struct Box<> {}\n",
        "expected a generic parameter",
        "a generic parameter clause cannot be empty",
    );
    assert_parse_error(
        "struct Value: Display {}\n",
        "struct conformance lists are not implemented yet",
        "express conformance with a separate `implement` declaration",
    );
    assert_parse_error(
        "struct Value { let item: Int32 = 0 }\n",
        "stored-field default values are not implemented yet",
        "the initial struct subset initializes every field through its memberwise constructor",
    );
    assert_parse_error(
        "struct Value { func item() {} }\n",
        "expected a stored field or struct-body scrap reference",
        "associated declarations belong in an `implement` block",
    );
    assert_parse_error(
        "struct Value { public let item: Int32 }\n",
        "stored-field access modifiers are not implemented yet",
        "field visibility follows the literate definition that contributes the field",
    );
    assert_parse_error(
        "struct Value { let item }\n",
        "expected `:` after stored-field name",
        "every stored field requires an explicit type annotation",
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<lace_lex::LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("block-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the code block should form a valid span");
            lace_lex::lex_code_block(source, span).expect("test source should lex")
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
    .expect("test scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the module chunk"),
    )
    .expect("the first block should parse as a module");

    (lexed, graph, module)
}

fn assert_parse_error(text: &str, expected_message: &str, expected_primary: &str) {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("invalid-struct.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let error = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect_err("the deferred struct form should be rejected");

    assert_eq!(error.diagnostic().message(), expected_message);
    assert_eq!(error.diagnostic().primary().message(), expected_primary);
}

fn stored_field(element: &StructBodyElementSyntax) -> &StoredFieldDeclarationSyntax {
    let StructBodyElementSyntax::StoredField(field) = element else {
        panic!("the struct body element should be a stored field");
    };

    field
}
