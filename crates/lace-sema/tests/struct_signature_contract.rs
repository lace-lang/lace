//! Public semantic contracts for checked struct signatures and closed-runtime facts.
//!
//! Struct signature checking resolves each stored-field annotation without
//! conflating nominal containment with physical layout. The resulting facts
//! preserve field order and identity, define a dedicated labeled memberwise
//! constructor, and feed whole-program analyses for the initial runtime and
//! copyable closures. Those analyses recurse through tuple structure while
//! retaining only nominal fields in public gap evidence. Invalid annotations
//! and containment cycles remain source diagnostics; a valid type outside
//! either prototype closure remains checked semantic meaning and is classified
//! by the corresponding closure fact.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, CheckedProgram, DeclContentKind, DeclRef,
    ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, SemanticFact, SemanticQuery,
    StoredFieldMutability, StructCopyableClosureMembership, StructID, StructRuntimeReadiness,
    TypeData,
};
use lace_source::{BytePosition, Span};
use lace_syntax::{
    parse_resolved_struct_body_scrap_reference, DeclarationSyntax, ModuleSyntax,
    ParsedStructBodyScrapReference, StructBodyElementSyntax,
};

#[test]
fn checked_fields_and_the_memberwise_constructor_preserve_one_ordered_contract() {
    let source = "struct Status {\n\
                      let code: Int32\n\
                      var active: Bool\n\
                      let marker: Unit\n\
                  }\n";
    let checked = check(source);
    let (declaration, structure) = unique_struct_named(&checked, "Status");
    let definition = checked
        .structs()
        .definition(structure)
        .expect("the indexed Status definition should remain available");
    let signature = checked
        .struct_signature(structure)
        .expect("successful checking should publish the Status signature");

    assert_eq!(signature.structure(), structure);
    assert_eq!(signature.declaration(), declaration);
    assert!(matches!(
        checked.types().data(signature.checked_type().type_id()),
        Some(TypeData::Struct(application)) if application.structure() == structure
    ));

    let expected_types = [
        checked.types().int32(),
        checked.types().bool_type(),
        checked.types().unit(),
    ];
    let expected_mutability = [
        StoredFieldMutability::Immutable,
        StoredFieldMutability::Mutable,
        StoredFieldMutability::Immutable,
    ];
    let fields = signature.fields();
    assert_eq!(fields.len(), 3);
    for (((field_signature, indexed_field), expected_type), expected_mutability) in fields
        .iter()
        .zip(definition.fields())
        .zip(expected_types)
        .zip(expected_mutability)
    {
        assert_eq!(field_signature.field(), indexed_field.id());
        assert_eq!(field_signature.checked_type(), expected_type);
        assert_eq!(indexed_field.mutability(), expected_mutability);
    }

    let constructor = signature.constructor();
    assert_eq!(constructor.constructor(), definition.constructor());
    assert_eq!(constructor.result_type(), signature.checked_type());
    let expected_labels = ["code", "active", "marker"];
    for (((parameter, field), expected_label), expected_type) in constructor
        .parameters()
        .iter()
        .zip(fields)
        .zip(expected_labels)
        .zip(expected_types)
    {
        assert_eq!(parameter.field(), field.field());
        assert_eq!(parameter.required_external_label(), expected_label);
        assert_eq!(parameter.checked_type(), expected_type);
    }

    assert_eq!(
        checked.struct_runtime_readiness(structure),
        Some(&StructRuntimeReadiness::Ready)
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(structure),
        Some(&StructCopyableClosureMembership::Member)
    );

    // A synthetic constructor is callable meaning attached to the nominal
    // struct, not a second ordinary declaration with the same source name.
    // Field names likewise remain owner-local instead of entering module lookup.
    //
    let NameLookup::Unique(status_candidate) = checked
        .declarations()
        .lookup(checked.module_scope(), "Status")
    else {
        panic!("Status should retain one ordinary declaration lookup result");
    };
    assert_eq!(status_candidate.declaration(), declaration);
    assert!(matches!(
        checked
            .declarations()
            .content(declaration.content())
            .expect("the Status content should resolve")
            .kind(),
        DeclContentKind::Struct(_)
    ));
    assert!(matches!(
        checked
            .declarations()
            .lookup(checked.module_scope(), "code"),
        NameLookup::NotFound
    ));
}

#[test]
fn forward_containment_and_aliases_canonicalize_without_recursive_signature_demands() {
    let source = "struct Segment {\n\
                      let start: Point\n\
                      let end: PointAlias\n\
                  }\n\
                  alias PointAlias = Point\n\
                  struct Point { let coordinate: Int32 }\n";
    let checked = check(source);
    let (_, segment) = unique_struct_named(&checked, "Segment");
    let (_, point) = unique_struct_named(&checked, "Point");
    let point_alias = unique_declaration_named(&checked, "PointAlias");
    let segment_signature = checked
        .struct_signature(segment)
        .expect("the forward-containing struct should have a signature");
    let point_type = checked
        .struct_signature(point)
        .expect("the later Point declaration should have a signature")
        .checked_type();

    assert_eq!(segment_signature.fields().len(), 2);
    assert!(segment_signature
        .fields()
        .iter()
        .all(|field| field.checked_type() == point_type));

    // Resolving a field to another nominal type does not require that type's
    // field signature or layout. Only the transparent alias contributes a
    // direct dependency to Segment's signature query.
    //
    let segment_record = checked
        .semantic_database()
        .record(SemanticQuery::StructSignature(segment))
        .expect("Segment should retain its checked signature query");
    assert_eq!(
        segment_record.dependencies(),
        &[SemanticQuery::AliasValue(point_alias)]
    );
    assert!(!segment_record
        .dependencies()
        .contains(&SemanticQuery::StructSignature(point)));

    let expected_signature_dependencies = [
        SemanticQuery::StructSignature(segment),
        SemanticQuery::StructSignature(point),
    ];
    let runtime_record = checked
        .semantic_database()
        .record(SemanticQuery::StructRuntimeClosure)
        .expect("runtime classification should remain one whole-graph fact");
    assert_eq!(
        runtime_record.dependencies(),
        &expected_signature_dependencies
    );
    let SemanticFact::StructRuntimeClosure(runtime_closure) = runtime_record.fact() else {
        panic!("the runtime-closure query should retain runtime classifications");
    };
    assert_eq!(
        runtime_closure
            .readiness(segment)
            .expect("Segment should belong to the runtime closure"),
        &StructRuntimeReadiness::Ready
    );

    let copyable_record = checked
        .semantic_database()
        .record(SemanticQuery::StructCopyableClosure)
        .expect("copyability classification should remain a distinct whole-graph fact");
    let expected_copyable_dependencies = [
        SemanticQuery::StructRuntimeClosure,
        SemanticQuery::StructSignature(segment),
        SemanticQuery::StructSignature(point),
    ];
    assert_eq!(
        copyable_record.dependencies(),
        &expected_copyable_dependencies
    );
    let SemanticFact::StructCopyableClosure(copyable_closure) = copyable_record.fact() else {
        panic!("the copyable-closure query should retain copyability classifications");
    };
    assert_eq!(
        copyable_closure
            .membership(segment)
            .expect("Segment should belong to the copyable classification"),
        &StructCopyableClosureMembership::Member
    );
}

#[test]
fn a_zero_field_struct_is_ready_copyable_and_has_a_zero_parameter_constructor() {
    let checked = check("struct Empty {}\n");
    let (_, empty) = unique_struct_named(&checked, "Empty");
    let signature = checked
        .struct_signature(empty)
        .expect("the zero-field struct should have a checked signature");

    assert!(signature.fields().is_empty());
    assert!(signature.constructor().parameters().is_empty());
    assert_eq!(
        signature.constructor().result_type(),
        signature.checked_type()
    );
    assert_eq!(
        checked.struct_runtime_readiness(empty),
        Some(&StructRuntimeReadiness::Ready)
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(empty),
        Some(&StructCopyableClosureMembership::Member)
    );
}

#[test]
fn tuple_fields_recursively_admit_ready_nominal_and_zero_sized_elements() {
    let checked = check(
        "struct Leaf { let value: Int32 }\n\
         struct Product {\n\
             let mixed: Tuple<Int32, Unit, Leaf>\n\
             let markers: Tuple<Unit, Unit>\n\
             let nested: Tuple<Tuple<Leaf>, Bool>\n\
         }\n",
    );
    let (_, product) = unique_struct_named(&checked, "Product");

    assert_eq!(
        checked.struct_runtime_readiness(product),
        Some(&StructRuntimeReadiness::Ready)
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(product),
        Some(&StructCopyableClosureMembership::Member)
    );
}

#[test]
fn a_valid_int_field_remains_semantic_meaning_outside_both_prototype_closures() {
    let checked = check(
        "struct Root { let leaf: Leaf }\n\
         struct Leaf { let value: Int }\n",
    );
    let (_, root) = unique_struct_named(&checked, "Root");
    let (_, leaf) = unique_struct_named(&checked, "Leaf");
    let root_definition = checked
        .structs()
        .definition(root)
        .expect("Root should retain its indexed field");
    let leaf_definition = checked
        .structs()
        .definition(leaf)
        .expect("Leaf should retain its indexed field");
    let expected_path = [
        root_definition.fields()[0].id(),
        leaf_definition.fields()[0].id(),
    ];

    let Some(StructRuntimeReadiness::Unsupported(runtime_gap)) =
        checked.struct_runtime_readiness(root)
    else {
        panic!("Root should be valid source but unsupported by the current runtime closure");
    };
    assert_eq!(runtime_gap.root(), root);
    assert_eq!(runtime_gap.field_path(), &expected_path);
    assert_eq!(runtime_gap.unsupported_type(), checked.types().int());

    let Some(StructCopyableClosureMembership::Outside(copyable_gap)) =
        checked.struct_copyable_closure_membership(root)
    else {
        panic!("Root should remain outside the initial copyable closure through Leaf.Int");
    };
    assert_eq!(copyable_gap.root(), root);
    assert_eq!(copyable_gap.field_path(), &expected_path);
    assert_eq!(copyable_gap.outside_type(), checked.types().int());
}

#[test]
fn tuple_elements_preserve_the_first_unsupported_leaf_and_nominal_field_path() {
    let checked = check(
        "struct Root { let payload: Tuple<Unit, Leaf> }\n\
         struct Leaf { let values: Tuple<Bool, Int, Int32> }\n",
    );
    let (_, root) = unique_struct_named(&checked, "Root");
    let (_, leaf) = unique_struct_named(&checked, "Leaf");
    let root_definition = checked
        .structs()
        .definition(root)
        .expect("Root should retain its tuple-valued field");
    let leaf_definition = checked
        .structs()
        .definition(leaf)
        .expect("Leaf should retain its tuple-valued field");
    let expected_path = [
        root_definition.fields()[0].id(),
        leaf_definition.fields()[0].id(),
    ];

    let Some(StructRuntimeReadiness::Unsupported(runtime_gap)) =
        checked.struct_runtime_readiness(root)
    else {
        panic!("Root should retain the first unsupported tuple element through Leaf");
    };
    assert_eq!(runtime_gap.field_path(), &expected_path);
    assert_eq!(runtime_gap.unsupported_type(), checked.types().int());

    let Some(StructCopyableClosureMembership::Outside(copyable_gap)) =
        checked.struct_copyable_closure_membership(root)
    else {
        panic!("Root should retain the first outside-copyable tuple element through Leaf");
    };
    assert_eq!(copyable_gap.field_path(), &expected_path);
    assert_eq!(copyable_gap.outside_type(), checked.types().int());
}

#[test]
fn invalid_field_annotations_produce_focused_type_diagnostics_without_closure_noise() {
    let source = "struct UnknownFieldType { let value: Missing }\n\
                  struct NonDataFieldType { let value: Type }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("unknown and non-data field annotations must be rejected");
    let [unknown, non_data] = error.diagnostics() else {
        panic!("each invalid annotation should produce one focused diagnostic");
    };

    assert_eq!(unknown.message(), "unknown type `Missing`");
    assert_eq!(
        unknown.primary().message(),
        "this name does not resolve to a type in the current scope"
    );
    assert_source_extent(
        unknown.primary().span(),
        source.find("Missing").unwrap(),
        "Missing",
    );

    assert_eq!(
        non_data.message(),
        "stored field annotation must denote a data type"
    );
    assert_eq!(non_data.primary().message(), "`Type` is not a data type");
    assert_source_extent(
        non_data.primary().span(),
        source.rfind("Type").unwrap(),
        "Type",
    );
    assert!(error.diagnostics().iter().all(|diagnostic| {
        !diagnostic.message().contains("runtime")
            && !diagnostic.message().contains("copyable")
            && !diagnostic.message().contains("unsupported")
    }));
}

#[test]
fn an_unrelated_invalid_field_dominates_later_gaps_in_both_prototype_closures() {
    let source = "struct Mixed {\n\
                      let invalid: Missing\n\
                      let validButUnsupported: Int\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the unknown field type should invalidate the declaration");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid field should remain the only source diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown type `Missing`");
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("Missing").unwrap(),
        "Missing",
    );
}

#[test]
fn implementation_local_structs_stop_at_their_rigid_environment_boundary() {
    let source = "implement Int32 {\n\
                      struct Nested { let value: Int32 }\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("implementation-local structs need an enclosing rigid environment");
    let [diagnostic] = error.diagnostics() else {
        panic!("one implementation-local struct should produce one capability diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "struct declarations inside implementations are not checked yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "move this struct to module scope for the current prototype"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("struct").unwrap(),
        "struct",
    );
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

#[test]
fn direct_mutual_and_alias_exposed_cycles_choose_deterministic_closing_annotations() {
    assert_containment_cycle(
        "struct Direct { let next: Direct }\n",
        "Direct",
        "containment cycle: Direct -> Direct",
    );
    assert_containment_cycle(
        "struct Left { let right: Right }\n\
         struct Right { let left: Left }\n",
        "Left",
        "containment cycle: Left -> Right -> Left",
    );
    assert_containment_cycle(
        "alias AliasToNode = Node\n\
         struct Node { let next: AliasToNode }\n",
        "AliasToNode",
        "containment cycle: Node -> Node",
    );
}

#[test]
fn tuple_mediated_cycles_choose_the_owning_field_annotations() {
    assert_containment_cycle(
        "struct Direct { let next: Tuple<Direct> }\n",
        "Tuple<Direct>",
        "containment cycle: Direct -> Direct",
    );
    assert_containment_cycle(
        "struct Left { let right: Tuple<Unit, Right> }\n\
         struct Right { let left: Tuple<Left, Bool> }\n",
        "Tuple<Left, Bool>",
        "containment cycle: Left -> Right -> Left",
    );
    assert_containment_cycle(
        "alias WrappedNode = Tuple<Unit, Node>\n\
         struct Node { let next: WrappedNode }\n",
        "WrappedNode",
        "containment cycle: Node -> Node",
    );
}

#[test]
fn tuple_mediated_cycle_poison_dominates_an_earlier_runtime_gap() {
    let source = "struct Loop {\n\
                      let unsupported: Int\n\
                      let next: Tuple<Loop>\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the tuple-mediated cycle should invalidate the declaration");
    let [diagnostic] = error.diagnostics() else {
        panic!("the source-invalid cycle should remain the sole diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "recursive by-value struct containment"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("Tuple<Loop>").unwrap(),
        "Tuple<Loop>",
    );
}

#[test]
fn a_cycle_contributed_by_a_nested_struct_scrap_points_to_the_leaf_annotation() {
    let texts = [
        "struct Node {\n    <<fields>>\n}\n",
        "<<fields>>=\n<<recursive-field>>\n",
        "<<recursive-field>>=\nlet next: Node\n",
    ];
    let parsed = parse_struct_scrap_document(&texts);
    let modules = [ModuleSyntaxInput::new(0, &parsed.module)];
    let scrap_input = ParsedScrapSyntaxInput::new(&[], &parsed.struct_body_scraps, &[]);
    let error =
        check_modules_with_scrap_input(parsed.environment.kernel_input(), &modules, scrap_input)
            .expect_err("the scrap-contributed Node field should form a direct value cycle");
    let [diagnostic] = error.diagnostics() else {
        panic!("the nested scrap cycle should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "recursive by-value struct containment"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this field completes a by-value containment cycle"
    );
    assert_eq!(
        diagnostic.primary().span().source_id(),
        parsed.lexed_code_blocks[2].span().source_id()
    );
    assert_source_extent(
        diagnostic.primary().span(),
        texts[2].rfind("Node").unwrap(),
        "Node",
    );
}

fn assert_containment_cycle(source: &str, closing_annotation: &str, expected_note: &str) {
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("recursive by-value containment must be rejected");
    let [diagnostic] = error.diagnostics() else {
        panic!("one cyclic component should produce one deterministic diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "recursive by-value struct containment"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this field completes a by-value containment cycle"
    );
    let expected_offset = source
        .rfind(closing_annotation)
        .expect("the closing annotation should occur after the nominal declaration name");
    assert_source_extent(
        diagnostic.primary().span(),
        expected_offset,
        closing_annotation,
    );
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message() == expected_note));
}

fn check(source: &str) -> CheckedProgram {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("the struct program should pass semantic checking")
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn unique_struct_named(program: &CheckedProgram, name: &str) -> (DeclRef, StructID) {
    let declaration = unique_declaration_named(program, name);
    let DeclContentKind::Struct(structure) = program
        .declarations()
        .content(declaration.content())
        .expect("the named struct content should resolve")
        .kind()
    else {
        panic!("`{name}` should denote a struct declaration");
    };

    (declaration, structure.struct_id())
}

fn assert_source_extent(actual: Span, expected_offset: usize, expected_text: &str) {
    assert_eq!(actual.start().offset(), expected_offset);
    assert_eq!(actual.end().offset(), expected_offset + expected_text.len());
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}

struct ParsedStructScrapDocument {
    environment: StandardKernelEnvironment,
    lexed_code_blocks: Vec<lace_lex::LexedCodeBlock>,
    module: ModuleSyntax,
    struct_body_scraps: Vec<ParsedStructBodyScrapReference>,
}

/// Resolves the two-level struct-body scrap used by the provenance contract.
///
/// The returned lexical blocks stay available so the test can compare the
/// diagnostic's source identity and block-local byte range with the definition
/// that contributed the cyclic field.
///
fn parse_struct_scrap_document(texts: &[&str]) -> ParsedStructScrapDocument {
    let mut environment = StandardKernelEnvironment::new();
    let sources = environment.sources_mut();
    let lexed_code_blocks = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id =
                sources.add_source(format!("struct-signature-block-{index}.lace"), *text);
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
    .expect("the struct-body scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed_code_blocks[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the struct module"),
    )
    .expect("the struct module should parse");
    let [DeclarationSyntax::Struct(structure)] = module.declarations() else {
        panic!("the module should contain exactly one struct declaration");
    };
    let [StructBodyElementSyntax::ScrapReference(reference)] = structure.body().elements() else {
        panic!("the struct body should contain exactly one scrap reference");
    };
    let outer_reference =
        parse_resolved_struct_body_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
            .expect("the resolved definition should parse under struct-body grammar");
    let [outer_definition] = outer_reference.definition_bodies() else {
        panic!("the outer reference should resolve to one definition body");
    };
    let [StructBodyElementSyntax::ScrapReference(inner_reference)] =
        outer_definition.body().elements()
    else {
        panic!("the outer definition should contain exactly one nested reference");
    };
    let inner_reference = parse_resolved_struct_body_scrap_reference(
        &lexed_code_blocks,
        &graph,
        outer_definition.code_block_index(),
        inner_reference,
    )
    .expect("the nested definition should parse under struct-body grammar");

    ParsedStructScrapDocument {
        environment,
        lexed_code_blocks,
        module,
        struct_body_scraps: vec![outer_reference, inner_reference],
    }
}
