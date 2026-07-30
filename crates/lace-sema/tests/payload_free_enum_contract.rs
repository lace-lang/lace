//! Public semantic contracts for payload-free nominal closed sums.
//!
//! A **nominal enum identity** belongs to one source declaration, while an
//! **enum case identity** combines that owner with the case's flattened ordinal.
//! Direct and literate case syntax therefore form one stable store inventory
//! without turning cases into lexical declarations or separately nameable
//! types. Construction produces the owning enum type, and ordinary value
//! copying, parameter passage, and return preserve that same nominal identity.
//!
//! Visibility is a use-site projection over the complete store. It publishes
//! visible case identities plus only the fact that additional inhabited cases
//! exist; hidden names, counts, payloads, spans, and identities do not escape.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, CheckedProgram, DeclContentKind,
    DeclarationVisibility, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement,
    ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, SemanticError,
    StructCopyableClosureMembership, StructRuntimeReadiness, SyntaxID, TypeData,
};
use lace_source::{BytePosition, Span};
use lace_syntax::{
    parse_resolved_enum_body_scrap_reference, DeclarationSyntax, EnumBodyElementSyntax,
    ModuleSyntax, ParsedEnumBodyScrapReference,
};

#[test]
fn enum_and_case_identities_are_owner_qualified_and_source_stable() {
    let checked = check(
        "enum First { case Same; case Other }\n\
         enum Second { case Same }\n\
         func make() -> First { return First.Same() }\n\
         func preserve(value: First) -> First { return value }\n",
    );
    let first = enum_named(&checked, "First");
    let second = enum_named(&checked, "Second");
    let [first_same, first_other] = first.cases() else {
        panic!("First should retain two cases");
    };
    let [second_same] = second.cases() else {
        panic!("Second should retain one case");
    };

    assert_ne!(first.id(), second.id());
    assert_eq!(first_same.id().owner(), first.id());
    assert_eq!(first_other.id().owner(), first.id());
    assert_eq!(second_same.id().owner(), second.id());
    assert_ne!(first_same.id(), second_same.id());
    assert_eq!(first_same.id().ordinal(), 0);
    assert_eq!(first_other.id().ordinal(), 1);
    assert_ne!(first_same.source().syntax(), first_other.source().syntax());

    let NameLookup::Unique(first_binding) = checked
        .declarations()
        .lookup(checked.module_scope(), "First")
    else {
        panic!("First should retain one nominal declaration binding");
    };
    assert!(matches!(
        checked
            .declarations()
            .content(first_binding.declaration().content())
            .expect("the selected First content should exist")
            .kind(),
        DeclContentKind::Enum(content) if content.enum_id() == first.id()
    ));

    let construction = returned_enum_construction(function_named(&checked, "make"));
    assert_eq!(construction.case(), first_same.id());
    assert!(matches!(
        checked.types().data(construction.checked_type().type_id()),
        Some(TypeData::Enum(data)) if data.enum_id() == first.id()
    ));
}

#[test]
fn construction_copy_parameter_and_return_keep_one_nominal_type() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         func relay(value: Direction) -> Direction { return value }\n\
         func choose() -> Direction {\n\
             let original = Direction.North()\n\
             let copy = original\n\
             return relay(copy)\n\
         }\n",
    );
    let direction = enum_named(&checked, "Direction");
    let relay = function_named(&checked, "relay");
    let choose = function_named(&checked, "choose");

    for function in [relay, choose] {
        assert!(matches!(
            checked.types().data(function.return_type().type_id()),
            Some(TypeData::Enum(data)) if data.enum_id() == direction.id()
        ));
    }
}

#[test]
fn payload_free_enums_are_ready_copyable_struct_leaves() {
    let checked = check(
        "enum Direction { case North; case South }\n\
         struct Compass { let direction: Direction }\n\
         func duplicate(value: Compass) -> Compass {\n\
             let copy = value\n\
             return copy\n\
         }\n\
         func make() -> Compass {\n\
             return Compass(direction: Direction.North())\n\
         }\n",
    );
    let compass = checked
        .structs()
        .definitions()
        .find(|definition| definition.name() == "Compass")
        .expect("Compass should retain one nominal struct definition");

    assert_eq!(
        checked.struct_runtime_readiness(compass.id()),
        Some(&StructRuntimeReadiness::Ready)
    );
    assert_eq!(
        checked.struct_copyable_closure_membership(compass.id()),
        Some(&StructCopyableClosureMembership::Member)
    );
}

#[test]
fn nested_enum_body_scraps_flatten_in_resolver_order_with_leaf_provenance() {
    let texts = [
        "enum Direction {\ncase North\n<<middle>>\ncase West\n}\n",
        "<<middle>>+=\ncase South\n<<center>>\n",
        "<<middle>>+=\ncase East\n",
        "<<center>>=\ncase Center\n",
    ];
    let parsed = parse_enum_scrap_document(&texts);
    let modules = [ModuleSyntaxInput::new(0, &parsed.module)];
    let scrap_input =
        ParsedScrapSyntaxInput::empty().with_enum_body_references(&parsed.enum_body_scraps);
    let checked =
        check_modules_with_scrap_input(parsed.environment.kernel_input(), &modules, scrap_input)
            .expect("the resolved enum-body scraps should form one complete definition");
    let direction = enum_named(&checked, "Direction");
    let [north, south, center, east, west] = direction.cases() else {
        panic!("the flattened enum should retain all five cases");
    };

    assert_eq!(
        direction
            .cases()
            .iter()
            .map(|case| case.name())
            .collect::<Vec<_>>(),
        ["North", "South", "Center", "East", "West"],
    );
    for (ordinal, case) in direction.cases().iter().enumerate() {
        assert_eq!(case.id().owner(), direction.id());
        assert_eq!(case.id().ordinal(), ordinal);
    }

    assert!(north.source().is_direct());
    assert_eq!(south.source().expansion_path().len(), 1);
    assert_eq!(center.source().expansion_path().len(), 2);
    assert_eq!(east.source().expansion_path().len(), 1);
    assert!(west.source().is_direct());
    assert_eq!(
        center.source().expansion_path()[0].reference().raw_name(),
        "middle"
    );
    assert_eq!(
        center.source().expansion_path()[1].reference().raw_name(),
        "center"
    );

    let leaf_code_blocks = direction
        .cases()
        .iter()
        .map(|case| {
            checked
                .declarations()
                .syntax(case.source().syntax())
                .expect("each case should retain indexed leaf syntax")
                .origin()
                .code_block_index()
        })
        .collect::<Vec<_>>();
    assert_eq!(leaf_code_blocks, [0, 1, 3, 2, 0]);
}

#[test]
fn a_use_site_inventory_hides_case_details_behind_one_opaque_fact() {
    let checked = check("enum Direction { case North; case South; case East }\n");
    let direction = enum_named(&checked, "Direction");
    let [north, south, east] = direction.cases() else {
        panic!("Direction should retain three implementation-known cases");
    };
    let visibility = SelectedSyntaxVisibility::new([direction.syntax(), north.source().syntax()]);
    let inventory = checked
        .enums()
        .case_use_site_inventory(direction.id(), &visibility)
        .expect("the enum should form one use-site case inventory");

    assert_eq!(inventory.enum_id(), direction.id());
    assert_eq!(inventory.visible_cases(), [north.id()]);
    assert!(inventory.has_additional_inhabited_cases());
    assert_eq!(
        checked
            .enums()
            .visible_case_named(direction.id(), "South", &visibility)
            .expect("the enum owner should be local"),
        None,
    );
    assert_eq!(
        checked
            .enums()
            .visible_case_named(direction.id(), "Missing", &visibility)
            .expect("the enum owner should be local"),
        None,
    );
    assert!(!inventory.visible_cases().contains(&south.id()));
    assert!(!inventory.visible_cases().contains(&east.id()));
}

#[test]
fn duplicate_cases_point_back_to_the_first_owner_local_spelling() {
    let source = "enum Direction { case North; case North }\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("one duplicate case should produce one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "duplicate enum case `North`");
    assert_eq!(
        diagnostic.primary().message(),
        "this case name is already used by the same enum"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("North").unwrap(),
        "North",
    );
    let [first] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first case");
    };
    assert_eq!(first.message(), "first declared here");
    assert_source_extent(first.span(), source.find("North").unwrap(), "North");
}

#[test]
fn generic_enum_rejection_belongs_to_enum_semantic_indexing() {
    let source = "enum Optional<T> { case None }\n";
    let error = check_error(source);
    let [diagnostic] = error.diagnostics() else {
        panic!("one generic enum should produce one capability diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic enum declarations are not implemented yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the parser preserves this telescope for its later semantic milestone"
    );
    assert_source_extent(diagnostic.primary().span(), 0, "enum");
}

#[test]
fn case_operations_require_direct_payload_free_invocation() {
    let cases = [
        (
            "enum Direction { case North }\n\
             func invalid() -> Direction { return Direction.North }\n",
            "enum case construction requires a direct call",
        ),
        (
            "enum Direction { case North }\n\
             func invalid() -> Direction { return Direction.Missing() }\n",
            "enum `Direction` has no visible case named `Missing`",
        ),
        (
            "enum Direction { case North }\n\
             func invalid() -> Direction { return Direction.North(1) }\n",
            "payload-free enum case `Direction.North` expects 0 arguments, but 1 was provided",
        ),
    ];

    for (source, expected_message) in cases {
        let error = check_error(source);
        let [diagnostic] = error.diagnostics() else {
            panic!("each invalid case operation should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

struct SelectedSyntaxVisibility {
    visible: Vec<SyntaxID>,
}

impl SelectedSyntaxVisibility {
    fn new(visible: impl IntoIterator<Item = SyntaxID>) -> Self {
        Self {
            visible: visible.into_iter().collect(),
        }
    }
}

impl DeclarationVisibility for SelectedSyntaxVisibility {
    fn is_declaration_visible(&self, syntax: SyntaxID) -> bool {
        self.visible.contains(&syntax)
    }
}

fn enum_named<'program>(
    checked: &'program CheckedProgram,
    expected_name: &str,
) -> &'program lace_sema::EnumDefinition {
    checked
        .enums()
        .definitions()
        .find(|definition| definition.name() == expected_name)
        .unwrap_or_else(|| panic!("checked semantics should contain enum `{expected_name}`"))
}

fn function_named<'program>(
    checked: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_enum_construction(
    function: &HIRFunction,
) -> &lace_sema::HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the function should contain one return");
    };
    let HIRExpression::Coercion(coercion) = statement.expression() else {
        panic!("the return should retain identity conversion evidence");
    };
    let HIRExpression::EnumCaseConstruction(construction) = coercion.operand() else {
        panic!("the returned operand should construct an enum case");
    };
    construction
}

fn check(source: &str) -> CheckedProgram {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("the payload-free enum contract should check")
}

fn check_error(source: &str) -> SemanticError {
    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid payload-free enum should be diagnosed")
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), source)
}

struct ParsedEnumScrapDocument {
    environment: StandardKernelEnvironment,
    module: ModuleSyntax,
    enum_body_scraps: Vec<ParsedEnumBodyScrapReference>,
}

/// Resolves the nested enum-body scraps used by the provenance contract.
///
/// The parser preserves one record per reference occurrence. Semantic
/// flattening must join those records recursively while retaining the code
/// block that owns each leaf case syntax.
fn parse_enum_scrap_document(texts: &[&str]) -> ParsedEnumScrapDocument {
    let mut environment = StandardKernelEnvironment::new();
    let sources = environment.sources_mut();
    let lexed_code_blocks = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("enum-scrap-block-{index}.lace"), *text);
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
    .expect("the enum-body scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed_code_blocks[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the enum module"),
    )
    .expect("the enum module should parse");
    let [DeclarationSyntax::Enum(enumeration)] = module.declarations() else {
        panic!("the module should contain exactly one enum declaration");
    };
    let [EnumBodyElementSyntax::Case(_), EnumBodyElementSyntax::ScrapReference(middle_reference), EnumBodyElementSyntax::Case(_)] =
        enumeration.body().elements()
    else {
        panic!("the enum body should retain direct cases around the middle scrap");
    };
    let middle =
        parse_resolved_enum_body_scrap_reference(&lexed_code_blocks, &graph, 0, middle_reference)
            .expect("the appending middle definitions should parse as enum cases");
    let [first_middle, _second_middle] = middle.definition_bodies() else {
        panic!("middle should retain both appending definition bodies");
    };
    let [EnumBodyElementSyntax::Case(_), EnumBodyElementSyntax::ScrapReference(center_reference)] =
        first_middle.body().elements()
    else {
        panic!("the first middle definition should contain South and center");
    };
    let center = parse_resolved_enum_body_scrap_reference(
        &lexed_code_blocks,
        &graph,
        first_middle.code_block_index(),
        center_reference,
    )
    .expect("the nested center definition should parse as enum cases");

    ParsedEnumScrapDocument {
        environment,
        module,
        enum_body_scraps: vec![middle, center],
    }
}

fn assert_source_extent(actual: Span, expected_offset: usize, expected_text: &str) {
    assert_eq!(actual.start().offset(), expected_offset);
    assert_eq!(actual.end().offset(), expected_offset + expected_text.len());
}
