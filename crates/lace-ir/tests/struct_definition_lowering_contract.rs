//! Public contracts for complete nominal struct definitions in generic LIR.
//!
//! These tests observe the semantic-to-LIR definition boundary independently
//! from aggregate value operations. They prove that definition identity,
//! canonical nominal and structural type terms, field order, source evidence,
//! mutability, and module presentation all survive translation. Recursive tuple
//! fields additionally prove that structural layers neither erase nominal
//! children nor collapse nonempty all-Unit products.
//!

use lace_frontend_test_support::ParsedPlainModule;
use lace_ir::{
    dump_lir_program, GenericLIRBindingOrigin, GenericLIRBuiltinType,
    GenericLIRCompileTimeTermKind, GenericLIRConcreteValue, GenericLIRDeclarationKind,
    GenericLIRProgram, GenericLIRStoredFieldMutability, GenericLIRStructDefinition, GenericLIRType,
};
use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::{
    check_module, check_module_with_scraps, check_modules_with_prelude_and_scraps, CheckedProgram,
    KernelSyntaxInput, ModuleSyntaxInput, PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::{DeclarationSyntax, ModuleSyntax, ParsedDeclarationScrapReference};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn ready_definitions_preserve_forward_nominal_fields_and_logical_order() {
    let source = "alias Coordinate = Int32\n\
                  struct Empty {}\n\
                  struct Wrapper {\n\
                      var active: Bool\n\
                      let point: Point\n\
                      let marker: Unit\n\
                  }\n\
                  struct Point {\n\
                      let x: Coordinate\n\
                      let y: Int32\n\
                  }\n\
                  func preserve(value: Point) -> Point { return value }\n";
    let checked = checked_program(source);
    let semantic_definitions = checked.structs().definitions().collect::<Vec<_>>();
    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the runtime-ready struct fixture should lower to generic LIR");
    let [empty, wrapper, point] = lir.struct_definitions() else {
        panic!("the three source structs should publish three complete definitions");
    };
    for (lowered, semantic) in [empty, wrapper, point]
        .into_iter()
        .zip(semantic_definitions)
    {
        assert_eq!(lowered.source_span(), semantic.span());
        assert_eq!(lowered.name_span(), semantic.name_span());
        assert_eq!(lowered.fields().len(), semantic.fields().len());
        for (lowered_field, semantic_field) in lowered.fields().iter().zip(semantic.fields()) {
            assert_eq!(lowered_field.name(), semantic_field.name());
            assert_eq!(lowered_field.source_span(), semantic_field.span());
            assert_eq!(lowered_field.name_span(), semantic_field.name_span());
            assert_eq!(
                lowered_field.annotation_span(),
                semantic_field.annotation_span()
            );
        }
    }

    assert_eq!(
        lir.modules()[0].structs(),
        &[empty.id(), wrapper.id(), point.id()]
    );
    assert!(empty.fields().is_empty());
    assert_nominal_type(&lir, empty);
    assert_nominal_type(&lir, wrapper);
    assert_nominal_type(&lir, point);

    let [active, wrapped_point, marker] = wrapper.fields() else {
        panic!("Wrapper should preserve all three logical fields");
    };
    assert_eq!(
        [
            active.id().ordinal(),
            wrapped_point.id().ordinal(),
            marker.id().ordinal()
        ],
        [0, 1, 2]
    );
    assert!(wrapper
        .fields()
        .iter()
        .all(|field| field.id().structure() == wrapper.id()));
    assert_eq!(active.name(), "active");
    assert_eq!(
        active.mutability(),
        GenericLIRStoredFieldMutability::Mutable
    );
    assert_builtin_type(&lir, active.declared_type(), GenericLIRBuiltinType::Bool);
    assert_eq!(wrapped_point.name(), "point");
    assert_eq!(wrapped_point.declared_type(), point.type_());
    assert_eq!(marker.name(), "marker");
    assert_builtin_type(&lir, marker.declared_type(), GenericLIRBuiltinType::Unit);

    let [x, y] = point.fields() else {
        panic!("Point should preserve both source fields");
    };
    assert_eq!([x.name(), y.name()], ["x", "y"]);
    assert_eq!(x.mutability(), GenericLIRStoredFieldMutability::Immutable);
    assert_builtin_type(&lir, x.declared_type(), GenericLIRBuiltinType::Int32);
    assert_eq!(
        x.declared_type(),
        y.declared_type(),
        "the transparent Coordinate alias should normalize before LIR"
    );
    let preserve = lir
        .functions()
        .iter()
        .find(|function| declaration_name(&lir, function.declaration()) == "preserve")
        .expect("the nominally typed function should lower");
    assert_eq!(preserve.parameters()[0].type_(), point.type_());
    assert_eq!(preserve.return_type(), point.type_());
    assert_eq!(
        dump_lir_program(&lir),
        concat!(
            "module\n",
            "  struct Empty\n",
            "  struct Wrapper\n",
            "    var active: Bool\n",
            "    let point: Point\n",
            "    let marker: Unit\n",
            "  struct Point\n",
            "    let x: Int32\n",
            "    let y: Int32\n",
            "  function preserve(value: Point) -> Point\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      return %0\n",
        )
    );

    let monomorphic = lace_ir::monomorphize_lir(&lir)
        .expect("the reachable Point signature should carry its nominal definition");
    let [definition] = monomorphic.struct_definitions() else {
        panic!("only Point is reachable from a native function root")
    };
    assert_eq!(definition.display_name(), "Point");
    assert_eq!(
        monomorphic.functions()[0].parameters()[0].type_(),
        lace_ir::MonomorphicLIRType::Struct(definition.id())
    );
    assert_eq!(
        monomorphic.functions()[0].return_type(),
        lace_ir::MonomorphicLIRType::Struct(definition.id())
    );
}

#[test]
fn tuple_valued_fields_retain_recursive_structural_types_and_nominal_children() {
    let lir = lower(
        "struct Leaf { let value: Int32 }\n\
         struct Product {\n\
             let mixed: Tuple<Int32, Unit, Leaf>\n\
             let markers: Tuple<Unit, Unit>\n\
             let nested: Tuple<Tuple<Leaf>, Bool>\n\
         }\n",
    );
    let [leaf, product] = lir.struct_definitions() else {
        panic!("both source structs should retain complete generic-LIR definitions");
    };
    let [mixed, markers, nested] = product.fields() else {
        panic!("Product should preserve all three tuple-valued fields");
    };

    let GenericLIRCompileTimeTermKind::TupleType {
        elements: mixed_elements,
    } = lir
        .term(mixed.declared_type().term())
        .expect("the mixed field type should resolve")
        .kind()
    else {
        panic!("the mixed field should retain one structural tuple type");
    };
    assert_eq!(mixed_elements.len(), 3);
    assert_builtin_type(&lir, mixed_elements[0], GenericLIRBuiltinType::Int32);
    assert_builtin_type(&lir, mixed_elements[1], GenericLIRBuiltinType::Unit);
    assert_eq!(mixed_elements[2], leaf.type_());

    let GenericLIRCompileTimeTermKind::TupleType {
        elements: marker_elements,
    } = lir
        .term(markers.declared_type().term())
        .expect("the marker field type should resolve")
        .kind()
    else {
        panic!("the marker field should retain one nonempty structural tuple type");
    };
    assert_eq!(marker_elements.len(), 2);
    assert!(marker_elements.iter().all(|element| {
        lir.term(element.term()).is_some_and(|term| {
            term.kind()
                == &GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                    GenericLIRBuiltinType::Unit,
                ))
        })
    }));

    let GenericLIRCompileTimeTermKind::TupleType {
        elements: nested_elements,
    } = lir
        .term(nested.declared_type().term())
        .expect("the nested field type should resolve")
        .kind()
    else {
        panic!("the nested field should retain one outer tuple type");
    };
    let GenericLIRCompileTimeTermKind::TupleType {
        elements: nested_leaf,
    } = lir
        .term(nested_elements[0].term())
        .expect("the nested tuple element type should resolve")
        .kind()
    else {
        panic!("the first outer element should retain its singleton tuple type");
    };
    assert_eq!(nested_leaf, &[leaf.type_()]);
    assert_builtin_type(&lir, nested_elements[1], GenericLIRBuiltinType::Bool);
}

#[test]
fn a_shadowed_prelude_struct_is_retained_but_hidden_from_user_presentation() {
    let lir = lower_with_prelude(
        "struct Value { let fromPrelude: Int32 }\n",
        "struct Value { let fromUser: Bool }\n",
    );
    let prelude = lir
        .struct_definitions()
        .iter()
        .find(|definition| {
            definition_name(&lir, definition) == "Value"
                && matches!(
                    definition_origin(&lir, definition),
                    GenericLIRBindingOrigin::Prelude { .. }
                )
        })
        .expect("the prelude nominal definition should remain present");
    let user = lir
        .struct_definitions()
        .iter()
        .find(|definition| {
            definition_name(&lir, definition) == "Value"
                && matches!(
                    definition_origin(&lir, definition),
                    GenericLIRBindingOrigin::PrimarySource { .. }
                )
        })
        .expect("the user nominal definition should remain present");
    let prelude_declaration = lir
        .declaration(prelude.declaration())
        .expect("the prelude nominal declaration should resolve");
    let user_declaration = lir
        .declaration(user.declaration())
        .expect("the user nominal declaration should resolve");

    assert!(matches!(
        lir.binding(prelude_declaration.binding())
            .expect("the prelude nominal binding should resolve")
            .origin(),
        GenericLIRBindingOrigin::Prelude { .. }
    ));
    assert!(matches!(
        lir.binding(user_declaration.binding())
            .expect("the user nominal binding should resolve")
            .origin(),
        GenericLIRBindingOrigin::PrimarySource { .. }
    ));
    assert_ne!(prelude.id(), user.id());
    assert_ne!(prelude.type_(), user.type_());
    assert_eq!(lir.modules()[0].structs(), &[user.id()]);
    assert_eq!(
        dump_lir_program(&lir),
        "module\n  struct Value\n    let fromUser: Bool\n"
    );
}

#[test]
fn equal_field_shapes_remain_distinct_nominal_types_and_program_owned_ids() {
    let source = "struct Left { let value: Int32 }\n\
                  struct Right { let value: Int32 }\n";
    let first = lower(source);
    let second = lower(source);
    let [left, right] = first.struct_definitions() else {
        panic!("both same-shaped source structs should remain present");
    };

    assert_ne!(left.id(), right.id());
    assert_ne!(left.declaration(), right.declaration());
    assert_ne!(left.type_(), right.type_());
    assert_eq!(
        left.fields()[0].declared_type(),
        right.fields()[0].declared_type()
    );
    assert_eq!(
        first.stored_field(left.fields()[0].id()),
        Some(&left.fields()[0])
    );
    assert_eq!(
        first.struct_definition(second.struct_definitions()[0].id()),
        None
    );
    assert_eq!(
        first.stored_field(second.struct_definitions()[0].fields()[0].id()),
        None
    );
}

#[test]
fn a_declaration_scrap_keeps_reference_module_membership_not_definition_span_ownership() {
    let source = "<<product declarations>>\n\
                  <<product declarations>>=\n\
                  struct FromScrap { let value: Int32 }\n";
    let parsed = parse_source_with_declaration_scrap(source);
    let checked = check_module_with_scraps(
        KernelSyntaxInput::new(parsed.kernel.module()),
        0,
        &parsed.module,
        &parsed.declaration_scraps,
        &[],
    )
    .expect("the declaration scrap should contribute one valid struct");
    let [semantic_structure] = checked.primary_hir_module().nominal_structs() else {
        panic!("the referencing module should own the scrap-contributed struct");
    };
    let semantic_definition = checked
        .structs()
        .definition(*semantic_structure)
        .expect("the presented semantic struct should resolve");

    assert!(
        semantic_definition.span().start()
            >= checked.primary_module().source_chunks()[0].span().end(),
        "the definition syntax intentionally lies outside the referencing module chunk"
    );
    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the scrap-contributed ready struct should lower");
    let [lowered_structure] = lir.modules()[0].structs() else {
        panic!("generic LIR should preserve the semantic presentation owner");
    };
    assert_eq!(
        lir.struct_definition(*lowered_structure)
            .expect("the presented LIR struct should resolve")
            .source_span(),
        semantic_definition.span()
    );
}

fn definition_name<'program>(
    program: &'program GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
) -> &'program str {
    let declaration = program
        .declaration(definition.declaration())
        .expect("the nominal declaration should resolve");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("the source-authored nominal binding should retain its name")
}

fn definition_origin(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
) -> GenericLIRBindingOrigin {
    let declaration = program
        .declaration(definition.declaration())
        .expect("the nominal declaration should resolve");
    program
        .binding(declaration.binding())
        .expect("the nominal binding should resolve")
        .origin()
}

fn assert_nominal_type(program: &GenericLIRProgram, definition: &GenericLIRStructDefinition) {
    let term = program
        .term(definition.type_().term())
        .expect("the definition's canonical nominal type should resolve");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(
            GenericLIRConcreteValue::NominalStructType(structure)
        ) if *structure == definition.id()
    ));
    let declaration = program
        .declaration(definition.declaration())
        .expect("the nominal declaration should resolve");
    assert_eq!(
        declaration.kind(),
        GenericLIRDeclarationKind::Struct(definition.id())
    );
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(type_.term())
        .expect("the stored field type should resolve");
    assert_eq!(
        term.kind(),
        &GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(expected))
    );
}

fn declaration_name(
    program: &GenericLIRProgram,
    declaration: lace_ir::GenericLIRDeclarationID,
) -> &str {
    let declaration = program
        .declaration(declaration)
        .expect("the declaration should resolve");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("the source declaration should retain its name")
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lace_ir::lower_checked_program(&checked)
        .expect("the runtime-ready struct fixture should lower to generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the struct fixture should pass semantic analysis")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("struct-definition-lowering-contract.lace", text)
}

fn lower_with_prelude(prelude_text: &str, user_text: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let complete_prelude = format!("{EMBEDDED_PRELUDE_SOURCE}\n{prelude_text}");
    let prelude_id = sources.add_source("<struct-definition-prelude>", complete_prelude);
    let user_id = sources.add_source("struct-definition-user.lace", user_text);
    let prelude = parse_source(&sources, prelude_id);
    let user = parse_source(&sources, user_id);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("same-named user and prelude structs should check in distinct lookup scopes");

    lace_ir::lower_checked_program(&checked)
        .expect("runtime-ready user and prelude structs should lower together")
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}

struct ParsedSourceWithDeclarationScrap {
    kernel: ParsedPlainModule,
    module: ModuleSyntax,
    declaration_scraps: Vec<ParsedDeclarationScrapReference>,
}

fn parse_source_with_declaration_scrap(text: &str) -> ParsedSourceWithDeclarationScrap {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("struct-definition-scrap-contract.lace.md", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain one referencing module chunk");
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the declaration scrap should resolve");
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the referencing module should parse");
    let [DeclarationSyntax::ScrapReference(reference)] = module.declarations() else {
        panic!("the module chunk should contain one declaration scrap reference");
    };
    let declaration_scrap =
        lace_syntax::parse_resolved_declaration_scrap_reference(&[lexed], &graph, 0, reference)
            .expect("the resolved declaration definition should parse");

    ParsedSourceWithDeclarationScrap {
        kernel,
        module,
        declaration_scraps: vec![declaration_scrap],
    }
}
