//! Public contracts for nominal products at the sealed runtime-LIR boundary.
//!
//! Monomorphization publishes only reachable nominal instances, but it must
//! publish their complete transitive field-type closure before any function
//! body can refer to them. Structs, constructors, and fields keep typed,
//! owner-qualified identities: an equal field sequence never makes two source
//! declarations interchangeable. Logical fields and SSA values also remain
//! present for `Unit`; zero-sized physical representation is a later lowering
//! decision.

use lace_ir::{
    dump_monomorphic_lir, lower_checked_program, monomorphize_lir, MonomorphicLIRFunction,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRStoredFieldMutability,
    MonomorphicLIRStructDefinition, MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn nested_definitions_and_all_aggregate_operations_seal_as_one_nominal_graph() {
    const SOURCE: &str = "struct Outer { var inner: Inner\n let marker: Unit }\n\
         struct Inner { var value: Int32 }\n\
         func make(value: Int32) -> Outer {\n\
             return Outer(inner: Inner(value: value), marker: ())\n\
         }\n\
         func replace(input: Outer, replacement: Int32) -> Int32 {\n\
             var current = input\n\
             current.inner.value = replacement\n\
             return current.inner.value\n\
         }\n";
    let first = monomorphize(SOURCE);
    let second = monomorphize(SOURCE);

    assert_eq!(dump_monomorphic_lir(&first), dump_monomorphic_lir(&second));
    let outer = struct_named(&first, "Outer");
    let inner = struct_named(&first, "Inner");
    assert_eq!(first.struct_definitions().len(), 2);
    assert_eq!(
        first
            .struct_definition_for_constructor(outer.constructor())
            .map(MonomorphicLIRStructDefinition::id),
        Some(outer.id())
    );
    assert_eq!(outer.constructor().structure(), outer.id());
    assert_eq!(outer.fields()[0].id().structure(), outer.id());
    assert_eq!(outer.fields()[0].id().ordinal(), 0);
    assert_eq!(
        outer.fields()[0].type_(),
        MonomorphicLIRType::Struct(inner.id())
    );
    assert_eq!(
        outer.fields()[0].mutability(),
        MonomorphicLIRStoredFieldMutability::Mutable
    );
    assert_eq!(outer.fields()[1].type_(), MonomorphicLIRType::Unit);
    assert_eq!(
        outer.fields()[1].mutability(),
        MonomorphicLIRStoredFieldMutability::Immutable
    );

    let make = function_named(&first, "make");
    let [inner_construct, unit, outer_construct] = make.blocks()[0].instructions() else {
        panic!("make should construct Inner, retain Unit, and construct Outer")
    };
    assert_constructs(inner_construct.kind(), inner);
    assert!(matches!(
        unit.kind(),
        MonomorphicLIRInstructionKind::UnitConstant
    ));
    assert_constructs(outer_construct.kind(), outer);
    assert_eq!(
        outer_construct.result_type(),
        MonomorphicLIRType::Struct(outer.id())
    );
    let MonomorphicLIRInstructionKind::ConstructStruct { initializers, .. } =
        outer_construct.kind()
    else {
        unreachable!("the preceding assertion identifies construction")
    };
    assert_eq!(initializers[0].field(), outer.fields()[0].id());
    assert_eq!(initializers[0].value(), inner_construct.result());
    assert_eq!(initializers[1].field(), outer.fields()[1].id());
    assert_eq!(initializers[1].value(), unit.result());

    let replace = function_named(&first, "replace");
    let instructions = replace
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .collect::<Vec<_>>();
    assert!(instructions.iter().any(|instruction| matches!(
        instruction.kind(),
        MonomorphicLIRInstructionKind::ProjectField { field, .. }
            if *field == outer.fields()[0].id()
    )));
    assert!(instructions.iter().any(|instruction| matches!(
        instruction.kind(),
        MonomorphicLIRInstructionKind::UpdateField { field, .. }
            if *field == inner.fields()[0].id()
    )));
    assert!(instructions.iter().any(|instruction| matches!(
        instruction.kind(),
        MonomorphicLIRInstructionKind::UpdateField { field, .. }
            if *field == outer.fields()[0].id()
    )));

    let dump = dump_monomorphic_lir(&first);
    for text in [
        "struct Outer@struct<0> [constructor: constructor<struct<0>>]\n  var inner: Inner@struct<1>\n  let marker: Unit",
        "struct Inner@struct<1> [constructor: constructor<struct<1>>]\n  var value: Int32",
        "construct Inner@struct<1>(value: %0) : Inner@struct<1>",
        "construct Outer@struct<0>(inner: %1, marker: %2) : Outer@struct<0>",
        "project Outer@struct<0>.inner",
        "update Inner@struct<1>.value",
        "update Outer@struct<0>.inner",
    ] {
        assert!(dump.contains(text), "missing `{text}` from:\n{dump}");
    }
}

#[test]
fn equal_shaped_and_empty_structs_remain_distinct_and_unused_structs_are_omitted() {
    let program = monomorphize(
        "struct Left { let value: Int32 }\n\
         struct Right { let value: Int32 }\n\
         struct EmptyLeft {}\n\
         struct EmptyRight {}\n\
         struct Unused { let value: Int32 }\n\
         func left(value: Int32) -> Left { return Left(value: value) }\n\
         func right(value: Int32) -> Right { return Right(value: value) }\n\
         func empty_left() -> EmptyLeft { return EmptyLeft() }\n\
         func empty_right() -> EmptyRight { return EmptyRight() }\n",
    );
    let left = struct_named(&program, "Left");
    let right = struct_named(&program, "Right");
    let empty_left = struct_named(&program, "EmptyLeft");
    let empty_right = struct_named(&program, "EmptyRight");

    assert_eq!(program.struct_definitions().len(), 4);
    assert_ne!(left.id(), right.id());
    assert_ne!(left.constructor(), right.constructor());
    assert_ne!(left.fields()[0].id(), right.fields()[0].id());
    assert_ne!(empty_left.id(), empty_right.id());
    assert_ne!(empty_left.constructor(), empty_right.constructor());
    assert!(empty_left.fields().is_empty());
    assert!(empty_right.fields().is_empty());
    assert!(program
        .struct_definitions()
        .iter()
        .all(|definition| definition.display_name() != "Unused"));
}

#[test]
fn unit_projection_and_update_remain_logical_operations_until_physical_lowering() {
    let program = monomorphize(
        "struct Marker { var value: Unit }\n\
         func replace(input: Marker) -> Unit {\n\
             var current = input\n\
             current.value = ()\n\
             return current.value\n\
         }\n",
    );
    let marker = struct_named(&program, "Marker");
    let replace = function_named(&program, "replace");
    let [unit, update, projection] = replace.blocks()[0].instructions() else {
        panic!("replace should retain Unit creation, aggregate update, and projection")
    };

    assert_eq!(marker.fields()[0].type_(), MonomorphicLIRType::Unit);
    assert!(matches!(
        unit.kind(),
        MonomorphicLIRInstructionKind::UnitConstant
    ));
    let MonomorphicLIRInstructionKind::UpdateField { base, field, value } = update.kind() else {
        panic!("the Unit assignment should remain one functional aggregate update")
    };
    assert_eq!(*base, replace.parameters()[0].value());
    assert_eq!(*field, marker.fields()[0].id());
    assert_eq!(*value, unit.result());
    assert_eq!(update.result_type(), marker.type_());

    let MonomorphicLIRInstructionKind::ProjectField { base, field } = projection.kind() else {
        panic!("the returned Unit field should remain one logical projection")
    };
    assert_eq!(*base, update.result());
    assert_eq!(*field, marker.fields()[0].id());
    assert_eq!(projection.result_type(), MonomorphicLIRType::Unit);
}

fn assert_constructs(
    kind: &MonomorphicLIRInstructionKind,
    expected: &MonomorphicLIRStructDefinition,
) {
    let MonomorphicLIRInstructionKind::ConstructStruct { constructor, .. } = kind else {
        panic!("expected nominal struct construction")
    };
    assert_eq!(*constructor, expected.constructor());
}

fn struct_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRStructDefinition {
    program
        .struct_definitions()
        .iter()
        .find(|definition| definition.display_name() == name)
        .unwrap_or_else(|| panic!("expected one reachable struct named `{name}`"))
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(&module)
        .expect("the nominal monomorphization fixture should pass semantic analysis");
    let generic = lower_checked_program(&checked)
        .expect("the nominal monomorphization fixture should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "reachable nominal products should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-monomorphization-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
