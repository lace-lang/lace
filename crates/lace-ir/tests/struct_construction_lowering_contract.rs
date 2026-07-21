//! Public contracts for nominal construction in generic LIR.
//!
//! Checked aggregate HIR lowers to one dedicated `ConstructStruct` after all
//! field expressions have been evaluated left to right. The instruction keeps
//! the exact nominal definition and one owner-qualified field/value pair per
//! logical stored field, including `Unit`. Physical layout and zero-sized
//! erasure remain later backend decisions.
//!

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRDeclarationID,
    GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRStructDefinition,
};
use lace_literate::TokenRange;
use lace_sema::{check_module, CheckedProgram};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn construction_preserves_nominal_fields_unit_and_left_to_right_evaluation() {
    let lir = lower(
        "struct Empty {}\n\
         struct Packet {\n\
             let first: Int32\n\
             let marker: Unit\n\
             let empty: Empty\n\
             let second: Int32\n\
         }\n\
         func first() -> Int32 { return 1 }\n\
         func second() -> Int32 { return 2 }\n\
         func make() -> Packet {\n\
             return Packet(\n\
                 first: first(),\n\
                 marker: (),\n\
                 empty: Empty(),\n\
                 second: second()\n\
             )\n\
         }\n",
    );
    let packet = struct_named(&lir, "Packet");
    let empty = struct_named(&lir, "Empty");
    let make = function_named(&lir, "make");
    let instructions = make.blocks()[0].instructions();
    let [first_call, unit, empty_construct, second_call, packet_construct] = instructions else {
        panic!("make should evaluate four fields and then construct Packet");
    };

    assert_called_name(&lir, first_call, "first");
    assert!(matches!(
        unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    let GenericLIRInstructionKind::ConstructStruct {
        structure: empty_structure,
        initializers: empty_initializers,
    } = empty_construct.kind()
    else {
        panic!("the nested Empty value should use nominal construction");
    };
    assert_eq!(*empty_structure, empty.id());
    assert!(empty_initializers.is_empty());
    assert_called_name(&lir, second_call, "second");

    let GenericLIRInstructionKind::ConstructStruct {
        structure,
        initializers,
    } = packet_construct.kind()
    else {
        panic!("the final instruction should construct Packet");
    };
    assert_eq!(*structure, packet.id());
    assert_eq!(packet_construct.result_type(), packet.type_());
    assert_eq!(initializers.len(), packet.fields().len());
    for ((initializer, field), value) in initializers.iter().zip(packet.fields()).zip([
        first_call.result(),
        unit.result(),
        empty_construct.result(),
        second_call.result(),
    ]) {
        assert_eq!(initializer.field(), field.id());
        assert_eq!(initializer.value(), value);
    }

    assert!(dump_lir_program(&lir)
        .contains("%4 = construct Packet(first: %0, marker: %1, empty: %2, second: %3) : Packet"));
}

#[test]
fn equal_shaped_constructions_keep_distinct_nominal_and_field_identities() {
    let lir = lower(
        "struct Left { let value: Int32 }\n\
         struct Right { let value: Int32 }\n\
         func left() -> Left { return Left(value: 1) }\n\
         func right() -> Right { return Right(value: 2) }\n",
    );
    let left = only_construction(function_named(&lir, "left"));
    let right = only_construction(function_named(&lir, "right"));
    let (
        GenericLIRInstructionKind::ConstructStruct {
            structure: left_structure,
            initializers: left_initializers,
        },
        GenericLIRInstructionKind::ConstructStruct {
            structure: right_structure,
            initializers: right_initializers,
        },
    ) = (left.kind(), right.kind())
    else {
        panic!("both functions should retain dedicated nominal construction");
    };

    assert_ne!(left_structure, right_structure);
    assert_ne!(left_initializers[0].field(), right_initializers[0].field());
    assert_ne!(left.result_type(), right.result_type());
}

#[test]
fn reachable_construction_preserves_its_nominal_constructor_through_monomorphization() {
    let lir = lower(
        "struct Point { let value: Int32 }\n\
         func make() -> Point { return Point(value: 1) }\n",
    );
    let monomorphic = monomorphize_lir(&lir)
        .expect("reachable struct construction should enter sealed monomorphic LIR");
    let [definition] = monomorphic.struct_definitions() else {
        panic!("Point should be the one reachable nominal definition")
    };
    let instruction = monomorphic.functions()[0].blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                lace_ir::MonomorphicLIRInstructionKind::ConstructStruct { .. }
            )
        })
        .expect("make should retain one sealed construction");
    let lace_ir::MonomorphicLIRInstructionKind::ConstructStruct {
        constructor,
        initializers,
    } = instruction.kind()
    else {
        unreachable!("the preceding search found construction")
    };

    assert_eq!(*constructor, definition.constructor());
    assert_eq!(initializers[0].field(), definition.fields()[0].id());
    assert_eq!(
        instruction.result_type(),
        lace_ir::MonomorphicLIRType::Struct(definition.id())
    );
}

fn only_construction(function: &lace_ir::GenericLIRFunction) -> &GenericLIRInstruction {
    function.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ConstructStruct { .. }
            )
        })
        .expect("the function should contain one struct construction")
}

fn assert_called_name(
    lir: &GenericLIRProgram,
    instruction: &GenericLIRInstruction,
    expected: &str,
) {
    let GenericLIRInstructionKind::Call { callable, .. } = instruction.kind() else {
        panic!("`{expected}` should be evaluated through an ordinary call");
    };
    let lace_ir::GenericLIRCallableReference::Function(reference) = callable else {
        panic!("`{expected}` should select a source function");
    };
    let function = lir
        .function(reference.template())
        .expect("the called template should belong to this LIR program");
    assert_eq!(declaration_name(lir, function.declaration()), expected);
}

fn struct_named<'program>(
    lir: &'program GenericLIRProgram,
    expected: &str,
) -> &'program GenericLIRStructDefinition {
    lir.struct_definitions()
        .iter()
        .find(|definition| declaration_name(lir, definition.declaration()) == expected)
        .unwrap_or_else(|| panic!("generic LIR should contain struct `{expected}`"))
}

fn function_named<'program>(
    lir: &'program GenericLIRProgram,
    expected: &str,
) -> &'program lace_ir::GenericLIRFunction {
    lir.functions()
        .iter()
        .find(|function| declaration_name(lir, function.declaration()) == expected)
        .unwrap_or_else(|| panic!("generic LIR should contain function `{expected}`"))
}

fn declaration_name(lir: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    let declaration = lir
        .declaration(declaration)
        .expect("the declaration should belong to this LIR program");
    lir.binding(declaration.binding())
        .expect("the declaration binding should belong to this LIR program")
        .name()
        .text()
        .expect("the fixture declaration should have a written name")
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lower_checked_program(&checked).expect("the construction fixture should reach generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the construction fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-construction-lowering-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span: Span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
