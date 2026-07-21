//! Public contracts for nominal stored-field projection in Generic LIR.
//!
//! Projection consumes one already-evaluated aggregate SSA value and selects
//! one exact owner-qualified field. Nested source access therefore emits one
//! `ProjectField` per nominal edge in root-to-leaf order. Logical `Unit`
//! results remain ordinary typed SSA definitions until LLVM lowering decides
//! how zero-sized values are represented physically.

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRDeclarationID,
    GenericLIRFunction, GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRStructDefinition,
};
use lace_literate::TokenRange;
use lace_sema::{check_module, CheckedProgram};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn nested_projection_preserves_exact_fields_order_and_logical_unit() {
    let lir = lower(
        "struct Inner { let value: Int32\n let marker: Unit }\n\
         struct Outer { let inner: Inner }\n\
         func value(input: Outer) -> Int32 { return input.inner.value }\n\
         func marker(input: Outer) -> Unit { return input.inner.marker }\n",
    );
    let outer = struct_named(&lir, "Outer");
    let inner = struct_named(&lir, "Inner");

    let [outer_value, value] = projection_instructions(function_named(&lir, "value")) else {
        panic!("value should lower both nominal projection edges");
    };
    assert_projection(
        outer_value,
        function_named(&lir, "value").parameters()[0].value(),
        outer.fields()[0].id(),
        inner.type_(),
    );
    assert_projection(
        value,
        outer_value.result(),
        inner.fields()[0].id(),
        inner.fields()[0].declared_type(),
    );

    let [outer_marker, marker] = projection_instructions(function_named(&lir, "marker")) else {
        panic!("marker should lower both nominal projection edges");
    };
    assert_projection(
        outer_marker,
        function_named(&lir, "marker").parameters()[0].value(),
        outer.fields()[0].id(),
        inner.type_(),
    );
    assert_projection(
        marker,
        outer_marker.result(),
        inner.fields()[1].id(),
        inner.fields()[1].declared_type(),
    );
    let dump = dump_lir_program(&lir);
    assert!(dump.contains("%1 = project Outer.inner from %0 : Inner"));
    assert!(dump.contains("%2 = project Inner.value from %1 : Int32"));
    assert!(dump.contains("%2 = project Inner.marker from %1 : Unit"));
}

#[test]
fn a_temporary_base_is_evaluated_once_before_lexical_projection_edges() {
    let lir = lower(
        "struct Inner { let value: Int32 }\n\
         struct Outer { let inner: Inner }\n\
         func identity(value: Outer) -> Outer { return value }\n\
         func read(input: Outer) -> Int32 {\n\
             return identity(input).inner.value\n\
         }\n",
    );
    let read = function_named(&lir, "read");
    let [call, outer_projection, value_projection] = read.blocks()[0].instructions() else {
        panic!("the temporary should be called once before two projections");
    };
    assert!(matches!(
        call.kind(),
        GenericLIRInstructionKind::Call { .. }
    ));
    let GenericLIRInstructionKind::ProjectField { base, .. } = outer_projection.kind() else {
        panic!("the first aggregate edge should project from the call result");
    };
    assert_eq!(*base, call.result());
    let GenericLIRInstructionKind::ProjectField { base, .. } = value_projection.kind() else {
        panic!("the second aggregate edge should project from the first result");
    };
    assert_eq!(*base, outer_projection.result());
}

#[test]
fn a_local_projection_after_control_flow_reads_the_merged_ssa_version() {
    let lir = lower(
        "struct Inner { let value: Int32 }\n\
         struct Outer { let inner: Inner }\n\
         func read(flag: Bool, left: Outer, right: Outer) -> Int32 {\n\
             var selected: Outer = left\n\
             if flag { selected = right }\n\
             return selected.inner.value\n\
         }\n",
    );
    let read = function_named(&lir, "read");
    let projection_block = read
        .blocks()
        .iter()
        .find(|block| {
            block.instructions().iter().any(|instruction| {
                matches!(
                    instruction.kind(),
                    GenericLIRInstructionKind::ProjectField { .. }
                )
            })
        })
        .expect("the continuation block should contain the field read");
    let [outer_projection, value_projection] = projection_block.instructions() else {
        panic!("the continuation should contain exactly two nominal projection edges");
    };
    let GenericLIRInstructionKind::ProjectField { base, .. } = outer_projection.kind() else {
        panic!("the first continuation instruction should project the merged aggregate");
    };
    assert!(
        projection_block
            .parameters()
            .iter()
            .any(|parameter| parameter.value() == *base),
        "projection must consume the join-owned current local version",
    );
    let GenericLIRInstructionKind::ProjectField { base, .. } = value_projection.kind() else {
        panic!("the second continuation instruction should project the nested field");
    };
    assert_eq!(*base, outer_projection.result());
}

#[test]
fn equal_shaped_owners_keep_distinct_projection_identities() {
    let lir = lower(
        "struct Left { let value: Int32 }\n\
         struct Right { let value: Int32 }\n\
         func left(input: Left) -> Int32 { return input.value }\n\
         func right(input: Right) -> Int32 { return input.value }\n",
    );
    let left = only_projection(function_named(&lir, "left"));
    let right = only_projection(function_named(&lir, "right"));
    let (
        GenericLIRInstructionKind::ProjectField {
            field: left_field, ..
        },
        GenericLIRInstructionKind::ProjectField {
            field: right_field, ..
        },
    ) = (left.kind(), right.kind())
    else {
        panic!("both functions should lower one exact field projection");
    };

    assert_ne!(left_field, right_field);
    assert_ne!(left_field.structure(), right_field.structure());
}

#[test]
fn reachable_projection_preserves_its_owner_qualified_field_through_monomorphization() {
    let lir = lower(
        "struct Point { let value: Int32 }\n\
         func read(input: Point) -> Int32 { return input.value }\n",
    );
    let monomorphic = monomorphize_lir(&lir)
        .expect("reachable stored-field projection should enter sealed monomorphic LIR");
    let [definition] = monomorphic.struct_definitions() else {
        panic!("Point should be the one reachable nominal definition")
    };
    let projection = monomorphic.functions()[0].blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                lace_ir::MonomorphicLIRInstructionKind::ProjectField { .. }
            )
        })
        .expect("read should retain one sealed projection");
    let lace_ir::MonomorphicLIRInstructionKind::ProjectField { field, .. } = projection.kind()
    else {
        unreachable!("the preceding search found projection")
    };

    assert_eq!(*field, definition.fields()[0].id());
    assert_eq!(projection.result_type(), lace_ir::MonomorphicLIRType::Int32);
}

fn assert_projection(
    instruction: &GenericLIRInstruction,
    expected_base: lace_ir::GenericLIRValueID,
    expected_field: lace_ir::GenericLIRFieldID,
    expected_type: lace_ir::GenericLIRType,
) {
    let GenericLIRInstructionKind::ProjectField { base, field } = instruction.kind() else {
        panic!("the instruction should be a stored-field projection");
    };
    assert_eq!(*base, expected_base);
    assert_eq!(*field, expected_field);
    assert_eq!(instruction.result_type(), expected_type);
}

fn projection_instructions(function: &GenericLIRFunction) -> &[GenericLIRInstruction] {
    function.blocks()[0].instructions()
}

fn only_projection(function: &GenericLIRFunction) -> &GenericLIRInstruction {
    let [instruction] = projection_instructions(function) else {
        panic!("the function should contain exactly one projection instruction");
    };
    instruction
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
) -> &'program GenericLIRFunction {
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
    lower_checked_program(&checked_program(text))
        .expect("the stored-field projection fixture should reach Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the stored-field fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-projection-lowering-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span: Span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
