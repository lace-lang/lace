//! Adversarial contracts for sealed nominal definitions and aggregate uses.
//!
//! These tests begin with a valid source-derived program, corrupt one redundant
//! relationship, and ask the final publication validator to prove it again.
//! Keeping each mutation focused makes the panic text document which exact
//! nominal, field, type, and SSA relation a backend may rely upon.

use super::super::*;

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};

const SOURCE: &str = "struct Left { var value: Int32\n var marker: Unit }\n\
     struct Right { var value: Int32\n var marker: Unit }\n\
     struct Fixed { let value: Int32 }\n\
     func make(value: Int32) -> Left { return Left(value: value, marker: ()) }\n\
     func make_right(value: Int32) -> Right { return Right(value: value, marker: ()) }\n\
     func make_fixed(value: Int32) -> Fixed { return Fixed(value: value) }\n\
     func read(input: Left, other: Right) -> Int32 { return input.value }\n\
     func replace(input: Left, replacement: Int32, other: Right) -> Left {\n\
         var current = input\n\
         current.value = replacement\n\
         return current\n\
     }\n";

#[test]
#[should_panic(expected = "a sealed nominal definition retains every indexed stored field")]
fn a_missing_definition_field_suffix_is_rejected() {
    let mut program = fixture();
    struct_named_mut(&mut program, "Left").fields.pop();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed stored field identity preserves declaration order")]
fn reordered_definition_fields_are_rejected() {
    let mut program = fixture();
    struct_named_mut(&mut program, "Left").fields.swap(0, 1);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "sealed nominal by-value containment is acyclic")]
fn cyclic_by_value_containment_is_rejected_again_at_publication() {
    let mut program = fixture();
    let left = struct_named(&program, "Left").id;
    struct_named_mut(&mut program, "Left").fields[0].type_ = MonomorphicLIRType::Struct(left);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed nominal type belongs to its monomorphic program")]
fn an_unknown_nominal_type_is_rejected() {
    let mut program = fixture();
    let unknown = MonomorphicLIRStructID::new(program.id, program.struct_definitions.len() + 7);
    struct_named_mut(&mut program, "Left").fields[0].type_ = MonomorphicLIRType::Struct(unknown);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed nominal type belongs to its monomorphic program")]
fn a_foreign_program_nominal_type_is_rejected() {
    let foreign = fixture();
    let foreign_left = struct_named(&foreign, "Left").id;
    let mut program = fixture();
    struct_named_mut(&mut program, "Left").fields[0].type_ =
        MonomorphicLIRType::Struct(foreign_left);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed construction supplies every logical stored field exactly once")]
fn construction_rejects_a_missing_field() {
    let mut program = fixture();
    construction_mut(&mut program).1.pop();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed construction initializes fields in exact declaration order")]
fn construction_rejects_reordered_fields() {
    let mut program = fixture();
    construction_mut(&mut program).1.swap(0, 1);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed construction initializes fields in exact declaration order")]
fn construction_rejects_a_foreign_equal_shaped_field() {
    let mut program = fixture();
    let foreign = struct_named(&program, "Right").fields[0].id;
    construction_mut(&mut program).1[0].field = foreign;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed construction result has its constructor's exact nominal type")]
fn construction_rejects_a_foreign_constructor_identity() {
    let mut program = fixture();
    let foreign = struct_named(&program, "Right").constructor();
    let MonomorphicLIRInstructionKind::ConstructStruct { constructor, .. } =
        &mut aggregate_instruction_mut(&mut program, "make", AggregateCase::Construct).kind
    else {
        unreachable!("the helper selected a construction")
    };
    *constructor = foreign;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed construction operand has its exact field type")]
fn construction_rejects_a_wrong_typed_operand() {
    let mut program = fixture();
    let marker = construction_mut(&mut program).1[1].value;
    construction_mut(&mut program).1[0].value = marker;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed construction result has its constructor's exact nominal type")]
fn construction_rejects_a_wrong_result_type() {
    let mut program = fixture();
    aggregate_instruction_mut(&mut program, "make", AggregateCase::Construct).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed projection names an exact field in its program")]
fn projection_rejects_an_unknown_field_ordinal() {
    let mut program = fixture();
    let left = struct_named(&program, "Left").id;
    let MonomorphicLIRInstructionKind::ProjectField { field, .. } =
        &mut aggregate_instruction_mut(&mut program, "read", AggregateCase::Project).kind
    else {
        unreachable!("the helper selected a projection")
    };
    *field = MonomorphicLIRFieldID::new(left, 99);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed projection base has its field owner's exact nominal type")]
fn projection_rejects_a_foreign_owner_for_its_base() {
    let mut program = fixture();
    let other = function_named(&program, "read").parameters[1].value;
    let MonomorphicLIRInstructionKind::ProjectField { base, .. } =
        &mut aggregate_instruction_mut(&mut program, "read", AggregateCase::Project).kind
    else {
        unreachable!("the helper selected a projection")
    };
    *base = other;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed projection result has its exact field type")]
fn projection_rejects_a_wrong_result_type() {
    let mut program = fixture();
    aggregate_instruction_mut(&mut program, "read", AggregateCase::Project).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed update replaces only a mutable stored field")]
fn update_rejects_an_immutable_field() {
    let mut program = fixture();
    let immutable = struct_named(&program, "Fixed").fields[0].id;
    let MonomorphicLIRInstructionKind::UpdateField { field, .. } =
        &mut aggregate_instruction_mut(&mut program, "replace", AggregateCase::Update).kind
    else {
        unreachable!("the helper selected an update")
    };
    *field = immutable;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed update base has its field owner's exact nominal type")]
fn update_rejects_a_foreign_owner_for_its_base() {
    let mut program = fixture();
    let other = function_named(&program, "replace").parameters[2].value;
    let MonomorphicLIRInstructionKind::UpdateField { base, .. } =
        &mut aggregate_instruction_mut(&mut program, "replace", AggregateCase::Update).kind
    else {
        unreachable!("the helper selected an update")
    };
    *base = other;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed update replacement has its exact field type")]
fn update_rejects_a_wrong_typed_replacement() {
    let mut program = fixture();
    let aggregate = function_named(&program, "replace").parameters[0].value;
    let MonomorphicLIRInstructionKind::UpdateField { value, .. } =
        &mut aggregate_instruction_mut(&mut program, "replace", AggregateCase::Update).kind
    else {
        unreachable!("the helper selected an update")
    };
    *value = aggregate;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed update result preserves its base's exact nominal type")]
fn update_rejects_a_wrong_result_type() {
    let mut program = fixture();
    aggregate_instruction_mut(&mut program, "replace", AggregateCase::Update).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[derive(Clone, Copy)]
enum AggregateCase {
    Construct,
    Project,
    Update,
}

fn construction_mut(
    program: &mut MonomorphicLIRProgram,
) -> (
    MonomorphicLIRStructConstructorID,
    &mut Vec<MonomorphicLIRStructFieldInitializer>,
) {
    let MonomorphicLIRInstructionKind::ConstructStruct {
        constructor,
        initializers,
    } = &mut aggregate_instruction_mut(program, "make", AggregateCase::Construct).kind
    else {
        unreachable!("the helper selected a construction")
    };
    (*constructor, initializers)
}

fn aggregate_instruction_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    function_name: &str,
    expected: AggregateCase,
) -> &'program mut MonomorphicLIRInstruction {
    function_named_mut(program, function_name)
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                (&instruction.kind, expected),
                (
                    MonomorphicLIRInstructionKind::ConstructStruct { .. },
                    AggregateCase::Construct
                ) | (
                    MonomorphicLIRInstructionKind::ProjectField { .. },
                    AggregateCase::Project
                ) | (
                    MonomorphicLIRInstructionKind::UpdateField { .. },
                    AggregateCase::Update
                )
            )
        })
        .unwrap_or_else(|| panic!("`{function_name}` should contain the requested aggregate case"))
}

fn struct_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRStructDefinition {
    program
        .struct_definitions
        .iter()
        .find(|definition| definition.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain `{name}`"))
}

fn struct_named_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    name: &str,
) -> &'program mut MonomorphicLIRStructDefinition {
    program
        .struct_definitions
        .iter_mut()
        .find(|definition| definition.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain `{name}`"))
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions
        .iter()
        .find(|function| function.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain `{name}`"))
}

fn function_named_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    name: &str,
) -> &'program mut MonomorphicLIRFunction {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain `{name}`"))
}

fn fixture() -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("monomorphic-struct-validation.lace", SOURCE);
    let source = sources
        .source(source_id)
        .expect("fixture source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete fixture should form one span");
    let lexed = lace_lex::lex_code_block(source, span).expect("fixture should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let module =
        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("fixture should parse");
    let checked = lace_sema::check_module(&module).expect("fixture should check");
    let generic = crate::lower_checked_program(&checked).expect("fixture should reach generic LIR");
    crate::monomorphize_lir(&generic).expect("fixture should seal as monomorphic LIR")
}
