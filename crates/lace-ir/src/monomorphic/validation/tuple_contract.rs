//! Adversarial contracts for sealed structural tuple types and operations.
//!
//! These tests begin with one source-derived tuple program, then corrupt one
//! relationship at a time. The publication validator must independently prove
//! canonical shape identity, program ownership, exact construction operands,
//! positional projection, and ordinary SSA availability before a backend can
//! trust the sealed graph.

use super::super::*;

const SOURCE: &str = "func make(first: Int32, marker: Unit) -> Tuple<Int32, Unit> {\n\
     return (first, marker)\n\
 }\n\
 func read(pair: Tuple<Int32, Unit>, other: Int32) -> Int32 {\n\
     return pair.0\n\
 }\n\
 func replace(pair: Tuple<Int32, Unit>, replacement: Int32) -> Tuple<Int32, Unit> {\n\
     var result = pair\n\
     result.0 = replacement\n\
     return result\n\
 }\n";

#[test]
#[should_panic(expected = "equal structural tuple shapes share one canonical identity")]
fn duplicate_equal_tuple_descriptors_are_rejected() {
    let mut program = fixture();
    let elements = program.tuple_types[0].elements.clone();
    let id = MonomorphicLIRTupleID::new(program.id, program.tuple_types.len());
    program.tuple_types.push(MonomorphicLIRTupleType {
        id,
        elements,
        requires_runtime_layout: true,
    });
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "the empty structural product is represented by Unit")]
fn an_empty_tuple_descriptor_is_rejected_as_noncanonical_unit() {
    let mut program = fixture();
    program.tuple_types[0].elements.clear();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed structural tuple belongs to its monomorphic program")]
fn an_unknown_tuple_identity_is_rejected() {
    let mut program = fixture();
    let unknown = MonomorphicLIRTupleID::new(program.id, program.tuple_types.len() + 7);
    function_named_mut(&mut program, "make").parameters[0].type_ =
        MonomorphicLIRType::Tuple(unknown);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed structural tuple belongs to its monomorphic program")]
fn a_foreign_program_tuple_identity_is_rejected() {
    let foreign = fixture();
    let foreign_tuple = foreign.tuple_types[0].id;
    let mut program = fixture();
    function_named_mut(&mut program, "make").parameters[0].type_ =
        MonomorphicLIRType::Tuple(foreign_tuple);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed tuple construction has a structural tuple result type")]
fn construction_rejects_a_non_tuple_result() {
    let mut program = fixture();
    tuple_instruction_mut(&mut program, "make", TupleCase::Construct).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a tuple construction supplies every logical element")]
fn construction_rejects_a_missing_element() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::ConstructTuple { elements } =
        &mut tuple_instruction_mut(&mut program, "make", TupleCase::Construct).kind
    else {
        unreachable!("the helper selected a tuple construction")
    };
    elements.pop();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a tuple construction operand has its structural element type")]
fn construction_rejects_a_wrong_typed_element() {
    let mut program = fixture();
    let marker = function_named(&program, "make").parameters[1].value;
    let MonomorphicLIRInstructionKind::ConstructTuple { elements } =
        &mut tuple_instruction_mut(&mut program, "make", TupleCase::Construct).kind
    else {
        unreachable!("the helper selected a tuple construction")
    };
    elements[0] = marker;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "every sealed SSA operand resolves to one exact definition")]
fn construction_rejects_an_unavailable_element() {
    let mut program = fixture();
    let function = function_named(&program, "make").id;
    let unknown = MonomorphicLIRValueID::new(function, usize::MAX);
    let MonomorphicLIRInstructionKind::ConstructTuple { elements } =
        &mut tuple_instruction_mut(&mut program, "make", TupleCase::Construct).kind
    else {
        unreachable!("the helper selected a tuple construction")
    };
    elements[0] = unknown;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed tuple projection base has structural tuple type")]
fn projection_rejects_a_non_tuple_base() {
    let mut program = fixture();
    let other = function_named(&program, "read").parameters[1].value;
    let MonomorphicLIRInstructionKind::ProjectTupleElement { base, .. } =
        &mut tuple_instruction_mut(&mut program, "read", TupleCase::Project).kind
    else {
        unreachable!("the helper selected a tuple projection")
    };
    *base = other;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed tuple projection ordinal is in range")]
fn projection_rejects_an_out_of_range_ordinal() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::ProjectTupleElement { ordinal, .. } =
        &mut tuple_instruction_mut(&mut program, "read", TupleCase::Project).kind
    else {
        unreachable!("the helper selected a tuple projection")
    };
    *ordinal = 99;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a tuple projection result has its selected element type")]
fn projection_rejects_a_wrong_result_type() {
    let mut program = fixture();
    tuple_instruction_mut(&mut program, "read", TupleCase::Project).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "every sealed SSA operand resolves to one exact definition")]
fn projection_rejects_an_unavailable_base() {
    let mut program = fixture();
    let function = function_named(&program, "read").id;
    let unknown = MonomorphicLIRValueID::new(function, usize::MAX);
    let MonomorphicLIRInstructionKind::ProjectTupleElement { base, .. } =
        &mut tuple_instruction_mut(&mut program, "read", TupleCase::Project).kind
    else {
        unreachable!("the helper selected a tuple projection")
    };
    *base = unknown;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed tuple update base has structural tuple type")]
fn update_rejects_a_non_tuple_base() {
    let mut program = fixture();
    let replacement = function_named(&program, "replace").parameters[1].value;
    let MonomorphicLIRInstructionKind::UpdateTupleElement { base, .. } =
        &mut tuple_instruction_mut(&mut program, "replace", TupleCase::Update).kind
    else {
        unreachable!("the helper selected a tuple update")
    };
    *base = replacement;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed tuple update ordinal is in range")]
fn update_rejects_an_out_of_range_ordinal() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::UpdateTupleElement { ordinal, .. } =
        &mut tuple_instruction_mut(&mut program, "replace", TupleCase::Update).kind
    else {
        unreachable!("the helper selected a tuple update")
    };
    *ordinal = 99;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a tuple update replacement has its selected element type")]
fn update_rejects_a_wrong_typed_replacement() {
    let mut program = fixture();
    let tuple = function_named(&program, "replace").parameters[0].value;
    let MonomorphicLIRInstructionKind::UpdateTupleElement { value, .. } =
        &mut tuple_instruction_mut(&mut program, "replace", TupleCase::Update).kind
    else {
        unreachable!("the helper selected a tuple update")
    };
    *value = tuple;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a tuple update result preserves its base's structural type")]
fn update_rejects_the_wrong_result_type() {
    let mut program = fixture();
    tuple_instruction_mut(&mut program, "replace", TupleCase::Update).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[derive(Clone, Copy)]
enum TupleCase {
    Construct,
    Project,
    Update,
}

fn tuple_instruction_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    function_name: &str,
    expected: TupleCase,
) -> &'program mut MonomorphicLIRInstruction {
    function_named_mut(program, function_name)
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                (&instruction.kind, expected),
                (
                    MonomorphicLIRInstructionKind::ConstructTuple { .. },
                    TupleCase::Construct
                ) | (
                    MonomorphicLIRInstructionKind::ProjectTupleElement { .. },
                    TupleCase::Project
                ) | (
                    MonomorphicLIRInstructionKind::UpdateTupleElement { .. },
                    TupleCase::Update
                )
            )
        })
        .unwrap_or_else(|| panic!("`{function_name}` should contain the requested tuple operation"))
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
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "monomorphic-tuple-validation.lace",
        SOURCE,
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the monomorphic tuple fixture should pass semantic checking");
    let generic = crate::lower_checked_program(&checked).expect("fixture should reach generic LIR");
    crate::monomorphize_lir(&generic).expect("fixture should seal as monomorphic LIR")
}
