//! Adversarial contracts for sealed compact Array types and operations.
//!
//! These tests corrupt one source-derived monomorphic program at a time. The
//! publication validator must independently prove canonical `(N, T)` identity,
//! nonnegative cardinality, exact construction and selection operands,
//! specialization-complete bounds evidence, type-derived count operations,
//! owner isolation, and mixed structural dependency order before a backend can
//! trust the compact descriptors.

use super::super::*;

const SOURCE: &str = "func make(first: Int32, second: Int32, marker: Unit) -> Array<2, Int32> {\n\
     return [first, second]\n\
 }\n\
 func count(first: Int32, second: Int32) -> Int {\n\
     return make(first, second, ()).count\n\
 }\n\
 func mixed(values: Array<2, Int32>) -> Tuple<Array<2, Int32>, Unit> {\n\
     return (values, ())\n\
 }\n\
 func dynamic(values: Array<2, Int32>, index: Int) -> Int32 {\n\
     return values[index]\n\
 }\n\
 func known(values: Array<2, Int32>) -> Int32 {\n\
     return values[1]\n\
 }\n\
 func empty(values: Array<0, Int32>) -> Array<0, Int32> {\n\
     return values\n\
 }\n\
 func other(values: Array<3, Int32>) -> Array<3, Int32> {\n\
     return values\n\
 }\n";

#[test]
#[should_panic(expected = "equal fixed-array shapes share one canonical identity")]
fn duplicate_equal_array_descriptors_are_rejected() {
    let mut program = fixture();
    let original = &program.array_types[0];
    let id = MonomorphicLIRArrayID::new(program.id, program.array_types.len());
    program.array_types.push(MonomorphicLIRArrayType {
        id,
        count: original.count,
        element: original.element,
        requires_runtime_layout: original.requires_runtime_layout,
    });
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Array count is nonnegative")]
fn a_negative_array_count_is_rejected() {
    let mut program = fixture();
    program.array_types[0].count = -1;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed structural Array belongs to its monomorphic program")]
fn an_unknown_array_identity_is_rejected() {
    let mut program = fixture();
    let unknown = MonomorphicLIRArrayID::new(program.id, program.array_types.len() + 7);
    function_named_mut(&mut program, "mixed").parameters[0].type_ =
        MonomorphicLIRType::Array(unknown);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed structural Array belongs to its monomorphic program")]
fn a_foreign_program_array_identity_is_rejected() {
    let foreign = fixture();
    let foreign_array = foreign.array_types[0].id;
    let mut program = fixture();
    function_named_mut(&mut program, "mixed").parameters[0].type_ =
        MonomorphicLIRType::Array(foreign_array);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a structural child descriptor precedes its parent")]
fn mixed_structural_dependency_order_is_rechecked() {
    let mut program = fixture();
    let array = program
        .structural_types
        .iter()
        .position(|shape| {
            let MonomorphicLIRStructuralType::Array(array) = shape else {
                return false;
            };
            program
                .array_type(*array)
                .is_some_and(|array| array.count() == 2)
        })
        .expect("the mixed tuple retains its positive Array child");
    let tuple = program
        .structural_types
        .iter()
        .position(|shape| matches!(shape, MonomorphicLIRStructuralType::Tuple(_)))
        .expect("the fixture retains one tuple parent");
    assert!(array < tuple);
    program.structural_types.swap(array, tuple);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Array construction has a structural Array result type")]
fn construction_rejects_a_non_array_result() {
    let mut program = fixture();
    array_instruction_mut(&mut program, "make", ArrayCase::Construct).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array construction supplies exactly its closed cardinality")]
fn construction_rejects_a_missing_element() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::ConstructArray { elements } =
        &mut array_instruction_mut(&mut program, "make", ArrayCase::Construct).kind
    else {
        unreachable!("the helper selected an Array construction")
    };
    elements.pop();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array construction operand has its structural element type")]
fn construction_rejects_a_wrong_typed_element() {
    let mut program = fixture();
    let unit = function_named(&program, "make").parameters[2].value;
    let MonomorphicLIRInstructionKind::ConstructArray { elements } =
        &mut array_instruction_mut(&mut program, "make", ArrayCase::Construct).kind
    else {
        unreachable!("the helper selected an Array construction")
    };
    elements[0] = unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "every sealed SSA operand resolves to one exact definition")]
fn construction_rejects_an_unavailable_element() {
    let mut program = fixture();
    let function = function_named(&program, "make").id;
    let unknown = MonomorphicLIRValueID::new(function, usize::MAX);
    let MonomorphicLIRInstructionKind::ConstructArray { elements } =
        &mut array_instruction_mut(&mut program, "make", ArrayCase::Construct).kind
    else {
        unreachable!("the helper selected an Array construction")
    };
    elements[0] = unknown;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Array count has the canonical Lace Int result type")]
fn count_rejects_a_non_int_result() {
    let mut program = fixture();
    array_instruction_mut(&mut program, "count", ArrayCase::Count).result_type =
        MonomorphicLIRType::Int32;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array count type belongs to its sealed program")]
fn count_rejects_an_unknown_array_identity() {
    let mut program = fixture();
    let unknown = MonomorphicLIRArrayID::new(program.id, program.array_types.len() + 7);
    let MonomorphicLIRInstructionKind::ArrayCount { array, .. } =
        &mut array_instruction_mut(&mut program, "count", ArrayCase::Count).kind
    else {
        unreachable!("the helper selected an Array count")
    };
    *array = unknown;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an evaluated Array count base has its retained structural type")]
fn count_rejects_a_wrong_typed_evaluated_base() {
    let mut program = fixture();
    let scalar = function_named(&program, "count").parameters[0].value;
    let MonomorphicLIRInstructionKind::ArrayCount { evaluated_base, .. } =
        &mut array_instruction_mut(&mut program, "count", ArrayCase::Count).kind
    else {
        unreachable!("the helper selected an Array count")
    };
    *evaluated_base = Some(scalar);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Array selection has at least one logical element")]
fn selection_rejects_a_zero_count_array_even_with_dynamic_evidence() {
    let mut program = fixture();
    let empty = program
        .array_types
        .iter()
        .find(|array| array.count == 0)
        .expect("the fixture retains one empty Array")
        .id;
    let MonomorphicLIRInstructionKind::SelectArrayElement { array, .. } =
        &mut array_instruction_mut(&mut program, "dynamic", ArrayCase::Select).kind
    else {
        unreachable!("the helper selected an Array element selection")
    };
    *array = empty;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed known Array index lies within its closed count")]
fn selection_rejects_out_of_range_known_evidence() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::SelectArrayElement {
        bounds_evidence, ..
    } = &mut array_instruction_mut(&mut program, "known", ArrayCase::Select).kind
    else {
        unreachable!("the helper selected an Array element selection")
    };
    *bounds_evidence = MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index: 2 };
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array selection index has the canonical Lace Int type")]
fn selection_rejects_a_wrong_typed_runtime_index() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::SelectArrayElement { base, index, .. } =
        &mut array_instruction_mut(&mut program, "dynamic", ArrayCase::Select).kind
    else {
        unreachable!("the helper selected an Array element selection")
    };
    *index = *base;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array selection base has its retained structural type")]
fn selection_rejects_an_array_identity_that_does_not_match_its_base() {
    let mut program = fixture();
    let other = program
        .array_types
        .iter()
        .find(|array| array.count == 3)
        .expect("the fixture retains one distinct positive Array")
        .id;
    let MonomorphicLIRInstructionKind::SelectArrayElement { array, .. } =
        &mut array_instruction_mut(&mut program, "dynamic", ArrayCase::Select).kind
    else {
        unreachable!("the helper selected an Array element selection")
    };
    *array = other;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array selection base has its retained structural type")]
fn selection_rejects_a_wrong_typed_runtime_base() {
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::SelectArrayElement { base, index, .. } =
        &mut array_instruction_mut(&mut program, "dynamic", ArrayCase::Select).kind
    else {
        unreachable!("the helper selected an Array element selection")
    };
    *base = *index;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array selection result has its structural element type")]
fn selection_rejects_a_wrong_result_element_type() {
    let mut program = fixture();
    array_instruction_mut(&mut program, "dynamic", ArrayCase::Select).result_type =
        MonomorphicLIRType::Unit;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an Array selection type belongs to its sealed program")]
fn selection_rejects_a_foreign_program_array_identity() {
    let foreign = fixture();
    let foreign_array = foreign
        .array_types
        .iter()
        .find(|array| array.count == 2)
        .expect("the foreign fixture retains the selected Array")
        .id;
    let mut program = fixture();
    let MonomorphicLIRInstructionKind::SelectArrayElement { array, .. } =
        &mut array_instruction_mut(&mut program, "dynamic", ArrayCase::Select).kind
    else {
        unreachable!("the helper selected an Array element selection")
    };
    *array = foreign_array;
    program.assert_structural_invariants();
}

#[derive(Clone, Copy)]
enum ArrayCase {
    Construct,
    Count,
    Select,
}

fn array_instruction_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    function_name: &str,
    expected: ArrayCase,
) -> &'program mut MonomorphicLIRInstruction {
    function_named_mut(program, function_name)
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                (&instruction.kind, expected),
                (
                    MonomorphicLIRInstructionKind::ConstructArray { .. },
                    ArrayCase::Construct
                ) | (
                    MonomorphicLIRInstructionKind::ArrayCount { .. },
                    ArrayCase::Count
                ) | (
                    MonomorphicLIRInstructionKind::SelectArrayElement { .. },
                    ArrayCase::Select
                )
            )
        })
        .unwrap_or_else(|| panic!("`{function_name}` should contain the requested Array operation"))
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
    let fixture = crate::semantic_test_support::StandardCoreModule::parse(
        "monomorphic-array-validation.lace",
        SOURCE,
    );
    let checked = fixture
        .check()
        .expect("the monomorphic Array fixture should pass semantic checking");
    let generic = crate::lower_checked_program(&checked).expect("fixture should reach generic LIR");
    crate::monomorphize_lir(&generic).expect("fixture should seal as monomorphic LIR")
}
