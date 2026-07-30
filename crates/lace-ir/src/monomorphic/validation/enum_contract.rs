//! Adversarial contracts for sealed enum definitions and instructions.
//!
//! These tests corrupt one redundant definition or instruction relationship
//! after valid source has crossed every earlier phase. The final publication
//! seal must rediscover each malformed owner, ordinal, inventory, payload, and
//! result type rather than trusting private specialization records.

use super::super::*;

const SOURCE: &str = "enum Left { case Same; case Other }\n\
     enum Right { case Same }\n\
     func make_left() -> Left { return Left.Same() }\n\
     func make_right() -> Right { return Right.Same() }\n\
     func classify(value: Left, number: Int32) -> Int32 {\n\
         return match value {\n\
             default: number\n\
             case .Same: 1\n\
         }\n\
     }\n";

const PAYLOAD_SWITCH_SOURCE: &str = "enum Choice {\n\
        case Pair(Int32, Bool)\n\
        case Other(Int32)\n\
        case Empty\n\
    }\n\
    func read(choice: Choice, fallback: Int32) -> Int32 {\n\
        return match choice {\n\
            case .Pair(let value, let marker): value\n\
            default: fallback\n\
        }\n\
    }\n";

#[test]
#[should_panic(expected = "a sealed enum retains every indexed case")]
fn a_missing_definition_case_suffix_is_rejected() {
    let mut program = fixture();
    enum_named_mut(&mut program, "Left").cases.pop();

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "sealed enum cases preserve flattened declaration order")]
fn a_case_with_the_wrong_owner_local_ordinal_is_rejected() {
    let mut program = fixture();
    let left = enum_named(&program, "Left").id;
    enum_named_mut(&mut program, "Left").cases[0].id = MonomorphicLIREnumCaseID::new(left, 1);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum construction retains exact case identity")]
fn construction_rejects_an_unknown_case_ordinal() {
    let mut program = fixture();
    let left = enum_named(&program, "Left").id;
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case, .. } =
        &mut construction_instruction_mut(&mut program, "make_left").kind
    else {
        unreachable!("the helper selected enum construction")
    };
    *case = MonomorphicLIREnumCaseID::new(left, 99);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum construction has its case owner's exact nominal type")]
fn construction_rejects_a_case_from_another_enum() {
    let mut program = fixture();
    let right_case = enum_named(&program, "Right").cases[0].id;
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case, .. } =
        &mut construction_instruction_mut(&mut program, "make_left").kind
    else {
        unreachable!("the helper selected enum construction")
    };
    *case = right_case;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum construction has its case owner's exact nominal type")]
fn construction_rejects_the_wrong_result_type() {
    let mut program = fixture();
    let right = enum_named(&program, "Right").id;
    construction_instruction_mut(&mut program, "make_left").result_type =
        MonomorphicLIRType::Enum(right);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed enum construction supplies every payload position exactly once"
)]
fn construction_rejects_a_missing_payload_initializer() {
    let mut program = payload_fixture();
    payload_initializers_mut(&mut program).pop();

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed enum construction initializes payload positions in declaration order"
)]
fn construction_rejects_reordered_payload_initializers() {
    let mut program = payload_fixture();
    payload_initializers_mut(&mut program).swap(0, 1);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum construction operand has its exact payload type")]
fn construction_rejects_a_wrong_typed_payload_operand() {
    let mut program = payload_fixture();
    let marker = function_named(&program, "make_payload").parameters[1].value;
    payload_initializers_mut(&mut program)[0].value = marker;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum switch covers every runtime-possible case exactly once")]
fn a_sealed_switch_missing_one_case_is_rejected() {
    let mut program = fixture();
    switch_groups_mut(&mut program).pop();

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "each sealed enum switch group selects a distinct CFG edge")]
fn sealed_switch_groups_cannot_duplicate_a_destination() {
    let mut program = fixture();
    let destination = switch_groups_mut(&mut program)[0].destination.clone();
    switch_groups_mut(&mut program)[1].destination = destination;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "sealed enum switch groups retain canonical first-case order")]
fn sealed_switch_groups_reject_source_arm_order() {
    let mut program = fixture();
    switch_groups_mut(&mut program).swap(0, 1);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "every sealed switch case belongs to the scrutinee's exact enum")]
fn a_sealed_switch_case_from_another_enum_is_rejected() {
    let mut program = fixture();
    let other_case = enum_named(&program, "Right").cases[0].id;
    switch_groups_mut(&mut program)[0].cases[0] = other_case;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum switch scrutinee has a nominal enum type")]
fn a_sealed_switch_rejects_a_non_enum_scrutinee() {
    let mut program = fixture();
    let number = function_named(&program, "classify").parameters[1].value;
    let MonomorphicLIRTerminatorKind::SwitchEnum { scrutinee, .. } =
        &mut switch_block_mut(&mut program).terminator.kind
    else {
        unreachable!("the helper selected an enum switch")
    };
    *scrutinee = number;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed enum-switch edge supplies one operand per target parameter")]
fn a_sealed_switch_edge_rejects_extra_arguments() {
    let mut program = fixture();
    let value = function_named(&program, "classify").parameters[0].value;
    switch_groups_mut(&mut program)[0]
        .destination
        .incoming
        .push(MonomorphicLIRIncomingOperand::Value(value));

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed unreachable terminator consumes an uninhabited enum value")]
fn sealed_unreachable_rejects_an_inhabited_enum_source() {
    let mut program = fixture();
    let value = function_named(&program, "classify").parameters[0].value;
    switch_block_mut(&mut program).terminator.kind =
        MonomorphicLIRTerminatorKind::Unreachable { source: value };

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "only a singleton exact-case sealed edge may produce payload")]
fn sealed_payloads_are_rejected_on_multi_case_fallback_edges() {
    let mut program = payload_switch_fixture();
    let groups = switch_groups_named_mut(&mut program, "read");
    let payload_index = groups
        .iter()
        .position(|group| !group.destination.incoming.is_empty())
        .expect("the exact Pair arm receives payload values");
    let fallback_index = usize::from(payload_index == 0);
    let fallback = groups.remove(fallback_index);
    let payload_index = if fallback_index < payload_index {
        payload_index - 1
    } else {
        payload_index
    };
    groups[payload_index].cases.extend(fallback.cases);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed switch payload belongs to its selected exact case")]
fn sealed_payloads_cannot_name_slots_from_another_case() {
    let mut program = payload_switch_fixture();
    let other_slot = enum_named(&program, "Choice")
        .cases
        .iter()
        .find(|case| case.name == "Other")
        .expect("the fixture contains Choice.Other")
        .payload[0]
        .id;
    payload_switch_group_mut(&mut program).destination.incoming[0] =
        MonomorphicLIRIncomingOperand::Payload(other_slot);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "sealed switch payload operands retain declaration-slot order")]
fn sealed_payloads_retain_declaration_order() {
    let mut program = payload_switch_fixture();
    let target = payload_switch_group_mut(&mut program).destination.target;
    payload_switch_group_mut(&mut program)
        .destination
        .incoming
        .swap(0, 1);
    function_named_mut(&mut program, "read")
        .blocks
        .iter_mut()
        .find(|block| block.id == target)
        .expect("the payload arm target belongs to read")
        .parameters
        .swap(0, 1);

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed switch incoming operand has its target parameter's exact type")]
fn sealed_payloads_match_their_arm_parameter_types() {
    let mut program = payload_switch_fixture();
    let target = payload_switch_group_mut(&mut program).destination.target;
    let block = function_named_mut(&mut program, "read")
        .blocks
        .iter_mut()
        .find(|block| block.id == target)
        .expect("the payload arm target belongs to read");
    block.parameters[0].type_ = block.parameters[1].type_;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "an ordinary sealed edge carries only existing SSA values")]
fn ordinary_sealed_branches_cannot_claim_to_produce_payloads() {
    let mut program = payload_switch_fixture();
    let payload = payload_switch_group_mut(&mut program).destination.incoming[0];
    let destination = function_named_mut(&mut program, "read")
        .blocks
        .iter_mut()
        .find_map(|block| match &mut block.terminator.kind {
            MonomorphicLIRTerminatorKind::Branch(destination)
                if !destination.incoming.is_empty() =>
            {
                Some(destination)
            }
            _ => None,
        })
        .expect("a continuing value arm branches to the expression join");
    destination.incoming[0] = payload;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed block parameter is used only where its block dominates")]
fn sealed_switch_values_must_exist_before_the_edge() {
    let mut program = payload_switch_fixture();
    let target = payload_switch_group_mut(&mut program).destination.target;
    let parameter = function_named(&program, "read")
        .blocks
        .iter()
        .find(|block| block.id == target)
        .expect("the payload arm target belongs to read")
        .parameters[0]
        .value;
    payload_switch_group_mut(&mut program).destination.incoming[0] =
        MonomorphicLIRIncomingOperand::Value(parameter);

    program.assert_structural_invariants();
}

fn enum_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIREnumDefinition {
    program
        .enum_definitions
        .iter()
        .find(|definition| definition.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain enum `{name}`"))
}

fn enum_named_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    name: &str,
) -> &'program mut MonomorphicLIREnumDefinition {
    program
        .enum_definitions
        .iter_mut()
        .find(|definition| definition.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain enum `{name}`"))
}

fn construction_instruction_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    function_name: &str,
) -> &'program mut MonomorphicLIRInstruction {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == function_name)
        .unwrap_or_else(|| panic!("fixture should contain function `{function_name}`"))
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction.kind,
                MonomorphicLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .unwrap_or_else(|| panic!("`{function_name}` should construct one enum case"))
}

fn payload_initializers_mut(
    program: &mut MonomorphicLIRProgram,
) -> &mut Vec<MonomorphicLIREnumPayloadInitializer> {
    let MonomorphicLIRInstructionKind::ConstructEnumCase { initializers, .. } =
        &mut construction_instruction_mut(program, "make_payload").kind
    else {
        unreachable!("the helper selected enum construction")
    };
    initializers
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions
        .iter()
        .find(|function| function.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain function `{name}`"))
}

fn function_named_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    name: &str,
) -> &'program mut MonomorphicLIRFunction {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == name)
        .unwrap_or_else(|| panic!("fixture should contain function `{name}`"))
}

fn switch_block_mut(program: &mut MonomorphicLIRProgram) -> &mut MonomorphicLIRBlock {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == "classify")
        .expect("the fixture contains classify")
        .blocks
        .iter_mut()
        .find(|block| {
            matches!(
                block.terminator.kind,
                MonomorphicLIRTerminatorKind::SwitchEnum { .. }
            )
        })
        .expect("classify contains one enum switch")
}

fn switch_groups_mut(
    program: &mut MonomorphicLIRProgram,
) -> &mut Vec<MonomorphicLIREnumSwitchCaseGroup> {
    let MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } =
        &mut switch_block_mut(program).terminator.kind
    else {
        unreachable!("the helper selected an enum switch")
    };
    case_groups
}

fn switch_groups_named_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    function_name: &str,
) -> &'program mut Vec<MonomorphicLIREnumSwitchCaseGroup> {
    let function = function_named_mut(program, function_name);
    let block = function
        .blocks
        .iter_mut()
        .find(|block| {
            matches!(
                block.terminator.kind,
                MonomorphicLIRTerminatorKind::SwitchEnum { .. }
            )
        })
        .unwrap_or_else(|| panic!("`{function_name}` contains one enum switch"));
    let MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } = &mut block.terminator.kind
    else {
        unreachable!("the helper selected an enum switch")
    };
    case_groups
}

fn payload_switch_group_mut(
    program: &mut MonomorphicLIRProgram,
) -> &mut MonomorphicLIREnumSwitchCaseGroup {
    switch_groups_named_mut(program, "read")
        .iter_mut()
        .find(|group| !group.destination.incoming.is_empty())
        .expect("the exact Pair arm receives payload values")
}

fn fixture() -> MonomorphicLIRProgram {
    lower_fixture("monomorphic-enum-validation.lace", SOURCE)
}

fn payload_fixture() -> MonomorphicLIRProgram {
    lower_fixture(
        "monomorphic-enum-payload-validation.lace",
        "enum Choice { case Pair(Int32, Bool) }\n\
         func make_payload(value: Int32, marker: Bool) -> Choice {\n\
             return Choice.Pair(value, marker)\n\
         }\n",
    )
}

fn payload_switch_fixture() -> MonomorphicLIRProgram {
    lower_fixture(
        "monomorphic-enum-payload-switch-validation.lace",
        PAYLOAD_SWITCH_SOURCE,
    )
}

fn lower_fixture(path: &str, source: &str) -> MonomorphicLIRProgram {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(path, source);
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the monomorphic enum fixture should pass semantic checking");
    let generic = crate::lower_checked_program(&checked).expect("fixture should reach generic LIR");
    crate::monomorphize_lir(&generic).expect("fixture should seal as monomorphic LIR")
}
