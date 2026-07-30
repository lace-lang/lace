//! Adversarial contracts for generic logical enum control flow.
//!
//! Checked lowering constructs one complete switch from the semantic enum's
//! runtime-possible inventory. These tests corrupt one relationship after that
//! boundary so the generic publication validator must independently recover
//! coverage, owner, edge, operand, and uninhabitedness failures.

use super::*;
use crate::GenericLIREnumSwitchCaseGroup;

const SOURCE: &str = "enum Direction { case North; case South; case East }\n\
    enum Other { case Only }\n\
    func classify(value: Direction, other: Other, number: Int32) -> Int32 {\n\
        return match value {\n\
            default: number\n\
            case .North: 1\n\
        }\n\
    }\n";

const PAYLOAD_SOURCE: &str = "enum Choice {\n\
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

const APPLIED_SOURCE: &str = "enum Impossible {}\n\
    enum Result<Value, Error> {\n\
        case Success(Value)\n\
        case Failure(Error)\n\
    }\n\
    func inspect(\n\
        value: Result<Int32, Impossible>,\n\
        inhabited: Result<Int32, Bool>,\n\
        wrong: Bool\n\
    ) -> Int32 {\n\
        return match value { case .Success(let result): result }\n\
    }\n";

#[test]
#[should_panic(
    expected = "an enum switch covers every case possible for the exact scrutinee application exactly once"
)]
fn a_switch_missing_one_private_case_is_rejected() {
    let (program, mut function) = fixture();
    switch_groups_mut(&mut function)[1].cases.pop();

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "enum switch case groups are pairwise disjoint")]
fn a_case_repeated_across_groups_is_rejected() {
    let (program, mut function) = fixture();
    let groups = switch_groups_mut(&mut function);
    let repeated = groups[1].cases[0];
    groups[0].cases.push(repeated);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "every switch case belongs to the scrutinee's exact enum")]
fn a_case_from_another_enum_is_rejected() {
    let (program, mut function) = fixture();
    let other_case = program
        .enum_definitions()
        .iter()
        .find(|definition| declaration_name(&program, definition.declaration()) == "Other")
        .expect("the fixture contains Other")
        .cases()[0]
        .id();
    switch_groups_mut(&mut function)[0].cases[0] = other_case;

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "each enum switch group selects a distinct CFG edge")]
fn two_case_groups_cannot_duplicate_one_destination() {
    let (program, mut function) = fixture();
    let target = switch_groups_mut(&mut function)[0].destination.clone();
    switch_groups_mut(&mut function)[1].destination = target;

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "enum switch groups retain canonical first-case order")]
fn case_groups_cannot_reintroduce_source_arm_order() {
    let (program, mut function) = fixture();
    switch_groups_mut(&mut function).swap(0, 1);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a logical enum control-flow operand has a nominal enum type")]
fn a_switch_scrutinee_with_a_non_enum_type_is_rejected() {
    let (program, mut function) = fixture();
    let number = function.parameters()[2].value();
    let GenericLIRTerminatorKind::SwitchEnum { scrutinee, .. } =
        &mut function.blocks[0].terminator.kind
    else {
        panic!("the entry terminator is the fixture switch")
    };
    *scrutinee = number;

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an enum-switch edge supplies exactly one operand per target parameter")]
fn a_switch_edge_with_extra_arguments_is_rejected() {
    let (program, mut function) = fixture();
    let value = function.parameters()[0].value();
    switch_groups_mut(&mut function)[0]
        .destination
        .incoming
        .push(crate::GenericLIRIncomingOperand::Value(value));

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(
    expected = "an unreachable terminator consumes a statically uninhabited exact enum application"
)]
fn unreachable_cannot_claim_an_inhabited_enum_value() {
    let (program, mut function) = fixture();
    function.blocks[0].terminator.kind = GenericLIRTerminatorKind::Unreachable {
        source: function.parameters()[0].value(),
    };

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "only a singleton exact-case enum-switch edge may produce payload")]
fn a_payload_operand_is_rejected_on_a_multi_case_fallback_edge() {
    let (program, mut function) = payload_fixture();
    let groups = switch_groups_mut(&mut function);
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

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an enum-switch payload operand belongs to its selected exact case")]
fn a_payload_operand_cannot_name_a_slot_from_another_case() {
    let (program, mut function) = payload_fixture();
    let other_slot = enum_named(&program, "Choice")
        .cases()
        .iter()
        .find(|case| case.name() == "Other")
        .expect("the fixture contains Choice.Other")
        .payload()[0]
        .id();
    payload_group_mut(&mut function).destination.incoming[0] =
        GenericLIRIncomingOperand::Payload(other_slot);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "enum-switch payload operands retain declaration-slot order")]
fn payload_operands_cannot_reorder_named_slots() {
    let (program, mut function) = payload_fixture();
    let target = payload_group_mut(&mut function).destination.target;
    payload_group_mut(&mut function)
        .destination
        .incoming
        .swap(0, 1);
    function
        .blocks
        .iter_mut()
        .find(|block| block.id == target)
        .expect("the payload arm target belongs to read")
        .parameters
        .swap(0, 1);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an enum-switch incoming operand has its target parameter's exact type")]
fn a_payload_operand_must_match_its_arm_parameter_type() {
    let (program, mut function) = payload_fixture();
    let target = payload_group_mut(&mut function).destination.target;
    let block = function
        .blocks
        .iter_mut()
        .find(|block| block.id == target)
        .expect("the payload arm target belongs to read");
    block.parameters[0].type_ = block.parameters[1].type_;

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an ordinary generic LIR edge carries only existing SSA values")]
fn an_ordinary_branch_cannot_claim_to_produce_a_payload() {
    let (program, mut function) = payload_fixture();
    let payload = payload_group_mut(&mut function).destination.incoming[0];
    let destination = function
        .blocks
        .iter_mut()
        .find_map(|block| match &mut block.terminator.kind {
            GenericLIRTerminatorKind::Branch(destination) if !destination.incoming.is_empty() => {
                Some(destination)
            }
            _ => None,
        })
        .expect("a continuing value arm branches to the expression join");
    destination.incoming[0] = payload;

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a block parameter is used only where its block dominates")]
fn a_switch_value_operand_must_exist_before_the_edge() {
    let (program, mut function) = payload_fixture();
    let target = payload_group_mut(&mut function).destination.target;
    let parameter = function
        .blocks
        .iter()
        .find(|block| block.id == target)
        .expect("the payload arm target belongs to read")
        .parameters[0]
        .value;
    payload_group_mut(&mut function).destination.incoming[0] =
        GenericLIRIncomingOperand::Value(parameter);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(
    expected = "an enum switch covers every case possible for the exact scrutinee application exactly once"
)]
fn an_applied_switch_cannot_silently_change_its_scrutinee_application() {
    let (program, mut function) = applied_fixture();
    let inhabited = function.parameters()[1].value();
    let GenericLIRTerminatorKind::SwitchEnum { scrutinee, .. } =
        &mut function.blocks[0].terminator.kind
    else {
        panic!("the entry terminator is the fixture switch")
    };
    *scrutinee = inhabited;

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "every enum switch case is possible for the exact scrutinee application")]
fn an_applied_switch_cannot_inject_a_case_with_an_impossible_substituted_payload() {
    let (program, mut function) = applied_fixture();
    let failure = enum_named(&program, "Result")
        .cases()
        .iter()
        .find(|case| case.name() == "Failure")
        .expect("the fixture contains Result.Failure")
        .id();
    payload_group_mut(&mut function).cases.push(failure);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an enum-switch incoming operand has its target parameter's exact type")]
fn an_applied_switch_payload_must_match_its_substituted_block_parameter_type() {
    let (program, mut function) = applied_fixture();
    let wrong_type = function.parameters()[2].type_();
    let target = payload_group_mut(&mut function).destination.target;
    function
        .blocks
        .iter_mut()
        .find(|block| block.id == target)
        .expect("the Success arm target belongs to inspect")
        .parameters[0]
        .type_ = wrong_type;

    assert_function_is_well_formed(&program, &function);
}

fn switch_groups_mut(function: &mut GenericLIRFunction) -> &mut Vec<GenericLIREnumSwitchCaseGroup> {
    let GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } =
        &mut function.blocks[0].terminator.kind
    else {
        panic!("the entry terminator is the fixture switch")
    };
    case_groups
}

fn fixture() -> (GenericLIRProgram, GenericLIRFunction) {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "generic-enum-switch-validation.lace",
        SOURCE,
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the enum-switch fixture should pass semantic checking");
    let program =
        crate::lower_checked_program(&checked).expect("the fixture should reach generic LIR");
    let function = program
        .functions()
        .iter()
        .find(|function| declaration_name(&program, function.declaration()) == "classify")
        .expect("the fixture contains classify")
        .clone();
    (program, function)
}

fn payload_fixture() -> (GenericLIRProgram, GenericLIRFunction) {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "generic-enum-payload-switch-validation.lace",
        PAYLOAD_SOURCE,
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the payload switch fixture should pass semantic checking");
    let program =
        crate::lower_checked_program(&checked).expect("the fixture should reach generic LIR");
    let function = program
        .functions()
        .iter()
        .find(|function| declaration_name(&program, function.declaration()) == "read")
        .expect("the fixture contains read")
        .clone();
    (program, function)
}

fn applied_fixture() -> (GenericLIRProgram, GenericLIRFunction) {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "generic-enum-applied-switch-validation.lace",
        APPLIED_SOURCE,
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the applied enum switch fixture should pass semantic checking");
    let program =
        crate::lower_checked_program(&checked).expect("the fixture should reach generic LIR");
    let function = program
        .functions()
        .iter()
        .find(|function| declaration_name(&program, function.declaration()) == "inspect")
        .expect("the fixture contains inspect")
        .clone();
    (program, function)
}

fn enum_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program crate::GenericLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| declaration_name(program, definition.declaration()) == name)
        .unwrap_or_else(|| panic!("fixture should contain enum `{name}`"))
}

fn payload_group_mut(function: &mut GenericLIRFunction) -> &mut GenericLIREnumSwitchCaseGroup {
    switch_groups_mut(function)
        .iter_mut()
        .find(|group| !group.destination.incoming.is_empty())
        .expect("the exact Pair arm receives payload values")
}

fn declaration_name(program: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    program
        .declaration(declaration)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .unwrap_or("<anonymous>")
}
