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

#[test]
#[should_panic(expected = "an enum switch covers every runtime-possible case exactly once")]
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
#[should_panic(
    expected = "a generic LIR branch supplies exactly one argument per target parameter"
)]
fn a_switch_edge_with_extra_arguments_is_rejected() {
    let (program, mut function) = fixture();
    let value = function.parameters()[0].value();
    switch_groups_mut(&mut function)[0]
        .destination
        .arguments
        .push(value);

    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an unreachable terminator consumes a statically uninhabited enum value")]
fn unreachable_cannot_claim_an_inhabited_enum_value() {
    let (program, mut function) = fixture();
    function.blocks[0].terminator.kind = GenericLIRTerminatorKind::Unreachable {
        source: function.parameters()[0].value(),
    };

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

fn declaration_name(program: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    program
        .declaration(declaration)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .unwrap_or("<anonymous>")
}
