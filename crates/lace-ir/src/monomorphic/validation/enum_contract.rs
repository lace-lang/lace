//! Adversarial contracts for sealed payload-free enums.
//!
//! These tests corrupt one redundant definition or instruction relationship
//! after valid source has crossed every earlier phase. The final publication
//! seal must rediscover each malformed owner, ordinal, inventory, and result
//! type rather than trusting private specialization records.

use super::super::*;

const SOURCE: &str = "enum Left { case Same; case Other }\n\
     enum Right { case Same }\n\
     func make_left() -> Left { return Left.Same() }\n\
     func make_right() -> Right { return Right.Same() }\n";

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
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case } =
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
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case } =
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

fn fixture() -> MonomorphicLIRProgram {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "monomorphic-enum-validation.lace",
        SOURCE,
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the monomorphic enum fixture should pass semantic checking");
    let generic = crate::lower_checked_program(&checked).expect("fixture should reach generic LIR");
    crate::monomorphize_lir(&generic).expect("fixture should seal as monomorphic LIR")
}
