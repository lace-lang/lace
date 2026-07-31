//! Adversarial contracts for sealed static String values and bounds evidence.
//!
//! Honest fixtures enter through the public source pipeline. Each negative test
//! then corrupts only one backend-facing record and proves publication does not
//! trust the history of the specialization draft.

use super::super::*;
use crate::monomorphize_lir;

const SOURCE: &str = "func known() -> Byte {\n\
                          return Core.utf8_code_unit(of: \"abc\", at: 2)\n\
                      }\n\
                      func dynamic(value: String, index: Int) -> Byte {\n\
                          return Core.utf8_code_unit(of: value, at: index)\n\
                      }\n";

#[test]
fn oversized_static_count_is_a_structured_readiness_error() {
    let program = fixture();
    let span = program
        .functions()
        .iter()
        .find(|function| function.display_name() == "known")
        .and_then(|function| {
            function
                .blocks()
                .iter()
                .flat_map(MonomorphicLIRBlock::instructions)
                .find(|instruction| {
                    matches!(
                        instruction.kind(),
                        MonomorphicLIRInstructionKind::StringLiteral(_)
                    )
                })
                .and_then(MonomorphicLIRInstruction::source_span)
        });
    let error =
        super::super::validate_static_string_count(program.target_description(), usize::MAX, span)
            .expect_err("the selected signed Lace Int cannot carry usize::MAX");
    let [diagnostic] = error.diagnostics() else {
        panic!("one oversized String produces one readiness diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "a static String is too large for the selected Lace Int representation",
    );
}

#[test]
#[should_panic(expected = "a sealed String literal retains its exact explicit count")]
fn static_payload_and_explicit_count_cannot_disagree() {
    let mut program = fixture();
    let literal = instruction_mut(&mut program, "known", |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::StringLiteral(_))
    });
    let MonomorphicLIRInstructionKind::StringLiteral(value) = &mut literal.kind else {
        unreachable!()
    };
    value.utf8_code_unit_count += 1;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "known sealed String evidence matches its integer operand")]
fn known_evidence_cannot_claim_a_different_index() {
    let mut program = fixture();
    let access = instruction_mut(&mut program, "known", |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::StringCodeUnit { .. })
    });
    let MonomorphicLIRInstructionKind::StringCodeUnit {
        bounds_evidence, ..
    } = &mut access.kind
    else {
        unreachable!()
    };
    *bounds_evidence = crate::LIRStringBoundsEvidence::KnownInBounds { index: 1 };
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "known sealed String evidence proves its exact index in range")]
fn matching_constant_and_evidence_must_still_be_in_range() {
    let mut program = fixture();
    instruction_mut(&mut program, "known", |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::IntegerConstant(2))
    })
    .kind = MonomorphicLIRInstructionKind::IntegerConstant(3);
    let access = instruction_mut(&mut program, "known", |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::StringCodeUnit { .. })
    });
    let MonomorphicLIRInstructionKind::StringCodeUnit {
        bounds_evidence, ..
    } = &mut access.kind
    else {
        unreachable!()
    };
    *bounds_evidence = crate::LIRStringBoundsEvidence::KnownInBounds { index: 3 };
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "known sealed String bounds require a direct static operand")]
fn dynamic_operands_cannot_be_forged_into_known_evidence() {
    let mut program = fixture();
    let access = instruction_mut(&mut program, "dynamic", |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::StringCodeUnit { .. })
    });
    let MonomorphicLIRInstructionKind::StringCodeUnit {
        bounds_evidence, ..
    } = &mut access.kind
    else {
        unreachable!()
    };
    *bounds_evidence = crate::LIRStringBoundsEvidence::KnownInBounds { index: 0 };
    program.assert_structural_invariants();
}

fn fixture() -> MonomorphicLIRProgram {
    let source =
        crate::semantic_test_support::StandardCoreModule::parse("string-validation.lace", SOURCE);
    let checked = source
        .check()
        .expect("the source-derived String fixture should pass semantic checking");
    let generic = crate::lower_checked_program(&checked)
        .expect("the source-derived String fixture should lower to generic LIR");
    monomorphize_lir(&generic).expect("the source-derived String fixture should monomorphize")
}

fn instruction_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    function_name: &str,
    predicate: impl Fn(&MonomorphicLIRInstructionKind) -> bool,
) -> &'program mut MonomorphicLIRInstruction {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == function_name)
        .unwrap_or_else(|| panic!("the fixture should contain `{function_name}`"))
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| predicate(&instruction.kind))
        .unwrap_or_else(|| panic!("`{function_name}` should contain the selected instruction"))
}
