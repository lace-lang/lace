//! Adversarial contracts for target-owned integer publication.
//!
//! These tests isolate the final backend-facing promises from source
//! authentication. A valid source-derived Int32 graph supplies all function,
//! block, value, and dominance relationships; each fixture then rehomes only
//! its integer types and constants into the target-owned vocabulary. The
//! publication validator must derive range meaning from the program's retained
//! target description, never from a Rust carrier or an assumed LLVM type.

use super::super::*;
use crate::generic_cfg_test_support::lower_program;
use crate::{monomorphize_lir, plan_monomorphic_specializations};

const SOURCE: &str = "func c_int() -> Int32 { return 0 }\n\
                      func c_size() -> Int32 { return 0 }\n\
                      func posix_ssize() -> Int32 { return 0 }\n";

#[test]
fn selected_target_evidence_survives_planning_and_monomorphic_publication_exactly() {
    let generic = lower_program(SOURCE);
    let expected = generic.target_description();
    let plan = plan_monomorphic_specializations(&generic)
        .expect("the target-retention fixture should have a finite plan");
    let monomorphic = monomorphize_lir(&generic)
        .expect("the target-retention fixture should publish monomorphic LIR");

    assert_eq!(plan.target_description(), expected);
    assert_eq!(monomorphic.target_description(), expected);
}

#[test]
fn all_initial_target_integer_kinds_are_distinct_logical_types() {
    let c_int = MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt);
    let c_size = MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::CSize);
    let posix_ssize =
        MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::POSIXSSize);

    assert_ne!(c_int, c_size);
    assert_ne!(c_int, posix_ssize);
    assert_ne!(c_size, posix_ssize);
}

#[test]
fn selected_target_bounds_are_valid_sealed_constants_without_int32_narrowing() {
    let mut program = fixture();
    replace_integer_contract(
        &mut program,
        "c_int",
        MonomorphicLIRTargetIntegerType::CInt,
        i128::from(i32::MAX),
    );
    replace_integer_contract(
        &mut program,
        "c_size",
        MonomorphicLIRTargetIntegerType::CSize,
        i128::from(u64::MAX),
    );
    replace_integer_contract(
        &mut program,
        "posix_ssize",
        MonomorphicLIRTargetIntegerType::POSIXSSize,
        i128::from(i64::MAX),
    );

    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed target integer constant fits its selected ABI layout")]
fn c_int_constants_reject_values_above_the_selected_signed_range() {
    assert_rejects_constant(
        MonomorphicLIRTargetIntegerType::CInt,
        i128::from(i32::MAX) + 1,
    );
}

#[test]
#[should_panic(expected = "a sealed target integer constant fits its selected ABI layout")]
fn c_int_constants_reject_values_below_the_selected_signed_range() {
    assert_rejects_constant(
        MonomorphicLIRTargetIntegerType::CInt,
        i128::from(i32::MIN) - 1,
    );
}

#[test]
#[should_panic(expected = "a sealed target integer constant fits its selected ABI layout")]
fn c_size_constants_reject_negative_values() {
    assert_rejects_constant(MonomorphicLIRTargetIntegerType::CSize, -1);
}

#[test]
#[should_panic(expected = "a sealed target integer constant fits its selected ABI layout")]
fn c_size_constants_reject_values_above_the_selected_unsigned_range() {
    assert_rejects_constant(
        MonomorphicLIRTargetIntegerType::CSize,
        i128::from(u64::MAX) + 1,
    );
}

#[test]
#[should_panic(expected = "a sealed target integer constant fits its selected ABI layout")]
fn posix_ssize_constants_reject_values_above_the_selected_signed_range() {
    assert_rejects_constant(
        MonomorphicLIRTargetIntegerType::POSIXSSize,
        i128::from(i64::MAX) + 1,
    );
}

fn assert_rejects_constant(kind: MonomorphicLIRTargetIntegerType, value: i128) {
    let mut program = fixture();
    replace_integer_contract(&mut program, "c_int", kind, value);
    program.assert_structural_invariants();
}

fn fixture() -> MonomorphicLIRProgram {
    monomorphize_lir(&lower_program(SOURCE))
        .expect("the source-derived publication fixture should monomorphize")
}

/// Rehomes one internally consistent integer definition into a target type.
///
/// The logical result, internal outcome, defining instruction, and returned SSA
/// value continue to agree, leaving only target-layout validation as the
/// contract under test.
fn replace_integer_contract(
    program: &mut MonomorphicLIRProgram,
    name: &str,
    kind: MonomorphicLIRTargetIntegerType,
    value: i128,
) {
    let target_type = MonomorphicLIRType::TargetInteger(kind);
    let function = program
        .functions
        .iter_mut()
        .find(|function| function.display_name == name)
        .unwrap_or_else(|| panic!("the fixture should contain `{name}`"));
    function.logical_result_type = target_type;
    function.return_type = target_type;
    let [instruction] = &mut function.blocks[0].instructions[..] else {
        panic!("`{name}` should contain one integer constant")
    };
    instruction.result_type = target_type;
    instruction.kind = MonomorphicLIRInstructionKind::IntegerConstant(value);
}
