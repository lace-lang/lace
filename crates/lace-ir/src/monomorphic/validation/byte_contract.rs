//! Adversarial contracts for sealed `Core.Byte` constants.
//!
//! Semantic checking rejects out-of-range source literals, but the sealed graph
//! is the backend's authority. These tests corrupt an otherwise honest
//! source-derived Byte graph at the publication boundary and prove that its
//! unsigned-octet promise is independently revalidated.

use super::super::*;
use crate::monomorphize_lir;

const SOURCE: &str = "func byte() -> Byte { return 0 }\n";

#[test]
fn byte_constants_admit_both_unsigned_octet_bounds() {
    for value in [0, 255] {
        let mut program = fixture();
        replace_byte_constant(&mut program, value);
        program.assert_structural_invariants();
    }
}

#[test]
#[should_panic(expected = "a sealed Core.Byte constant fits the exact unsigned octet range")]
fn byte_constants_reject_negative_values() {
    let mut program = fixture();
    replace_byte_constant(&mut program, -1);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Core.Byte constant fits the exact unsigned octet range")]
fn byte_constants_reject_values_above_the_unsigned_octet_range() {
    let mut program = fixture();
    replace_byte_constant(&mut program, 256);
    program.assert_structural_invariants();
}

fn fixture() -> MonomorphicLIRProgram {
    let source =
        crate::semantic_test_support::StandardCoreModule::parse("byte-validation.lace", SOURCE);
    let checked = source
        .check()
        .expect("the source-derived Byte fixture should pass semantic checking");
    let generic = crate::lower_checked_program(&checked)
        .expect("the source-derived Byte fixture should lower to generic LIR");
    monomorphize_lir(&generic)
        .expect("the source-derived Byte publication fixture should monomorphize")
}

/// Replaces only the scalar payload while retaining the honest Byte contract.
fn replace_byte_constant(program: &mut MonomorphicLIRProgram, value: i128) {
    let function = program
        .functions
        .iter_mut()
        .find(|function| function.display_name == "byte")
        .expect("the fixture should contain `byte`");
    let [instruction] = &mut function.blocks[0].instructions[..] else {
        panic!("`byte` should contain one integer constant")
    };
    assert_eq!(instruction.result_type, MonomorphicLIRType::Byte);
    instruction.kind = MonomorphicLIRInstructionKind::IntegerConstant(value);
}
