//! Adversarial contracts for sealed abrupt-termination evidence.
//!
//! Monomorphic LIR preserves the generic distinction between an exact kernel
//! trap and an evidence-bearing unreachable value. This test corrupts a valid
//! ordinary return after sealing so the final publication boundary must still
//! reject a `Trap` terminator that lacks its authenticated kernel call.

use super::super::*;

#[test]
#[should_panic(
    expected = "a sealed trap terminator immediately follows the exact argument-free kernel trap call"
)]
fn a_sealed_ordinary_return_cannot_be_relabelled_as_a_trap() {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "monomorphic-trap-validation.lace",
        "func ordinary() {}\n",
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the ordinary function should pass semantic checking");
    let generic =
        crate::lower_checked_program(&checked).expect("the fixture should reach generic LIR");
    let mut program =
        crate::monomorphize_lir(&generic).expect("the fixture should seal as monomorphic LIR");
    let function = program
        .functions
        .iter_mut()
        .find(|function| function.display_name == "ordinary")
        .expect("the fixture contains ordinary");
    function.blocks[0].terminator.kind = MonomorphicLIRTerminatorKind::Trap;

    program.assert_structural_invariants();
}
