//! Adversarial contracts for generic abrupt-termination evidence.
//!
//! A `Trap` terminator does not carry a value because its surface operation
//! returns inhabited `Unit`. Its authority instead comes from the exact kernel
//! trap call immediately before it. This test corrupts a valid ordinary return
//! after lowering so the generic publication boundary must reject the missing
//! authority rather than treating arbitrary non-continuation as trustworthy.

use super::*;

#[test]
#[should_panic(
    expected = "a trap terminator immediately follows the exact argument-free kernel trap call"
)]
fn an_ordinary_return_cannot_be_relabelled_as_a_trap() {
    let fixture = crate::semantic_test_support::StandardKernelModule::parse(
        "generic-trap-validation.lace",
        "func ordinary() {}\n",
    );
    let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
        .expect("the ordinary function should pass semantic checking");
    let mut program =
        crate::lower_checked_program(&checked).expect("the fixture should reach generic LIR");
    let mut function = program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some("ordinary")
        })
        .expect("the fixture contains ordinary")
        .clone();
    function.blocks[0].terminator.kind = GenericLIRTerminatorKind::Trap;

    program.replace_test_function(function);
}
