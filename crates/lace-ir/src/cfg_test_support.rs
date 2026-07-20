//! Sealed control-flow fixtures for downstream black-box tests.
//!
//! Surface lowering cannot yet express every graph that post-generic compiler
//! phases must consume. The `cfg-test-support` feature bridges that temporary
//! gap without making mutable IR construction part of the public API. Each
//! factory starts from checked Lace declarations, replaces a body through the
//! crate-private generic-LIR builder, and runs ordinary monomorphization. A
//! client receives only an immutable [`MonomorphicLIRProgram`] that has passed
//! the same structural seal as production input.
//!
//! The fixtures deliberately vary block presentation independently of stable
//! identity. They are intended for compiler-crate contract tests, not for
//! production program construction.

use crate::generic_cfg_test_support::{
    body_defined_backedge_program, forward_dominated_use_program, generic_diamond_program,
    BlockPresentation,
};
use crate::{monomorphize_lir, GenericLIRProgram, MonomorphicLIRProgram};

/// Returns the Bool, Int32, and Unit generic-diamond instances in allocation order.
pub fn generic_diamond_in_allocation_order() -> MonomorphicLIRProgram {
    seal_fixture(generic_diamond_program(BlockPresentation::AllocationOrder))
}

/// Returns the Bool, Int32, and Unit generic-diamond instances in reversed presentation.
pub fn generic_diamond_in_reversed_presentation() -> MonomorphicLIRProgram {
    seal_fixture(generic_diamond_program(BlockPresentation::Reversed))
}

/// Returns a reversed loop whose backedge carries a body-defined Int32 value.
pub fn body_defined_backedge_in_reversed_presentation() -> MonomorphicLIRProgram {
    seal_fixture(body_defined_backedge_program(BlockPresentation::Reversed))
}

/// Returns a reversed forward graph whose successor uses an entry-defined value.
pub fn forward_dominated_use_in_reversed_presentation() -> MonomorphicLIRProgram {
    seal_fixture(forward_dominated_use_program())
}

/// Runs the production atomic monomorphization boundary for one trusted fixture.
fn seal_fixture(generic: GenericLIRProgram) -> MonomorphicLIRProgram {
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "the CFG test fixture should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_public_fixture_crosses_the_monomorphic_seal() {
        for program in [
            generic_diamond_in_allocation_order(),
            generic_diamond_in_reversed_presentation(),
            body_defined_backedge_in_reversed_presentation(),
            forward_dominated_use_in_reversed_presentation(),
        ] {
            assert!(!program.functions().is_empty());
            assert!(!program.roots().is_empty());
        }
    }
}
