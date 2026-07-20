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
//! Fixtures that target block identity vary presentation independently of
//! stable identity. Others expose sealed graphs containing representations,
//! such as prelude-only kernel calls, that ordinary test source cannot name.
//! All are intended for compiler-crate contracts, not production construction.

use crate::generic_cfg_test_support::{
    body_defined_backedge_program, checked_add_int32_backedge_program,
    executable_binary_int32_kernel_program, forward_dominated_use_program, generic_diamond_program,
    signed_less_than_int32_constant_program, BlockPresentation,
};
use crate::{
    monomorphize_lir, GenericLIRKernelIntrinsic, GenericLIRProgram, MonomorphicLIRProgram,
};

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

/// Returns a reversed loop whose checked-add result directly supplies its backedge.
///
pub fn checked_add_int32_on_reversed_loop_backedge() -> MonomorphicLIRProgram {
    seal_fixture(checked_add_int32_backedge_program(
        BlockPresentation::Reversed,
    ))
}

/// Returns a reversed forward graph whose successor uses an entry-defined value.
pub fn forward_dominated_use_in_reversed_presentation() -> MonomorphicLIRProgram {
    seal_fixture(forward_dominated_use_program())
}

/// Returns a checked-add call whose result enters a successor block parameter.
pub fn checked_add_int32_with_successor_parameter() -> MonomorphicLIRProgram {
    binary_int32_kernel_fixture(GenericLIRKernelIntrinsic::CheckedAddInt32)
}

/// Returns a checked-subtract call whose result enters a successor block parameter.
pub fn checked_subtract_int32_with_successor_parameter() -> MonomorphicLIRProgram {
    binary_int32_kernel_fixture(GenericLIRKernelIntrinsic::CheckedSubtractInt32)
}

/// Returns a checked-multiply call whose result enters a successor block parameter.
pub fn checked_multiply_int32_with_successor_parameter() -> MonomorphicLIRProgram {
    binary_int32_kernel_fixture(GenericLIRKernelIntrinsic::CheckedMultiplyInt32)
}

/// Returns signed Int32 less-than whose Bool result enters a successor parameter.
pub fn signed_less_than_int32_with_successor_parameter() -> MonomorphicLIRProgram {
    binary_int32_kernel_fixture(GenericLIRKernelIntrinsic::SignedLessThanInt32)
}

/// Returns signed Int32 less-than over caller-provided constants in exact order.
pub fn signed_less_than_int32_constants(left: i32, right: i32) -> MonomorphicLIRProgram {
    seal_fixture(signed_less_than_int32_constant_program(left, right))
}

fn binary_int32_kernel_fixture(intrinsic: GenericLIRKernelIntrinsic) -> MonomorphicLIRProgram {
    seal_fixture(executable_binary_int32_kernel_program(intrinsic))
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
            checked_add_int32_on_reversed_loop_backedge(),
            forward_dominated_use_in_reversed_presentation(),
            checked_add_int32_with_successor_parameter(),
            checked_subtract_int32_with_successor_parameter(),
            checked_multiply_int32_with_successor_parameter(),
            signed_less_than_int32_with_successor_parameter(),
            signed_less_than_int32_constants(-1, 0),
        ] {
            assert!(!program.functions().is_empty());
            assert!(!program.roots().is_empty());
        }
    }
}
