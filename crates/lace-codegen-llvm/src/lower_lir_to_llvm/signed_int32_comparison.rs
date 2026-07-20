//! LLVM lowering for signed `Int32` comparison kernel calls.
//!
//! LLVM integer values have no inherent signedness. The exact predicate chosen
//! here therefore carries the language contract: `SLT` interprets both i32 bit
//! patterns as signed two's-complement values and produces canonical i1. Unlike
//! checked arithmetic, comparison cannot overflow and does not split the
//! physical LLVM block or create a trap path.

use inkwell::builder::Builder;
use inkwell::values::IntValue;
use inkwell::IntPredicate;
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// Emits signed less-than for two exact i32 operands.
pub(super) fn lower_signed_less_than<'ctx>(
    builder: &Builder<'ctx>,
    left: IntValue<'ctx>,
    right: IntValue<'ctx>,
    result: MonomorphicLIRValueID,
) -> IntValue<'ctx> {
    assert_eq!(left.get_type().get_bit_width(), 32);
    assert_eq!(right.get_type().get_bit_width(), 32);
    expect_llvm_builder_result(
        "signed Int32 less-than comparison",
        builder.build_int_compare(
            IntPredicate::SLT,
            left,
            right,
            &format!("lace.value.{}", result.index()),
        ),
    )
}
