//! LLVM lowering for signed integer comparison kernel calls.
//!
//! LLVM integer values have no inherent signedness. The exact predicate chosen
//! here therefore carries the language contract: `SLT` interprets both operand
//! bit patterns as signed two's-complement values and produces canonical i1.
//! The caller supplies the exact LLVM integer type selected from the intrinsic
//! identity: fixed i32 for `Int32`, or the backend target's ordinary Lace data
//! layout for `Int`. Unlike checked arithmetic, comparison cannot overflow and
//! does not split the physical LLVM block or create a trap path.

use inkwell::builder::Builder;
use inkwell::types::IntType;
use inkwell::values::IntValue;
use inkwell::IntPredicate;
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// Emits signed less-than for two operands of one exact integer type.
pub(super) fn lower_signed_less_than<'ctx>(
    builder: &Builder<'ctx>,
    left: IntValue<'ctx>,
    right: IntValue<'ctx>,
    expected_type: IntType<'ctx>,
    description: &'static str,
    result: MonomorphicLIRValueID,
) -> IntValue<'ctx> {
    assert_eq!(left.get_type(), expected_type);
    assert_eq!(right.get_type(), expected_type);
    expect_llvm_builder_result(
        description,
        builder.build_int_compare(
            IntPredicate::SLT,
            left,
            right,
            &format!("lace.value.{}", result.index()),
        ),
    )
}
