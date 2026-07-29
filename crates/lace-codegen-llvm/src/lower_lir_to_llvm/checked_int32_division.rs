//! LLVM expansion of checked signed `Int32` division and remainder.
//!
//! LLVM's `sdiv` and `srem` are partial operations: a zero divisor and the
//! two's-complement `MIN / -1` pair produce undefined or poison behavior.
//! Lace instead gives division and remainder a total checked contract over
//! continuing execution. This boundary recognizes the two invalid operand
//! cases, branches to `llvm.trap`, and emits the selected LLVM operation only
//! in the proven-valid continuation block.

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::values::{FunctionValue, IntValue};
use inkwell::IntPredicate;
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// One checked signed-`Int32` operation with the division precondition.
pub(super) enum CheckedInt32DivisionOperation {
    /// The quotient rounded toward zero.
    Divide,
    /// The remainder whose nonzero sign follows the dividend.
    Remainder,
}

/// The checked result and physical continuation produced by one expansion.
pub(super) struct LoweredCheckedInt32Division<'ctx> {
    value: IntValue<'ctx>,
    continuation: BasicBlock<'ctx>,
}

impl<'ctx> LoweredCheckedInt32Division<'ctx> {
    /// Returns the result computed only after the operand pair proved valid.
    pub(super) const fn value(&self) -> IntValue<'ctx> {
        self.value
    }

    /// Returns the block in which subsequent LIR instructions must begin.
    pub(super) const fn continuation(&self) -> BasicBlock<'ctx> {
        self.continuation
    }
}

/// Function-local LLVM facilities shared by checked division and remainder.
pub(super) struct CheckedInt32DivisionLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    llvm_function: FunctionValue<'ctx>,
}

impl<'ctx, 'request> CheckedInt32DivisionLowerer<'ctx, 'request> {
    /// Binds one checked division-family expansion to an LLVM function body.
    pub(super) const fn new(
        context: &'ctx Context,
        module: &'request Module<'ctx>,
        builder: &'request Builder<'ctx>,
        llvm_function: FunctionValue<'ctx>,
    ) -> Self {
        Self {
            context,
            module,
            builder,
            llvm_function,
        }
    }

    /// Guards the partial LLVM operation and emits it in the valid continuation.
    pub(super) fn lower(
        &self,
        operation: CheckedInt32DivisionOperation,
        dividend: IntValue<'ctx>,
        divisor: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> LoweredCheckedInt32Division<'ctx> {
        assert_eq!(dividend.get_type().get_bit_width(), 32);
        assert_eq!(divisor.get_type().get_bit_width(), 32);

        let prefix = format!("lace.checked.division.{}", result.index());
        let operands_are_invalid = self.emit_invalid_operands_predicate(dividend, divisor, &prefix);
        let continuation = self.emit_guarded_continuation(operands_are_invalid, &prefix);

        // The target operation is valid only under the predicate established by
        // the incoming branch. Emitting it here, rather than speculating it in
        // the predecessor, keeps LLVM's own partial semantics behind the guard.
        self.builder.position_at_end(continuation);
        let value = self.emit_valid_operation(operation, dividend, divisor, &prefix);

        LoweredCheckedInt32Division {
            value,
            continuation,
        }
    }

    /// Emits the Boolean predicate for every invalid signed operand pair.
    fn emit_invalid_operands_predicate(
        &self,
        dividend: IntValue<'ctx>,
        divisor: IntValue<'ctx>,
        prefix: &str,
    ) -> IntValue<'ctx> {
        let i32_type = self.context.i32_type();
        let zero = i32_type.const_zero();
        let minimum = i32_type.const_int(i32::MIN as i64 as u64, true);
        let negative_one = i32_type.const_all_ones();

        let divisor_is_zero = expect_llvm_builder_result(
            "checked division zero-divisor comparison",
            self.builder.build_int_compare(
                IntPredicate::EQ,
                divisor,
                zero,
                &format!("{prefix}.zero"),
            ),
        );
        let dividend_is_minimum = expect_llvm_builder_result(
            "checked division minimum-dividend comparison",
            self.builder.build_int_compare(
                IntPredicate::EQ,
                dividend,
                minimum,
                &format!("{prefix}.minimum"),
            ),
        );
        let divisor_is_negative_one = expect_llvm_builder_result(
            "checked division negative-one-divisor comparison",
            self.builder.build_int_compare(
                IntPredicate::EQ,
                divisor,
                negative_one,
                &format!("{prefix}.negative_one"),
            ),
        );
        let quotient_would_overflow = expect_llvm_builder_result(
            "checked division overflow-pair conjunction",
            self.builder.build_and(
                dividend_is_minimum,
                divisor_is_negative_one,
                &format!("{prefix}.overflow"),
            ),
        );
        expect_llvm_builder_result(
            "checked division invalid-pair disjunction",
            self.builder.build_or(
                divisor_is_zero,
                quotient_would_overflow,
                &format!("{prefix}.invalid"),
            ),
        )
    }

    /// Splits execution between the trap and proven-valid continuation paths.
    fn emit_guarded_continuation(
        &self,
        operands_are_invalid: IntValue<'ctx>,
        prefix: &str,
    ) -> BasicBlock<'ctx> {
        let trap_block = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.trap"));
        let continuation = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.continue"));
        expect_llvm_builder_result(
            "checked division validity branch",
            self.builder
                .build_conditional_branch(operands_are_invalid, trap_block, continuation),
        );

        self.builder.position_at_end(trap_block);
        let trap = Intrinsic::find("llvm.trap")
            .expect("LLVM 18 provides the trap intrinsic")
            .get_declaration(self.module, &[])
            .expect("the non-overloaded trap intrinsic has one declaration");
        expect_llvm_builder_result(
            "checked division trap call",
            self.builder.build_call(trap, &[], ""),
        );
        expect_llvm_builder_result(
            "checked division unreachable terminator",
            self.builder.build_unreachable(),
        );

        continuation
    }

    /// Emits the selected partial LLVM operation under a valid-input proof.
    fn emit_valid_operation(
        &self,
        operation: CheckedInt32DivisionOperation,
        dividend: IntValue<'ctx>,
        divisor: IntValue<'ctx>,
        prefix: &str,
    ) -> IntValue<'ctx> {
        let value_name = format!("{prefix}.value");
        match operation {
            CheckedInt32DivisionOperation::Divide => expect_llvm_builder_result(
                "checked signed Int32 quotient",
                self.builder
                    .build_int_signed_div(dividend, divisor, &value_name),
            ),
            CheckedInt32DivisionOperation::Remainder => expect_llvm_builder_result(
                "checked signed Int32 remainder",
                self.builder
                    .build_int_signed_rem(dividend, divisor, &value_name),
            ),
        }
    }
}
