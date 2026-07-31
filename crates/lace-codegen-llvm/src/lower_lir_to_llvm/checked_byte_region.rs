//! LLVM control-flow expansion for call-scoped byte-region bounds.
//!
//! The region adapter receives two signed Lace `Int` operands and one exact
//! available count. Fixed Arrays supply a closed structural count, while
//! Strings supply the count projected from their immutable descriptor. The
//! adapter must establish the half-open extent
//! `[start, start + count)` without ever evaluating the potentially
//! overflowing sum. The complement is expressed as:
//!
//! ```text
//! start < 0
//!     || count < 0
//!     || start > available
//!     || count > available - start
//! ```
//!
//! LLVM integer subtraction without `nsw` wraps rather than becoming poison.
//! If `start` is outside `[0, available]`, an earlier disjunct already makes
//! the extent invalid; otherwise `available - start` is mathematically exact.
//! Thus the final disjunction remains correct for every bit pattern while the
//! valid continuation alone reaches region spill and native invocation.

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::values::{FunctionValue, IntValue};
use inkwell::IntPredicate;
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// Function-local facilities for one dynamic byte-region check.
pub(super) struct CheckedByteRegionLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    llvm_function: FunctionValue<'ctx>,
}

impl<'ctx, 'request> CheckedByteRegionLowerer<'ctx, 'request> {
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

    /// Traps on any invalid extent and returns its sole valid continuation.
    pub(super) fn lower(
        &self,
        start: IntValue<'ctx>,
        count: IntValue<'ctx>,
        available: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> BasicBlock<'ctx> {
        assert_eq!(start.get_type(), count.get_type());
        assert_eq!(start.get_type(), available.get_type());

        let prefix = format!("lace.checked.foreign_byte_region.{}", result.index());
        let zero = start.get_type().const_zero();
        let start_negative = expect_llvm_builder_result(
            "byte-region start lower-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SLT,
                start,
                zero,
                &format!("{prefix}.start_negative"),
            ),
        );
        let count_negative = expect_llvm_builder_result(
            "byte-region count lower-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SLT,
                count,
                zero,
                &format!("{prefix}.count_negative"),
            ),
        );
        let start_after_available = expect_llvm_builder_result(
            "byte-region start upper-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SGT,
                start,
                available,
                &format!("{prefix}.start_after_available"),
            ),
        );
        let remaining = expect_llvm_builder_result(
            "byte-region overflow-safe remaining count",
            self.builder
                .build_int_sub(available, start, &format!("{prefix}.remaining")),
        );
        let count_after_remaining = expect_llvm_builder_result(
            "byte-region count upper-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SGT,
                count,
                remaining,
                &format!("{prefix}.count_after_remaining"),
            ),
        );
        let negative = expect_llvm_builder_result(
            "byte-region negative-bound disjunction",
            self.builder.build_or(
                start_negative,
                count_negative,
                &format!("{prefix}.negative"),
            ),
        );
        let upper = expect_llvm_builder_result(
            "byte-region upper-bound disjunction",
            self.builder.build_or(
                start_after_available,
                count_after_remaining,
                &format!("{prefix}.upper"),
            ),
        );
        let invalid = expect_llvm_builder_result(
            "byte-region invalid-range disjunction",
            self.builder
                .build_or(negative, upper, &format!("{prefix}.invalid")),
        );

        let trap_block = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.trap"));
        let continuation = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.continue"));
        expect_llvm_builder_result(
            "byte-region validity branch",
            self.builder
                .build_conditional_branch(invalid, trap_block, continuation),
        );

        self.builder.position_at_end(trap_block);
        let trap = Intrinsic::find("llvm.trap")
            .expect("LLVM 18 provides the trap intrinsic")
            .get_declaration(self.module, &[])
            .expect("the non-overloaded trap intrinsic has one declaration");
        expect_llvm_builder_result(
            "byte-region trap call",
            self.builder.build_call(trap, &[], ""),
        );
        expect_llvm_builder_result(
            "byte-region unreachable terminator",
            self.builder.build_unreachable(),
        );

        continuation
    }
}
