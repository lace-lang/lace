//! LLVM control-flow expansion for dynamically checked fixed-Array indices.
//!
//! Sealed monomorphic LIR has already proved that the Array count is a
//! positive target-`Int` constant and that the runtime index has exactly that
//! signed type. LLVM's GEP operation does not perform a bounds check, and an
//! `inbounds` GEP outside its aggregate would instead create poison. This
//! boundary therefore proves both sides of `0 <= index < count`, sends either
//! failure to `llvm.trap`, and exposes only the proven-valid continuation to
//! later instructions.
//!
//! The helper deliberately stops at control flow. `CheckArrayIndex` owns this
//! expansion, while later selection or functional update instructions own the
//! Array representation and consume the checked-index SSA value. That
//! separation prevents duplicate guards and lets a Unit element retain logical
//! failure without manufacturing payload storage.

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::values::{FunctionValue, IntValue};
use inkwell::IntPredicate;
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// Function-local LLVM facilities used by one dynamic Array index check.
pub(super) struct CheckedArrayIndexLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    llvm_function: FunctionValue<'ctx>,
}

impl<'ctx, 'request> CheckedArrayIndexLowerer<'ctx, 'request> {
    /// Binds checked-index expansion to one exact LLVM function.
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

    /// Branches around invalid signed indices and returns the valid continuation.
    pub(super) fn lower(
        &self,
        index: IntValue<'ctx>,
        count: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> BasicBlock<'ctx> {
        assert_eq!(
            index.get_type(),
            count.get_type(),
            "a sealed Array index and count use the same target Int carrier",
        );

        // A single predicate represents the complement of the valid signed
        // half-open interval. Keeping both comparisons explicit preserves the
        // lower-bound check that an unsigned-only formulation could obscure.
        //
        let prefix = format!("lace.checked.array_index.{}", result.index());
        let zero = index.get_type().const_zero();
        let below_zero = expect_llvm_builder_result(
            "Array-index signed lower-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SLT,
                index,
                zero,
                &format!("{prefix}.below_zero"),
            ),
        );
        let at_or_above_count = expect_llvm_builder_result(
            "Array-index signed upper-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SGE,
                index,
                count,
                &format!("{prefix}.at_or_above_count"),
            ),
        );
        let invalid = expect_llvm_builder_result(
            "Array-index invalid-range disjunction",
            self.builder
                .build_or(below_zero, at_or_above_count, &format!("{prefix}.invalid")),
        );

        let trap_block = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.trap"));
        let continuation = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.continue"));

        // Both invalid cases converge on one terminal trap. The other edge is
        // the only path exposed to the caller for subsequent payload access.
        //
        expect_llvm_builder_result(
            "Array-index validity branch",
            self.builder
                .build_conditional_branch(invalid, trap_block, continuation),
        );

        self.builder.position_at_end(trap_block);
        let trap = Intrinsic::find("llvm.trap")
            .expect("LLVM 18 provides the trap intrinsic")
            .get_declaration(self.module, &[])
            .expect("the non-overloaded trap intrinsic has one declaration");
        expect_llvm_builder_result(
            "Array-index trap call",
            self.builder.build_call(trap, &[], ""),
        );
        expect_llvm_builder_result(
            "Array-index unreachable terminator",
            self.builder.build_unreachable(),
        );

        continuation
    }
}
