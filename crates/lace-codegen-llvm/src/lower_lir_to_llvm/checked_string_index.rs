//! LLVM control-flow expansion for a dynamic String code-unit index.
//!
//! A String descriptor carries an immutable byte address and a signed Lace
//! `Int` count. Neither LLVM GEP nor load checks that descriptor's language
//! precondition, so dynamic access must reject both negative indices and
//! indices at or above the count before either operation is emitted. The
//! continuation returned here is therefore the only block in which lowering
//! may form the byte address.

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::values::{FunctionValue, IntValue};
use inkwell::IntPredicate;
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// Function-local expansion of one String bounds obligation.
pub(super) struct CheckedStringIndexLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    llvm_function: FunctionValue<'ctx>,
}

impl<'ctx, 'request> CheckedStringIndexLowerer<'ctx, 'request> {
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

    /// Emits the complete signed half-open bounds predicate and trap edge.
    pub(super) fn lower(
        &self,
        index: IntValue<'ctx>,
        count: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> BasicBlock<'ctx> {
        assert_eq!(
            index.get_type(),
            count.get_type(),
            "a String index and descriptor count use the same Lace Int carrier",
        );
        let prefix = format!("lace.checked.string_index.{}", result.index());
        let below_zero = expect_llvm_builder_result(
            "String-index signed lower-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SLT,
                index,
                index.get_type().const_zero(),
                &format!("{prefix}.below_zero"),
            ),
        );
        let at_or_above_count = expect_llvm_builder_result(
            "String-index signed upper-bound comparison",
            self.builder.build_int_compare(
                IntPredicate::SGE,
                index,
                count,
                &format!("{prefix}.at_or_above_count"),
            ),
        );
        let invalid = expect_llvm_builder_result(
            "String-index invalid-range disjunction",
            self.builder
                .build_or(below_zero, at_or_above_count, &format!("{prefix}.invalid")),
        );
        let trap_block = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.trap"));
        let continuation = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.continue"));
        expect_llvm_builder_result(
            "String-index validity branch",
            self.builder
                .build_conditional_branch(invalid, trap_block, continuation),
        );

        self.builder.position_at_end(trap_block);
        let trap = Intrinsic::find("llvm.trap")
            .expect("LLVM 18 provides the trap intrinsic")
            .get_declaration(self.module, &[])
            .expect("the non-overloaded trap intrinsic has one declaration");
        expect_llvm_builder_result(
            "String-index trap call",
            self.builder.build_call(trap, &[], ""),
        );
        expect_llvm_builder_result(
            "String-index unreachable terminator",
            self.builder.build_unreachable(),
        );
        continuation
    }
}
