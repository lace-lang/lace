//! LLVM expansion of checked signed-integer arithmetic kernel calls.
//!
//! A checked operation is not an ordinary LLVM function call. LLVM's signed
//! overflow intrinsics return both the wrapped bit pattern and an overflow bit;
//! this boundary turns that bit into Lace's required trap semantics. The
//! expansion splits the current physical LLVM block into a trap path and a
//! continuation. Its caller must therefore treat the continuation as the new
//! physical tail of the enclosing LIR block.
//!
//! The logical kernel contract has already distinguished `Int32` from
//! target-selected `Int`. This module consumes the LLVM integer type chosen by
//! that contract's lowering path and uses it solely to select the matching
//! overloaded LLVM intrinsic. It neither chooses a Lace width nor consults a
//! C-ABI carrier.

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::Module;
use inkwell::types::BasicType;
use inkwell::values::{BasicValue, FunctionValue, IntValue};
use lace_ir::MonomorphicLIRValueID;

use super::expect_llvm_builder_result;

/// One checked signed arithmetic operation understood by LLVM.
pub(super) enum CheckedSignedIntegerArithmeticOperation {
    /// Mathematical addition with a trap on an out-of-range result.
    Add,
    /// Mathematical subtraction with a trap on an out-of-range result.
    Subtract,
    /// Mathematical multiplication with a trap on an out-of-range result.
    Multiply,
}

impl CheckedSignedIntegerArithmeticOperation {
    /// Returns the overloaded LLVM intrinsic selected by this exact operation.
    const fn llvm_intrinsic_name(&self) -> &'static str {
        match self {
            Self::Add => "llvm.sadd.with.overflow",
            Self::Subtract => "llvm.ssub.with.overflow",
            Self::Multiply => "llvm.smul.with.overflow",
        }
    }
}

/// The value and physical continuation produced by one checked operation.
pub(super) struct LoweredCheckedSignedIntegerArithmetic<'ctx> {
    value: IntValue<'ctx>,
    continuation: BasicBlock<'ctx>,
}

impl<'ctx> LoweredCheckedSignedIntegerArithmetic<'ctx> {
    /// Returns the non-overflowing arithmetic result.
    pub(super) const fn value(&self) -> IntValue<'ctx> {
        self.value
    }

    /// Returns the LLVM block in which subsequent LIR instructions must begin.
    pub(super) const fn continuation(&self) -> BasicBlock<'ctx> {
        self.continuation
    }
}

/// Function-local LLVM facilities used by every checked arithmetic expansion.
pub(super) struct CheckedSignedIntegerArithmeticLowerer<'ctx, 'request> {
    context: &'ctx Context,
    module: &'request Module<'ctx>,
    builder: &'request Builder<'ctx>,
    llvm_function: FunctionValue<'ctx>,
}

impl<'ctx, 'request> CheckedSignedIntegerArithmeticLowerer<'ctx, 'request> {
    /// Binds checked arithmetic expansion to one LLVM function body.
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

    /// Expands one checked-arithmetic operation into overflow-aware LLVM CFG.
    pub(super) fn lower(
        &self,
        operation: CheckedSignedIntegerArithmeticOperation,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
        result: MonomorphicLIRValueID,
    ) -> LoweredCheckedSignedIntegerArithmetic<'ctx> {
        assert_eq!(
            left.get_type(),
            right.get_type(),
            "checked signed arithmetic requires one exact operand type",
        );
        assert!(
            left.get_type().get_bit_width() > 0,
            "a sealed signed arithmetic operand has a materialized width",
        );

        let integer_type = left.get_type();
        let operation = Intrinsic::find(operation.llvm_intrinsic_name())
            .expect("LLVM 18 provides signed overflow intrinsics")
            .get_declaration(self.module, &[integer_type.as_basic_type_enum()])
            .expect("one integer overload uniquely declares signed checked arithmetic");
        let prefix = format!("lace.checked.{}", result.index());
        let call = expect_llvm_builder_result(
            "checked arithmetic intrinsic call",
            self.builder.build_call(
                operation,
                &[
                    left.as_basic_value_enum().into(),
                    right.as_basic_value_enum().into(),
                ],
                &format!("{prefix}.pair"),
            ),
        );
        let pair = call
            .try_as_basic_value()
            .expect_basic("a signed overflow intrinsic returns its result pair")
            .into_struct_value();
        let value = expect_llvm_builder_result(
            "checked arithmetic value extraction",
            self.builder
                .build_extract_value(pair, 0, &format!("{prefix}.value")),
        )
        .into_int_value();
        let overflow = expect_llvm_builder_result(
            "checked arithmetic overflow extraction",
            self.builder
                .build_extract_value(pair, 1, &format!("{prefix}.overflow")),
        )
        .into_int_value();
        assert_eq!(overflow.get_type().get_bit_width(), 1);

        let trap_block = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.trap"));
        let continuation = self
            .context
            .append_basic_block(self.llvm_function, &format!("{prefix}.continue"));
        expect_llvm_builder_result(
            "checked arithmetic overflow branch",
            self.builder
                .build_conditional_branch(overflow, trap_block, continuation),
        );

        self.builder.position_at_end(trap_block);
        let trap = Intrinsic::find("llvm.trap")
            .expect("LLVM 18 provides the trap intrinsic")
            .get_declaration(self.module, &[])
            .expect("the non-overloaded trap intrinsic has one declaration");
        expect_llvm_builder_result(
            "checked arithmetic trap call",
            self.builder.build_call(trap, &[], ""),
        );
        expect_llvm_builder_result(
            "checked arithmetic unreachable terminator",
            self.builder.build_unreachable(),
        );

        LoweredCheckedSignedIntegerArithmetic {
            value,
            continuation,
        }
    }
}
