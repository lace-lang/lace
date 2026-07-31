//! Inline LLVM expansion of authenticated target-family operation identities.
//!
//! The enclosing module resolves a program-owned operation ID to its sealed
//! [`MonomorphicLIRCompilerOperationKind`] before entering this module. Expansion
//! therefore never consults a source name, linkage symbol, or declaration text.
//! Target operations are compiler/target contracts rather than foreign calls:
//! they create no LLVM declaration and add no native dependency.

use std::collections::HashMap;

use inkwell::builder::Builder;
use inkwell::values::BasicValue;
use inkwell::IntPredicate;
use lace_ir::{
    MonomorphicLIRCompilerOperationKind, MonomorphicLIRInstruction,
    MonomorphicLIRTargetIntegerType, MonomorphicLIRTargetOperationKind, MonomorphicLIRType,
    MonomorphicLIRValueID,
};

use super::{expect_llvm_builder_result, LLVMBackendTarget, LoweredRuntimeValue};

/// Expands one sealed target operation at the current builder position.
pub(super) fn lower_target_operation_call<'ctx>(
    builder: &Builder<'ctx>,
    backend_target: &LLVMBackendTarget<'ctx>,
    instruction: &MonomorphicLIRInstruction,
    kind: MonomorphicLIRCompilerOperationKind,
    arguments: &[MonomorphicLIRValueID],
    values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
) -> LoweredRuntimeValue<'ctx> {
    match kind {
        MonomorphicLIRCompilerOperationKind::Target(MonomorphicLIRTargetOperationKind::CEqual) => {
            lower_c_equal(
                builder,
                backend_target,
                instruction,
                arguments,
                values_by_id,
            )
        }
        MonomorphicLIRCompilerOperationKind::ScalarBoundary(_) => {
            unreachable!("scalar boundaries lower through the aggregate-aware module context")
        }
    }
}

/// Compares two selected-target C `int` carriers as signless equal bit patterns.
///
/// Integer equality does not depend on signed interpretation, but the exact
/// operand width still comes from checked C ABI evidence through the shared
/// backend target adapter.
fn lower_c_equal<'ctx>(
    builder: &Builder<'ctx>,
    backend_target: &LLVMBackendTarget<'ctx>,
    instruction: &MonomorphicLIRInstruction,
    arguments: &[MonomorphicLIRValueID],
    values_by_id: &HashMap<MonomorphicLIRValueID, LoweredRuntimeValue<'ctx>>,
) -> LoweredRuntimeValue<'ctx> {
    let [left, right] = arguments else {
        panic!("sealed C.equal has exactly two operands")
    };
    let operand = |id| {
        let LoweredRuntimeValue::Materialized(value) = values_by_id
            .get(id)
            .copied()
            .expect("a sealed C.equal operand is already defined")
        else {
            panic!("sealed C.equal operands are materialized C.Int values")
        };
        value.into_int_value()
    };
    let left = operand(left);
    let right = operand(right);
    let c_int_type = backend_target.integer_type(MonomorphicLIRTargetIntegerType::CInt);
    assert_eq!(
        left.get_type(),
        c_int_type,
        "sealed C.equal operands use the selected C.Int width"
    );
    assert_eq!(right.get_type(), c_int_type);
    assert_eq!(
        instruction.result_type(),
        MonomorphicLIRType::Bool,
        "sealed C.equal returns Bool"
    );

    let name = format!("lace.value.{}", instruction.result().index());
    let equal = expect_llvm_builder_result(
        "C.equal integer comparison",
        builder.build_int_compare(IntPredicate::EQ, left, right, &name),
    );
    LoweredRuntimeValue::Materialized(equal.as_basic_value_enum())
}
