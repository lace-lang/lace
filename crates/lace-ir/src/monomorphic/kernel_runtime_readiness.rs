//! Native-readiness gate for closed compiler-kernel calls.
//!
//! Type specialization proves that kernel calls have truthful signatures, but
//! those signatures may mention runtime types outside the current monomorphic
//! subset. This gate runs before a published program identity is allocated. It
//! reports the first non-executable reachable contract at the user reachability
//! site that caused the compiler-supplied operation to enter the graph, falling
//! back to the instruction or function span only when no such site exists.
//!

use crate::type_specialization::{
    TypeSpecializationDraft, TypeSpecializedCallable, TypeSpecializedInstructionKind,
};
use crate::{LIRKernelRuntimeReadiness, MonomorphizationError, PlannedFunctionOrigin};

use super::readiness_error;

/// Rejects reachable kernel calls whose truthful contracts are not executable.
pub(super) fn validate_kernel_runtime_readiness(
    draft: &TypeSpecializationDraft<'_>,
) -> Result<(), MonomorphizationError> {
    for function in &draft.functions {
        for block in &function.blocks {
            for instruction in &block.instructions {
                let TypeSpecializedInstructionKind::Call {
                    callable: TypeSpecializedCallable::KernelIntrinsic(intrinsic),
                    ..
                } = &instruction.kind
                else {
                    continue;
                };
                let unsupported_type = match intrinsic.runtime_readiness() {
                    LIRKernelRuntimeReadiness::Executable => continue,
                    LIRKernelRuntimeReadiness::UnsupportedParameterType { type_, .. }
                    | LIRKernelRuntimeReadiness::UnsupportedResultType { type_ } => type_,
                };
                let span = match function.origin {
                    PlannedFunctionOrigin::Root { source_span, .. }
                    | PlannedFunctionOrigin::Call { source_span, .. }
                    | PlannedFunctionOrigin::Evidence { source_span, .. } => source_span,
                }
                .or(instruction.source_span)
                .or(function.source_span);
                return Err(readiness_error(
                    format!(
                        "kernel intrinsic `{}` cannot execute in monomorphic LIR",
                        intrinsic.stable_code()
                    ),
                    format!(
                        "this reachable call requires runtime `{}`, which is outside the sealed monomorphic subset",
                        unsupported_type.stable_code()
                    ),
                    span,
                ));
            }
        }
    }
    Ok(())
}
