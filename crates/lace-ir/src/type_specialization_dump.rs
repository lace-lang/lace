//! Deterministic observation surface for the private type-specialized draft.
//!
//! Stable block identity is printed independently from presentation order,
//! entry role, and optional display metadata. Branches name only that identity
//! and carry their ordered block arguments explicitly, matching the semantics
//! consumed by monomorphic sealing.

use std::fmt::Write;

use crate::specialization_plan_dump::{format_environment, format_term, format_witness};
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializationDraft, TypeSpecializedBranchDestination,
    TypeSpecializedCallable, TypeSpecializedInstructionKind, TypeSpecializedTerminatorKind,
};
use crate::{GenericLIRProgram, MonomorphizationPlan};

/// Materializes and renders the type-specialized intermediate draft.
///
/// The returned text is a testing and debugging surface, not a serialization
/// format. The partially specialized node types remain crate-private until the
/// compiler can seal the complete monomorphic LIR boundary.
pub fn dump_type_specialized_lir(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
) -> String {
    dump_draft(&materialize_type_specializations(program, plan))
}

fn dump_draft(draft: &TypeSpecializationDraft<'_>) -> String {
    let mut output = String::new();
    for function in &draft.functions {
        let name = function_name(draft, function.template);
        let parameters = function
            .parameters
            .iter()
            .map(|parameter| {
                format!(
                    "%{}: {}",
                    parameter.value.index(),
                    format_term(draft.source, draft.plan, parameter.type_.term())
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            output,
            "function {name} [linkage: {}]({parameters}) -> {}",
            function.linkage_name,
            format_term(draft.source, draft.plan, function.return_type.term())
        )
        .expect("writing to a string cannot fail");
        let instance = draft
            .plan
            .instance(function.planned_instance)
            .expect("a draft function retains its planned instance");
        if instance.key().environment() != draft.plan.empty_environment() {
            writeln!(
                output,
                "  specialization {}",
                format_environment(draft.source, draft.plan, instance.key().environment())
            )
            .expect("writing to a string cannot fail");
        }
        for witness in &function.evidence {
            writeln!(
                output,
                "  evidence witness#{} = {}",
                witness.index(),
                format_witness(draft.source, draft.plan, *witness)
            )
            .expect("writing to a string cannot fail");
        }

        // Block presentation remains useful for reading a dump, but it cannot
        // stand in for control-flow identity. Each heading therefore prints the
        // stable ID first and labels entry/display roles separately; terminators
        // use the same ID syntax for their exact destinations.
        //
        for block in &function.blocks {
            let parameters = block
                .parameters
                .iter()
                .map(|parameter| {
                    format!(
                        "%{}: {}",
                        parameter.value.index(),
                        format_term(draft.source, draft.plan, parameter.type_.term())
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            let entry = if block.id == function.entry_block_id {
                " [entry]"
            } else {
                ""
            };
            let display_name = block
                .display_name
                .as_deref()
                .map(|name| format!(" [display: {name}]"))
                .unwrap_or_default();
            writeln!(
                output,
                "  block {}({parameters}){entry}{display_name}",
                format_block_id(block.id.index())
            )
            .expect("writing to a string cannot fail");
            for instruction in &block.instructions {
                let result = instruction.result.index();
                let type_ = format_term(draft.source, draft.plan, instruction.result_type.term());
                match &instruction.kind {
                    TypeSpecializedInstructionKind::UnitConstant => {
                        writeln!(output, "    %{result} = unit : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::BooleanConstant(value) => {
                        writeln!(output, "    %{result} = boolean {value} : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::IntegerConstant(value) => {
                        writeln!(output, "    %{result} = integer {value} : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::Call {
                        callable,
                        arguments,
                    } => {
                        let callable = match callable {
                            TypeSpecializedCallable::Function(target) => {
                                let target = draft
                                    .function(*target)
                                    .expect("a draft call target belongs to its draft");
                                target.linkage_name.clone()
                            }
                            TypeSpecializedCallable::KernelIntrinsic(intrinsic) => {
                                format!("kernel::{}", intrinsic.stable_code())
                            }
                        };
                        let arguments = arguments
                            .iter()
                            .map(|argument| format!("%{}", argument.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = call {callable}({arguments}) : {type_}"
                        )
                        .expect("writing to a string cannot fail");
                    }
                }
            }
            match &block.terminator.kind {
                TypeSpecializedTerminatorKind::Return(value) => {
                    writeln!(output, "    return %{}", value.index())
                        .expect("writing to a string cannot fail");
                }
                TypeSpecializedTerminatorKind::Branch(destination) => {
                    writeln!(output, "    branch {}", format_destination(destination))
                        .expect("writing to a string cannot fail");
                }
                TypeSpecializedTerminatorKind::ConditionalBranch {
                    condition,
                    true_destination,
                    false_destination,
                } => {
                    writeln!(
                        output,
                        "    branch_if %{} then {} else {}",
                        condition.index(),
                        format_destination(true_destination),
                        format_destination(false_destination)
                    )
                    .expect("writing to a string cannot fail");
                }
            }
        }
    }
    output
}

fn format_block_id(index: usize) -> String {
    format!("block<{index}>")
}

fn format_destination(destination: &TypeSpecializedBranchDestination) -> String {
    let arguments = destination
        .arguments
        .iter()
        .map(|argument| format!("%{}", argument.index()))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{}({arguments})",
        format_block_id(destination.target.index())
    )
}

fn function_name<'source>(
    draft: &TypeSpecializationDraft<'source>,
    id: crate::GenericLIRFunctionID,
) -> &'source str {
    let function = draft
        .source
        .function(id)
        .expect("a draft function retains a source-owned template");
    let declaration = draft
        .source
        .declaration(function.declaration())
        .expect("a function template has declaration content");
    draft
        .source
        .binding(declaration.binding())
        .expect("function declaration content has a logical binding")
        .name()
        .text()
        .unwrap_or("<anonymous>")
}
