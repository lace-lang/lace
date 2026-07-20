//! Deterministic rendering of sealed monomorphic control-flow graphs.
//!
//! A dump must expose the identities that control-flow consumers actually use
//! without making incidental program-owner numbers or vector positions part of
//! its text. Blocks therefore render by their stable function-local indices.
//! Entry status and optional display names appear separately, making it visible
//! that neither piece of metadata identifies a branch target.

use std::fmt::Write;

use crate::{
    MonomorphicLIRBlockID, MonomorphicLIRBranchDestination, MonomorphicLIRCallable,
    MonomorphicLIRFunctionOrigin, MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic,
    MonomorphicLIRProgram, MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};

/// Renders only facts owned by a sealed monomorphic program.
pub fn dump_monomorphic_lir(program: &MonomorphicLIRProgram) -> String {
    let mut output = String::new();
    for function in program.functions() {
        let parameters = function
            .parameters()
            .iter()
            .map(|parameter| {
                format!(
                    "%{} {}: {}",
                    parameter.value().index(),
                    parameter.name(),
                    format_type(parameter.type_())
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            output,
            "function {} [linkage: {}]({parameters}) -> {}",
            function.display_name(),
            function.linkage_name(),
            format_type(function.return_type())
        )
        .expect("writing to a string cannot fail");
        match function.origin() {
            MonomorphicLIRFunctionOrigin::Root { .. } => {
                writeln!(output, "  origin root").expect("writing to a string cannot fail");
            }
            MonomorphicLIRFunctionOrigin::Call { caller, .. } => {
                let caller = program
                    .function(caller)
                    .expect("a monomorphic call origin belongs to its program");
                writeln!(output, "  origin call from {}", caller.linkage_name())
                    .expect("writing to a string cannot fail");
            }
            MonomorphicLIRFunctionOrigin::Evidence { consumer, .. } => {
                let consumer = program
                    .function(consumer)
                    .expect("a monomorphic evidence origin belongs to its program");
                writeln!(output, "  origin evidence for {}", consumer.linkage_name())
                    .expect("writing to a string cannot fail");
            }
        }
        for evidence in function.evidence() {
            let targets = evidence
                .requirement_targets()
                .iter()
                .map(|target| format_callable(program, *target))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(
                output,
                "  evidence {} => [{targets}]",
                evidence.description()
            )
            .expect("writing to a string cannot fail");
        }
        for block in function.blocks() {
            let parameters = block
                .parameters()
                .iter()
                .map(|parameter| {
                    format!(
                        "%{}: {}",
                        parameter.value().index(),
                        format_type(parameter.type_())
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            let entry = if block.id() == function.entry_block_id() {
                " [entry]"
            } else {
                ""
            };
            let display_name = block
                .display_name()
                .map(|name| format!(" [display: {name}]"))
                .unwrap_or_default();
            writeln!(
                output,
                "  block {}({parameters}){entry}{display_name}",
                format_block_id(block.id())
            )
            .expect("writing to a string cannot fail");
            for instruction in block.instructions() {
                let result = instruction.result().index();
                let type_ = format_type(instruction.result_type());
                match instruction.kind() {
                    MonomorphicLIRInstructionKind::UnitConstant => {
                        writeln!(output, "    %{result} = unit : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::BooleanConstant(value) => {
                        writeln!(output, "    %{result} = boolean {value} : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::IntegerConstant(value) => {
                        writeln!(output, "    %{result} = integer {value} : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::Call {
                        callable,
                        arguments,
                    } => {
                        let arguments = arguments
                            .iter()
                            .map(|argument| format!("%{}", argument.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = call {}({arguments}) : {type_}",
                            format_callable(program, *callable)
                        )
                        .expect("writing to a string cannot fail");
                    }
                }
            }
            match block.terminator().kind() {
                MonomorphicLIRTerminatorKind::Return(value) => {
                    writeln!(output, "    return %{}", value.index())
                        .expect("writing to a string cannot fail");
                }
                MonomorphicLIRTerminatorKind::Branch(destination) => {
                    writeln!(output, "    branch {}", format_destination(destination))
                        .expect("writing to a string cannot fail");
                }
                MonomorphicLIRTerminatorKind::ConditionalBranch {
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

fn format_block_id(id: MonomorphicLIRBlockID) -> String {
    format!("block<{}>", id.index())
}

fn format_destination(destination: &MonomorphicLIRBranchDestination) -> String {
    let arguments = destination
        .arguments()
        .iter()
        .map(|argument| format!("%{}", argument.index()))
        .collect::<Vec<_>>()
        .join(", ");
    format!("{}({arguments})", format_block_id(destination.target()))
}

fn format_type(type_: MonomorphicLIRType) -> &'static str {
    match type_ {
        MonomorphicLIRType::Bool => "Bool",
        MonomorphicLIRType::Unit => "Unit",
        MonomorphicLIRType::Int32 => "Int32",
    }
}

fn format_callable(program: &MonomorphicLIRProgram, callable: MonomorphicLIRCallable) -> String {
    match callable {
        MonomorphicLIRCallable::Function(function) => program
            .function(function)
            .expect("a rendered callable belongs to its monomorphic program")
            .linkage_name()
            .to_owned(),
        MonomorphicLIRCallable::KernelIntrinsic(MonomorphicLIRKernelIntrinsic::WidenInt32ToInt) => {
            "kernel::WidenInt32ToInt".to_owned()
        }
    }
}
