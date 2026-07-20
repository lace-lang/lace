//! Deterministic rendering of sealed monomorphic LIR.

use std::fmt::Write;

use crate::{
    MonomorphicLIRCallable, MonomorphicLIRFunctionOrigin, MonomorphicLIRInstructionKind,
    MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType,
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
            writeln!(output, "  block {}", block.name()).expect("writing to a string cannot fail");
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
            }
        }
    }
    output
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
