//! Deterministic text rendering for monomorphization plans.
//!
//! The dump is deliberately structural rather than backend-oriented.  It lets
//! tests and developers inspect which generic templates became reachable and
//! which canonical argument/evidence frames distinguish their instances before
//! any executable body is cloned.

use std::fmt::Write;

use crate::{
    CanonicalSpecializationEnvironmentID, CanonicalSpecializationEnvironmentKind,
    CanonicalSpecializationTermID, CanonicalSpecializationTermKind, CanonicalSpecializationValue,
    GenericLIRBindingName, GenericLIRProgram, MonomorphizationPlan, PlannedCallable,
};

/// Renders a stable, human-readable view of one specialization plan.
pub fn dump_monomorphization_plan(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
) -> String {
    let mut output = String::new();
    for root in plan.roots() {
        let instance = plan
            .instance(*root)
            .expect("a plan root belongs to the rendered plan");
        writeln!(
            output,
            "root {}",
            format_instance_name(
                program,
                plan,
                instance.key().template(),
                instance.key().environment()
            )
        )
        .expect("writing to a string cannot fail");
    }
    for instance in plan.instances() {
        writeln!(
            output,
            "instance {}",
            format_instance_name(
                program,
                plan,
                instance.key().template(),
                instance.key().environment()
            )
        )
        .expect("writing to a string cannot fail");
        for call in instance.calls() {
            match call.target() {
                PlannedCallable::Function(target) => {
                    let target = plan
                        .instance(target)
                        .expect("a planned call target belongs to the rendered plan");
                    writeln!(
                        output,
                        "  call %{} -> {}",
                        call.instruction().index(),
                        format_instance_name(
                            program,
                            plan,
                            target.key().template(),
                            target.key().environment(),
                        )
                    )
                    .expect("writing to a string cannot fail");
                }
                PlannedCallable::KernelIntrinsic(intrinsic) => {
                    writeln!(
                        output,
                        "  call %{} -> kernel::{intrinsic:?}",
                        call.instruction().index()
                    )
                    .expect("writing to a string cannot fail");
                }
            }
        }
    }
    output
}

fn format_instance_name(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    template: crate::GenericLIRFunctionID,
    environment: CanonicalSpecializationEnvironmentID,
) -> String {
    let function = program
        .function(template)
        .expect("a specialization key names a program-owned template");
    let declaration = program
        .declaration(function.declaration())
        .expect("a function template has declaration content");
    let binding = program
        .binding(declaration.binding())
        .expect("function declaration content has a logical binding");
    let name = match binding.name() {
        GenericLIRBindingName::Named { text, .. } => text.as_str(),
        GenericLIRBindingName::Anonymous => "<anonymous>",
    };
    let environment = format_environment(program, plan, environment);
    if environment.is_empty() {
        return name.to_owned();
    }
    format!("{name}{environment}")
}

pub(crate) fn format_environment(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    environment: CanonicalSpecializationEnvironmentID,
) -> String {
    let mut frames = Vec::new();
    let mut cursor = environment;
    loop {
        match plan
            .environment(cursor)
            .expect("a specialization key environment belongs to its plan")
            .kind()
        {
            CanonicalSpecializationEnvironmentKind::Empty => break,
            CanonicalSpecializationEnvironmentKind::Frame {
                parent,
                generic,
                arguments,
                evidence,
            } => {
                frames.push((*generic, arguments.as_slice(), evidence.as_slice()));
                cursor = *parent;
            }
        }
    }
    frames
        .into_iter()
        .rev()
        .map(|(generic, arguments, evidence)| {
            let generic = program
                .generic(generic)
                .expect("a canonical environment frame names a source generic");
            let declaration = program
                .declaration(generic.declaration())
                .expect("a source generic has declaration content");
            let name = program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                .unwrap_or("<anonymous>");
            let arguments = arguments
                .iter()
                .map(|argument| format_term(program, plan, *argument))
                .collect::<Vec<_>>()
                .join(", ");
            let evidence = evidence
                .iter()
                .map(|witness| format!("witness#{}", witness.index()))
                .collect::<Vec<_>>()
                .join(", ");
            if evidence.is_empty() {
                format!("<{name}#{}: {arguments}>", generic.id().index())
            } else {
                format!(
                    "<{name}#{}: {arguments}; evidence: {evidence}>",
                    generic.id().index()
                )
            }
        })
        .collect()
}

pub(crate) fn format_term(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    id: CanonicalSpecializationTermID,
) -> String {
    let term = plan
        .term(id)
        .expect("a canonical environment argument belongs to its plan");
    match term.kind() {
        CanonicalSpecializationTermKind::Concrete(value) => match value {
            CanonicalSpecializationValue::SignedInteger { value, .. } => value.to_string(),
            CanonicalSpecializationValue::BuiltinType(type_) => format!("{type_:?}"),
            CanonicalSpecializationValue::Universe(level) => format!("Universe({level})"),
            CanonicalSpecializationValue::ProtocolConstructor(constructor) => program
                .protocol_constructor(*constructor)
                .and_then(|constructor| program.declaration(constructor.declaration()))
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                .unwrap_or("<protocol>")
                .to_owned(),
            CanonicalSpecializationValue::ProtocolProposition(proposition) => {
                format!("protocol#{:?}", proposition.constructor().index())
            }
            CanonicalSpecializationValue::ConformanceWitness(witness) => {
                format!("witness#{}", witness.index())
            }
        },
        CanonicalSpecializationTermKind::IntrinsicApplication {
            intrinsic,
            arguments,
        } => format!(
            "{intrinsic:?}({})",
            arguments
                .iter()
                .map(|argument| format_term(program, plan, *argument))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        CanonicalSpecializationTermKind::Specialization {
            declaration,
            arguments,
            ..
        } => {
            let name = program
                .declaration(*declaration)
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                .unwrap_or("<declaration>");
            format!(
                "{name}<{}>",
                arguments
                    .iter()
                    .map(|argument| format_term(program, plan, *argument))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
    }
}
