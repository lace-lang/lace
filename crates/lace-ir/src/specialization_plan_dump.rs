//! Deterministic text rendering for monomorphization plans.
//!
//! The dump is deliberately structural rather than backend-oriented.  It lets
//! tests and developers inspect which generic templates, nominal enum
//! instances, and application-specific source blocks became reachable, and
//! which canonical argument/evidence frames distinguish function instances
//! before any executable body is cloned. Switch groups include their stable
//! source destination so normalized pruning remains observable without
//! suggesting a physical enum tag or backend layout.

use std::fmt::Write;

use crate::{
    CanonicalRequirementImplementationReference, CanonicalSpecializationEnvironmentID,
    CanonicalSpecializationEnvironmentKind, CanonicalSpecializationTermID,
    CanonicalSpecializationTermKind, CanonicalSpecializationValue,
    CanonicalSpecializationWitnessID, GenericLIRBindingName, GenericLIRDeclarationID,
    GenericLIRFunctionID, GenericLIRGenericID, GenericLIRProgram,
    GenericLIRScalarBoundaryOutcomeEvidence, GenericLIRScalarBoundaryRangeEvidence,
    MonomorphizationPlan, PlannedArrayBoundsEvidence, PlannedCallable, PlannedExternalCallable,
    PlannedIncomingOperand, PlannedTerminatorClosure,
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
    for callable in plan.external_callables() {
        writeln!(
            output,
            "external {}",
            format_external_callable(program, plan, *callable)
        )
        .expect("writing to a string cannot fail");
    }
    for enumeration in plan.enum_instances() {
        let source = program
            .enum_definition(enumeration.key().source())
            .expect("a planned enum belongs to the rendered program");
        writeln!(
            output,
            "enum {}@enum<{}> [type: {}]",
            declaration_name(program, source.declaration()),
            enumeration.id().index(),
            format_term(program, plan, enumeration.key().type_()),
        )
        .expect("writing to a string cannot fail");
        for case in source.cases() {
            writeln!(output, "  case #{} {}", case.id().ordinal(), case.name())
                .expect("writing to a string cannot fail");
        }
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
                        "  call %{} -> kernel::{}",
                        call.instruction().index(),
                        intrinsic.stable_code()
                    )
                    .expect("writing to a string cannot fail");
                }
                PlannedCallable::ForeignFunction(_) | PlannedCallable::CompilerOperation(_) => {
                    let external = match call.target() {
                        PlannedCallable::ForeignFunction(id) => {
                            PlannedExternalCallable::ForeignFunction(id)
                        }
                        PlannedCallable::CompilerOperation(id) => {
                            PlannedExternalCallable::CompilerOperation(id)
                        }
                        PlannedCallable::Function(_) | PlannedCallable::KernelIntrinsic(_) => {
                            unreachable!("this arm handles only external planned callables")
                        }
                    };
                    writeln!(
                        output,
                        "  call %{} -> {}",
                        call.instruction().index(),
                        format_external_callable(program, plan, external),
                    )
                    .expect("writing to a string cannot fail");
                }
            }
        }
        for block in &instance.closure().blocks {
            writeln!(output, "  block @{}", block.source_block.index())
                .expect("writing to a string cannot fail");
            for instruction in &block.instructions {
                if let Some(check) = instruction.array_index_check {
                    let bounds = match check.bounds_evidence {
                        PlannedArrayBoundsEvidence::KnownInBounds { index } => {
                            format!("known index {index}")
                        }
                        PlannedArrayBoundsEvidence::RuntimeGuardRequired => {
                            "runtime guard".to_owned()
                        }
                    };
                    writeln!(
                        output,
                        "  check index %{} -> {} [{bounds}]",
                        instruction.source_result.index(),
                        format_term(program, plan, check.array_type),
                    )
                    .expect("writing to a string cannot fail");
                }
                if let Some(array_type) = instruction.array_element_operation_type {
                    writeln!(
                        output,
                        "  array element operation %{} -> {}",
                        instruction.source_result.index(),
                        format_term(program, plan, array_type),
                    )
                    .expect("writing to a string cannot fail");
                }
                let Some(construction) = &instruction.enum_case_construction else {
                    continue;
                };
                let enumeration = plan
                    .enum_instance(construction.enumeration)
                    .expect("a rendered enum construction belongs to the plan");
                let source = program
                    .enum_definition(enumeration.key().source())
                    .expect("a rendered planned enum belongs to the source program");
                let case = source
                    .case(construction.case)
                    .expect("a rendered construction retains exact source case identity");
                writeln!(
                    output,
                    "  construct %{} -> {}@enum<{}>.{}",
                    instruction.source_result.index(),
                    declaration_name(program, source.declaration()),
                    enumeration.id().index(),
                    case.name(),
                )
                .expect("writing to a string cannot fail");
            }
            let switch = match &block.terminator {
                PlannedTerminatorClosure::SwitchEnum(switch) => switch,
                PlannedTerminatorClosure::Unreachable { source } => {
                    writeln!(output, "    unreachable %{}", source.index())
                        .expect("writing to a string cannot fail");
                    continue;
                }
                PlannedTerminatorClosure::Trap => {
                    writeln!(output, "    trap").expect("writing to a string cannot fail");
                    continue;
                }
                PlannedTerminatorClosure::Return
                | PlannedTerminatorClosure::Branch
                | PlannedTerminatorClosure::ConditionalBranch => continue,
            };
            let enumeration = plan
                .enum_instance(switch.enumeration)
                .expect("a rendered enum switch belongs to the plan");
            let source = program
                .enum_definition(enumeration.key().source())
                .expect("a rendered planned switch enum belongs to the source program");
            writeln!(
                output,
                "  switch %{} -> {}@enum<{}>",
                switch.source_scrutinee.index(),
                declaration_name(program, source.declaration()),
                enumeration.id().index(),
            )
            .expect("writing to a string cannot fail");
            for group in &switch.case_groups {
                let cases = group
                    .cases
                    .iter()
                    .map(|case| {
                        source
                            .case(*case)
                            .expect("a rendered switch retains exact source case identity")
                            .name()
                    })
                    .collect::<Vec<_>>()
                    .join(" | ");
                let incoming = group
                    .incoming
                    .iter()
                    .map(|incoming| match incoming {
                        PlannedIncomingOperand::Value(value) => {
                            format!("%{}", value.index())
                        }
                        PlannedIncomingOperand::Payload(slot) => {
                            let case = source
                                .case(slot.case())
                                .expect("a rendered planned payload retains its source case");
                            format!(
                                "payload {}.{}[{}]",
                                declaration_name(program, source.declaration()),
                                case.name(),
                                slot.ordinal()
                            )
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    output,
                    "    case {cases}({incoming}) -> @{}",
                    group.source_target.index()
                )
                .expect("writing to a string cannot fail");
            }
        }
    }
    output
}

/// Renders an external identity without leaking its plan-owner nonce.
fn format_external_callable(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    callable: PlannedExternalCallable,
) -> String {
    match callable {
        PlannedExternalCallable::ForeignFunction(id) => {
            let foreign = plan
                .foreign_function(id)
                .expect("a rendered foreign identity belongs to the specialization plan");
            let source = program
                .foreign_function_declaration(foreign.source())
                .expect("a planned foreign declaration belongs to the source program");
            let contract = plan
                .foreign_symbol_contract(foreign.symbol_contract())
                .expect("a planned foreign declaration names its plan's symbol contract");
            format!(
                "foreign#{} {} [symbol#{}: `{}`]",
                id.index(),
                declaration_name(program, source.declaration()),
                contract.id().index(),
                contract.contract().symbol(),
            )
        }
        PlannedExternalCallable::CompilerOperation(id) => {
            let operation = plan.compiler_operation(id).expect(
                "a rendered compiler-operation identity belongs to the specialization plan",
            );
            let source = program
                .compiler_operation_declaration(operation.source())
                .expect("a planned compiler operation belongs to the source program");
            let scalar_evidence =
                format_scalar_evidence(source.scalar_range(), source.scalar_outcome());
            format!(
                "compiler_operation#{} {}{scalar_evidence}",
                id.index(),
                source.kind().qualified_name(),
            )
        }
    }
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
            CanonicalSpecializationValue::CoreScalarType(crate::GenericLIRCoreScalar::Byte) => {
                "Core.Byte".to_owned()
            }
            CanonicalSpecializationValue::CoreStringType => "Core.String".to_owned(),
            CanonicalSpecializationValue::TargetCarrierType(carrier) => {
                carrier.qualified_name().to_owned()
            }
            CanonicalSpecializationValue::NominalStructType(structure) => program
                .struct_definition(*structure)
                .and_then(|definition| program.declaration(definition.declaration()))
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                .unwrap_or("<struct>")
                .to_owned(),
            CanonicalSpecializationValue::NominalEnumType(enumeration) => program
                .enum_definition(*enumeration)
                .and_then(|definition| program.declaration(definition.declaration()))
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                .unwrap_or("<enum>")
                .to_owned(),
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
        CanonicalSpecializationTermKind::TargetPointerType {
            constructor,
            pointee,
        } => {
            let constructor = program
                .target_pointer_constructor_declaration(*constructor)
                .expect("canonical target pointers retain authenticated source metadata");
            format!(
                "{}<{}>",
                constructor.kind().qualified_name(),
                format_term(program, plan, *pointee),
            )
        }
        CanonicalSpecializationTermKind::TupleType { elements } => format!(
            "Tuple<{}>",
            elements
                .iter()
                .map(|element| format_term(program, plan, *element))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        CanonicalSpecializationTermKind::ArrayType { count, element } => format!(
            "Array<{}, {}>",
            format_term(program, plan, *count),
            format_term(program, plan, *element),
        ),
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
        CanonicalSpecializationTermKind::FunctionType {
            parameters,
            effects,
            result_type,
        } => {
            let parameters = parameters
                .iter()
                .map(|parameter| {
                    let type_ = format_term(program, plan, parameter.type_());
                    let mode = parameter.passing_mode().source_prefix();
                    match parameter.external_label() {
                        Some(label) => format!("{mode}{label}: {type_}"),
                        None => format!("{mode}{type_}"),
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            let effect = if effects.requires_unsafe_authorization() {
                " unsafe"
            } else {
                ""
            };
            format!(
                "Func ({parameters}){effect} -> {}",
                format_term(program, plan, *result_type)
            )
        }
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

/// Renders one already-selected closed witness without performing lookup.
pub(crate) fn format_witness(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    id: CanonicalSpecializationWitnessID,
) -> String {
    let witness = plan
        .witness(id)
        .expect("rendered evidence belongs to its specialization plan");
    let proposition = witness.proposition();
    let protocol = program
        .protocol_constructor(proposition.constructor())
        .expect("closed evidence names a source protocol");
    let protocol_name = declaration_name(program, protocol.declaration());
    let proposition_arguments = proposition
        .arguments()
        .iter()
        .map(|argument| format_term(program, plan, *argument))
        .collect::<Vec<_>>()
        .join(", ");
    let implementation = program
        .implementation(witness.implementation())
        .expect("closed evidence names its selected implementation");
    let implementation_name = program
        .declaration(implementation.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .map(str::to_owned)
        .unwrap_or_else(|| "<anonymous implementation>".to_owned());
    let implementation_environment =
        format_environment(program, plan, witness.implementation_environment());
    let requirements = witness
        .requirements()
        .iter()
        .map(|mapping| {
            let requirement = mapping.requirement();
            let requirement_name = declaration_name(program, requirement.declaration());
            let requirement_environment =
                format_environment(program, plan, requirement.environment());
            let target = match mapping.implementation() {
                CanonicalRequirementImplementationReference::Function {
                    template,
                    environment,
                } => format!(
                    "{}{}",
                    function_name(program, template),
                    format_environment(program, plan, environment)
                ),
                CanonicalRequirementImplementationReference::Generic {
                    generic,
                    environment,
                } => format!(
                    "{}{}",
                    generic_name(program, generic),
                    format_environment(program, plan, environment)
                ),
                CanonicalRequirementImplementationReference::ForeignFunction(foreign) => {
                    let foreign = program
                        .foreign_function_declaration(foreign)
                        .expect("a closed foreign witness target belongs to its source program");
                    format!(
                        "foreign {} [symbol: `{}`]",
                        declaration_name(program, foreign.declaration()),
                        foreign.linkage().symbol(),
                    )
                }
                CanonicalRequirementImplementationReference::CompilerOperation(operation) => {
                    let operation = program.compiler_operation_declaration(operation).expect(
                        "a closed compiler-operation witness belongs to its source program",
                    );
                    format!("compiler operation {}", operation.kind().qualified_name())
                }
                CanonicalRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                    format!("kernel::{}", intrinsic.stable_code())
                }
            };
            format!("{requirement_name}{requirement_environment} -> {target}")
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{protocol_name}<{proposition_arguments}> via {implementation_name}{implementation_environment} {{{requirements}}}"
    )
}

/// Keeps scalar proof evidence observable before type-specialized materialization.
fn format_scalar_evidence(
    range: Option<GenericLIRScalarBoundaryRangeEvidence>,
    outcome: Option<GenericLIRScalarBoundaryOutcomeEvidence>,
) -> String {
    match (range, outcome) {
        (None, None) => String::new(),
        (Some(range), None) => format!(
            " [range: {:?} -> {:?}, outcome: total]",
            range.source(),
            range.destination(),
        ),
        (Some(range), Some(outcome)) => format!(
            " [range: {:?} -> {:?}, outcome: checked(Result enum<{}> \
             Success case<{}>.payload<{}> Failure case<{}>.payload<{}>; \
             IntegerConversionError enum<{}> BelowMinimum case<{}> AboveMaximum case<{}>)]",
            range.source(),
            range.destination(),
            outcome.result_enum().index(),
            outcome.success_case().ordinal(),
            outcome.success_payload().ordinal(),
            outcome.failure_case().ordinal(),
            outcome.failure_payload().ordinal(),
            outcome.integer_conversion_error_enum().index(),
            outcome.below_minimum_case().ordinal(),
            outcome.above_maximum_case().ordinal(),
        ),
        (None, Some(_)) => {
            unreachable!("checked scalar outcome evidence always accompanies range evidence")
        }
    }
}

fn function_name(program: &GenericLIRProgram, id: GenericLIRFunctionID) -> &str {
    let function = program
        .function(id)
        .expect("a closed witness target names a source function");
    declaration_name(program, function.declaration())
}

fn generic_name(program: &GenericLIRProgram, id: GenericLIRGenericID) -> &str {
    let generic = program
        .generic(id)
        .expect("a closed witness target names a source generic");
    declaration_name(program, generic.declaration())
}

fn declaration_name(program: &GenericLIRProgram, id: GenericLIRDeclarationID) -> &str {
    program
        .declaration(id)
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
        .unwrap_or("<anonymous>")
}
