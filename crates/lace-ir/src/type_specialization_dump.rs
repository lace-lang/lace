//! Deterministic observation surface for the private type-specialized draft.
//!
//! Reachable enum and struct definitions render before executable bodies so
//! case inventories and forward field references can be inspected independently
//! from reservation order.
//! Stable block identity is printed independently from presentation order,
//! entry role, and optional display metadata. Branches name only that identity
//! and carry their ordered block arguments explicitly, matching the semantics
//! consumed by monomorphic sealing.

use std::fmt::Write;

use crate::specialization_plan_dump::{format_environment, format_term, format_witness};
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializationDraft, TypeSpecializedBranchDestination,
    TypeSpecializedCallable, TypeSpecializedIncomingOperand, TypeSpecializedInstructionKind,
    TypeSpecializedTerminatorKind,
};
use crate::{
    GenericLIRProgram, GenericLIRScalarBoundaryOutcomeEvidence,
    GenericLIRScalarBoundaryRangeEvidence, MonomorphizationPlan,
};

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
    for contract in &draft.foreign_symbol_contracts {
        writeln!(
            output,
            "foreign_symbol symbol<{}> `{}` [{}]",
            contract.id.index(),
            contract.contract.symbol(),
            contract.contract.calling_convention().name(),
        )
        .expect("writing to a string cannot fail");
    }
    for foreign in &draft.foreign_functions {
        let parameters = format_foreign_parameters(draft, &foreign.parameters);
        let contract = draft
            .foreign_symbol_contract(foreign.linkage.symbol_contract)
            .expect("a rendered foreign linkage belongs to its draft");
        writeln!(
            output,
            "{}foreign {}@foreign<{}> [symbol: `{}`, contract: symbol<{}>]({parameters}) -> {}",
            if foreign.effects.requires_unsafe_authorization() {
                "unsafe "
            } else {
                ""
            },
            foreign.display_name,
            foreign.id.index(),
            contract.contract.symbol(),
            contract.id.index(),
            format_term(draft.source, draft.plan, foreign.return_type.term()),
        )
        .expect("writing to a string cannot fail");
    }
    for operation in &draft.compiler_operations {
        let parameters = format_external_parameters(draft, &operation.parameters);
        let scalar_evidence =
            format_scalar_evidence(operation.scalar_range, operation.scalar_outcome);
        writeln!(
            output,
            "{}compiler_operation {}@compiler_operation<{}>({parameters}) -> {}{scalar_evidence}",
            if operation.effects.requires_unsafe_authorization() {
                "unsafe "
            } else {
                ""
            },
            operation.kind.qualified_name(),
            operation.id.index(),
            format_term(draft.source, draft.plan, operation.return_type.term()),
        )
        .expect("writing to a string cannot fail");
    }
    if !draft.external_callables.is_empty() {
        writeln!(
            output,
            "external_order [{}]",
            draft
                .external_callables
                .iter()
                .map(|callable| format_callable(draft, callable.as_callable()))
                .collect::<Vec<_>>()
                .join(", ")
        )
        .expect("writing to a string cannot fail");
    }
    for enumeration in &draft.enums {
        writeln!(
            output,
            "enum {}@enum<{}> [type: {}]",
            enum_name(draft, enumeration.source),
            enumeration.id.index(),
            format_term(draft.source, draft.plan, enumeration.type_.term()),
        )
        .expect("writing to a string cannot fail");
        let has_payloads = enumeration
            .cases
            .iter()
            .any(|case| !case.payload.is_empty());
        for case in &enumeration.cases {
            if !has_payloads {
                writeln!(output, "  case #{} {}", case.id.ordinal(), case.name,)
                    .expect("writing to a string cannot fail");
                continue;
            }
            let payload = case
                .payload
                .iter()
                .map(|slot| {
                    let type_ = format_term(draft.source, draft.plan, slot.declared_type.term());
                    match &slot.external_label {
                        Some(label) => format!("{label}: {type_}"),
                        None => type_,
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            let runtime = if enumeration.runtime_possible_cases.contains(&case.id) {
                "possible"
            } else {
                "impossible"
            };
            let payload = (!payload.is_empty()).then(|| format!("({payload})"));
            writeln!(
                output,
                "  case #{} {}{} [runtime: {runtime}]",
                case.id.ordinal(),
                case.name,
                payload.as_deref().unwrap_or(""),
            )
            .expect("writing to a string cannot fail");
        }
    }
    for structure in &draft.structs {
        writeln!(
            output,
            "struct {} [type: {}]",
            struct_name(draft, structure.source),
            format_term(draft.source, draft.plan, structure.type_.term())
        )
        .expect("writing to a string cannot fail");
        for field in &structure.fields {
            writeln!(
                output,
                "  {} {}: {}",
                field.mutability.introducer_spelling(),
                field.name,
                format_term(draft.source, draft.plan, field.declared_type.term())
            )
            .expect("writing to a string cannot fail");
        }
    }
    for function in &draft.functions {
        let name = function_name(draft, function.template);
        let parameters = function
            .parameters
            .iter()
            .map(|parameter| {
                format!(
                    "{}%{}: {}",
                    parameter.passing_mode.source_prefix(),
                    parameter.value.index(),
                    format_term(draft.source, draft.plan, parameter.type_.term())
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let logical_result = if function.logical_result_type != function.return_type {
            format!(
                " [logical result: {}]",
                format_term(
                    draft.source,
                    draft.plan,
                    function.logical_result_type.term()
                )
            )
        } else {
            String::new()
        };
        writeln!(
            output,
            "{}function {name} [linkage: {}]({parameters}) -> {}{logical_result}",
            if function.effects.requires_unsafe_authorization() {
                "unsafe "
            } else {
                ""
            },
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
        for evidence in &function.evidence {
            writeln!(
                output,
                "  evidence witness#{} = {} [targets: {}]",
                evidence.witness.index(),
                format_witness(draft.source, draft.plan, evidence.witness),
                evidence
                    .requirement_targets
                    .iter()
                    .map(|target| format_callable(draft, *target))
                    .collect::<Vec<_>>()
                    .join(", ")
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
                    TypeSpecializedInstructionKind::StringLiteral(value) => {
                        let bytes = value
                            .utf8_code_units()
                            .iter()
                            .map(|byte| format!("{byte:02x}"))
                            .collect::<Vec<_>>()
                            .join(" ");
                        writeln!(
                            output,
                            "    %{result} = string utf8 [{bytes}] count {} : {type_}",
                            value.utf8_code_unit_count(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::StringCodeUnitCount { operand } => {
                        writeln!(
                            output,
                            "    %{result} = string utf8 count %{} : {type_}",
                            operand.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::StringCodeUnit {
                        operand,
                        index,
                        bounds_evidence,
                    } => {
                        let bounds = match bounds_evidence {
                            crate::LIRStringBoundsEvidence::KnownInBounds { index } => {
                                format!("known({index})")
                            }
                            crate::LIRStringBoundsEvidence::RuntimeGuardRequired => {
                                "runtime".to_owned()
                            }
                        };
                        writeln!(
                            output,
                            "    %{result} = string utf8 code-unit %{}, %{} [bounds: {bounds}] : {type_}",
                            operand.index(),
                            index.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ConstructTuple { elements } => {
                        let elements = elements
                            .iter()
                            .map(|element| format!("%{}", element.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(output, "    %{result} = tuple({elements}) : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ConstructArray { elements } => {
                        let elements = elements
                            .iter()
                            .map(|element| format!("%{}", element.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(output, "    %{result} = array({elements}) : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::RepeatArray { element, count } => {
                        writeln!(
                            output,
                            "    %{result} = repeat array %{}; {count} : {type_}",
                            element.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ArrayCount { array_type, .. } => {
                        let array_type = format_term(draft.source, draft.plan, array_type.term());
                        writeln!(output, "    %{result} = array count {array_type} : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::CheckArrayIndex {
                        array_type,
                        index,
                        bounds_evidence,
                    } => {
                        let array_type = format_term(draft.source, draft.plan, array_type.term());
                        let bounds = match bounds_evidence {
                            super::type_specialization::TypeSpecializedArrayBoundsEvidence::KnownInBounds {
                                index,
                            } => format!("known index {index}"),
                            super::type_specialization::TypeSpecializedArrayBoundsEvidence::RuntimeGuardRequired => {
                                "runtime guard".to_owned()
                            }
                        };
                        writeln!(
                            output,
                            "    %{result} = check array index %{} for {array_type} [{bounds}] : {type_}",
                            index.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::CheckForeignByteRegionBounds {
                        source,
                        start,
                        count,
                        bounds_evidence,
                    } => {
                        let bounds = match bounds_evidence {
                            crate::type_specialization::TypeSpecializedForeignByteRegionBoundsEvidence::KnownInBounds {
                                start,
                                count,
                            } => format!("known({start}, {count})"),
                            crate::type_specialization::TypeSpecializedForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                                "runtime guard".to_owned()
                            }
                        };
                        writeln!(
                            output,
                            "    %{result} = check foreign byte region {:?} %{} as {}[%{} + %{}] [{bounds}] : {type_}",
                            source.kind(),
                            source.value().index(),
                            format_term(draft.source, draft.plan, source.source_type().term()),
                            start.index(),
                            count.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::SelectArrayElement {
                        array_type,
                        base,
                        checked_index,
                    } => {
                        let array_type = format_term(draft.source, draft.plan, array_type.term());
                        writeln!(
                            output,
                            "    %{result} = select %{}[checked %{}] from {array_type} : {type_}",
                            base.index(),
                            checked_index.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::UpdateArrayElements {
                        array_type,
                        base,
                        updates,
                    } => {
                        let array_type = format_term(draft.source, draft.plan, array_type.term());
                        let updates = updates
                            .iter()
                            .map(|update| {
                                format!(
                                    "checked %{} = %{}",
                                    update.checked_index.index(),
                                    update.value.index(),
                                )
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = update %{} in {array_type} with [{updates}] : {type_}",
                            base.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ProjectTupleElement { base, ordinal } => {
                        writeln!(
                            output,
                            "    %{result} = project tuple[{ordinal}] from %{} : {type_}",
                            base.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::UpdateTupleElement {
                        base,
                        ordinal,
                        value,
                    } => {
                        writeln!(
                            output,
                            "    %{result} = update tuple[{ordinal}] in %{} with %{} : {type_}",
                            base.index(),
                            value.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ConstructStruct {
                        constructor,
                        initializers,
                    } => {
                        let definition = draft
                            .struct_definition(constructor.structure())
                            .expect("a rendered constructor belongs to its draft");
                        let initializers = initializers
                            .iter()
                            .map(|initializer| {
                                let field = draft
                                    .stored_field(initializer.field)
                                    .expect("a rendered initializer field belongs to its draft");
                                format!("{}: %{}", field.name, initializer.value.index())
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = construct {}({initializers}) : {type_}",
                            struct_name(draft, definition.source)
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ConstructEnumCase { case, initializers } => {
                        let definition = draft
                            .enum_definition(case.enumeration())
                            .expect("a rendered enum construction belongs to its draft");
                        let case = draft
                            .enum_case(*case)
                            .expect("a rendered enum construction retains exact case identity");
                        let initializers = initializers
                            .iter()
                            .map(|initializer| {
                                let slot = draft
                                    .enum_payload_slot(initializer.slot)
                                    .expect("a rendered enum initializer belongs to its case");
                                match &slot.external_label {
                                    Some(label) => {
                                        format!("{label}: %{}", initializer.value.index())
                                    }
                                    None => format!("%{}", initializer.value.index()),
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        if initializers.is_empty() {
                            writeln!(
                                output,
                                "    %{result} = construct case {}@enum<{}>.{} : {type_}",
                                enum_name(draft, definition.source),
                                definition.id.index(),
                                case.name,
                            )
                            .expect("writing to a string cannot fail");
                        } else {
                            writeln!(
                                output,
                                "    %{result} = construct case {}@enum<{}>.{}({initializers}) : {type_}",
                                enum_name(draft, definition.source),
                                definition.id.index(),
                                case.name,
                            )
                            .expect("writing to a string cannot fail");
                        }
                    }
                    TypeSpecializedInstructionKind::ProjectField { base, field } => {
                        let definition = draft
                            .struct_definition(field.structure())
                            .expect("a rendered projection owner belongs to its draft");
                        let field = draft
                            .stored_field(*field)
                            .expect("a rendered projection field belongs to its draft");
                        writeln!(
                            output,
                            "    %{result} = project {}.{} from %{} : {type_}",
                            struct_name(draft, definition.source),
                            field.name,
                            base.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::UpdateField { base, field, value } => {
                        let definition = draft
                            .struct_definition(field.structure())
                            .expect("a rendered update owner belongs to its draft");
                        let field = draft
                            .stored_field(*field)
                            .expect("a rendered update field belongs to its draft");
                        writeln!(
                            output,
                            "    %{result} = update {}.{} in %{} with %{} : {type_}",
                            struct_name(draft, definition.source),
                            field.name,
                            base.index(),
                            value.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::Call {
                        callable,
                        arguments,
                        authorization,
                    } => {
                        let callable = format_callable(draft, *callable);
                        let arguments = arguments
                            .iter()
                            .map(|argument| format!("%{}", argument.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = {}call {callable}({arguments}) : {type_}",
                            if authorization.is_explicit() {
                                "unsafe "
                            } else {
                                ""
                            }
                        )
                        .expect("writing to a string cannot fail");
                    }
                    TypeSpecializedInstructionKind::ForeignCall {
                        callable,
                        arguments,
                        authorization,
                    } => {
                        let arguments = arguments
                            .iter()
                            .map(|argument| match argument {
                                crate::type_specialization::TypeSpecializedForeignCallArgument::Value(value) => {
                                    format!("%{}", value.index())
                                }
                                crate::type_specialization::TypeSpecializedForeignCallArgument::ByteRegion(region) => {
                                    format!(
                                        "region<{:?}>(%{}, %{}, %{}; checked %{})",
                                        region.source.kind(),
                                        region.source.value().index(),
                                        region.start.index(),
                                        region.count.index(),
                                        region.bounds_check.index(),
                                    )
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = {}foreign call {}({arguments}) : {type_}",
                            if authorization.is_explicit() {
                                "unsafe "
                            } else {
                                ""
                            },
                            format_callable(draft, *callable)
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
                    writeln!(
                        output,
                        "    branch {}",
                        format_destination(draft, destination)
                    )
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
                        format_destination(draft, true_destination),
                        format_destination(draft, false_destination)
                    )
                    .expect("writing to a string cannot fail");
                }
                TypeSpecializedTerminatorKind::SwitchEnum {
                    scrutinee,
                    case_groups,
                } => {
                    writeln!(output, "    switch_enum %{}", scrutinee.index())
                        .expect("writing to a string cannot fail");
                    for group in case_groups {
                        let cases = group
                            .cases
                            .iter()
                            .map(|case| {
                                let definition = draft
                                    .enum_definition(case.enumeration())
                                    .expect("a rendered switch case belongs to its draft");
                                let case = draft
                                    .enum_case(*case)
                                    .expect("a rendered switch retains exact case identity");
                                format!(
                                    "{}@enum<{}>.{}",
                                    enum_name(draft, definition.source),
                                    definition.id.index(),
                                    case.name,
                                )
                            })
                            .collect::<Vec<_>>()
                            .join(" | ");
                        writeln!(
                            output,
                            "      case {cases} -> {}",
                            format_destination(draft, &group.destination),
                        )
                        .expect("writing to a string cannot fail");
                    }
                }
                TypeSpecializedTerminatorKind::Unreachable { source } => {
                    writeln!(output, "    unreachable %{}", source.index())
                        .expect("writing to a string cannot fail");
                }
                TypeSpecializedTerminatorKind::Trap => {
                    writeln!(output, "    trap").expect("writing to a string cannot fail");
                }
            }
        }
    }
    output
}

/// Renders one closed bodyless signature without exposing plan-owned IDs.
fn format_external_parameters(
    draft: &TypeSpecializationDraft<'_>,
    parameters: &[crate::type_specialization::TypeSpecializedCallableParameter],
) -> String {
    parameters
        .iter()
        .map(|parameter| {
            let type_ = format_term(draft.source, draft.plan, parameter.type_.term());
            parameter
                .external_label
                .as_deref()
                .map_or(type_.clone(), |label| format!("{label}: {type_}"))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Renders a foreign signature without pretending regions are runtime types.
fn format_foreign_parameters(
    draft: &TypeSpecializationDraft<'_>,
    parameters: &[crate::type_specialization::TypeSpecializedForeignCallableParameter],
) -> String {
    parameters
        .iter()
        .map(|parameter| {
            let type_ = match parameter.type_ {
                crate::type_specialization::TypeSpecializedForeignParameterType::Value(type_) => {
                    format_term(draft.source, draft.plan, type_.term())
                }
                crate::type_specialization::TypeSpecializedForeignParameterType::ByteRegion(
                    kind,
                ) => format!("region<{kind:?}>"),
            };
            parameter
                .external_label
                .as_deref()
                .map_or(type_.clone(), |label| format!("{label}: {type_}"))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Renders a draft-owned callable using only deterministic local coordinates.
fn format_callable(
    draft: &TypeSpecializationDraft<'_>,
    callable: TypeSpecializedCallable,
) -> String {
    match callable {
        TypeSpecializedCallable::Function(target) => draft
            .function(target)
            .expect("a rendered function target belongs to its draft")
            .linkage_name
            .clone(),
        TypeSpecializedCallable::ForeignFunction(target) => {
            let foreign = draft
                .foreign_function(target)
                .expect("a rendered foreign target belongs to its draft");
            format!(
                "foreign {}@foreign<{}>",
                foreign.display_name,
                target.index()
            )
        }
        TypeSpecializedCallable::CompilerOperation(target) => {
            let operation = draft
                .compiler_operation(target)
                .expect("a rendered compiler operation belongs to its draft");
            format!(
                "compiler_operation {}@compiler_operation<{}>",
                operation.kind.qualified_name(),
                target.index()
            )
        }
        TypeSpecializedCallable::KernelIntrinsic(intrinsic) => {
            format!("kernel::{}", intrinsic.stable_code())
        }
    }
}

/// Preserves proof-bearing scalar metadata in the intermediate debug surface.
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

fn struct_name<'source>(
    draft: &TypeSpecializationDraft<'source>,
    id: crate::GenericLIRStructID,
) -> &'source str {
    let definition = draft
        .source
        .struct_definition(id)
        .expect("a draft nominal identity retains its source definition");
    let declaration = draft
        .source
        .declaration(definition.declaration())
        .expect("a source nominal definition retains its declaration");
    draft
        .source
        .binding(declaration.binding())
        .expect("a source nominal declaration retains its binding")
        .name()
        .text()
        .unwrap_or("<anonymous>")
}

fn enum_name<'source>(
    draft: &TypeSpecializationDraft<'source>,
    id: crate::GenericLIREnumID,
) -> &'source str {
    let definition = draft
        .source
        .enum_definition(id)
        .expect("a draft enum identity retains its source definition");
    let declaration = draft
        .source
        .declaration(definition.declaration())
        .expect("a source enum definition retains its declaration");
    draft
        .source
        .binding(declaration.binding())
        .expect("a source enum declaration retains its binding")
        .name()
        .text()
        .unwrap_or("<anonymous>")
}

fn format_block_id(index: usize) -> String {
    format!("block<{index}>")
}

fn format_destination(
    draft: &TypeSpecializationDraft<'_>,
    destination: &TypeSpecializedBranchDestination,
) -> String {
    let incoming = destination
        .incoming
        .iter()
        .map(|incoming| match incoming {
            TypeSpecializedIncomingOperand::Value(value) => format!("%{}", value.index()),
            TypeSpecializedIncomingOperand::Payload(slot) => {
                let definition = draft
                    .enum_definition(slot.case().enumeration())
                    .expect("a rendered payload slot belongs to its specialized enum");
                let case = draft
                    .enum_case(slot.case())
                    .expect("a rendered payload slot belongs to its exact case");
                format!(
                    "payload {}@enum<{}>.{}[{}]",
                    enum_name(draft, definition.source),
                    definition.id.index(),
                    case.name,
                    slot.ordinal()
                )
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{}({incoming})",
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
