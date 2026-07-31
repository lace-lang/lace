//! Deterministic rendering of sealed monomorphic control-flow graphs.
//!
//! A dump must expose the identities that backend consumers actually use
//! without leaking process-global program-owner numbers. Nominal definitions
//! and references therefore pair their source-facing names with stable
//! program-local `enum<N>` or `struct<N>` identities. Blocks similarly render
//! by stable function-local indices rather than presentation position. Entry
//! status and optional display names appear separately because neither
//! identifies a branch target.

use std::fmt::Write;

use crate::{
    MonomorphicLIRBlockID, MonomorphicLIRBranchDestination, MonomorphicLIRCallable,
    MonomorphicLIRFunctionOrigin, MonomorphicLIRIncomingOperand, MonomorphicLIRInstructionKind,
    MonomorphicLIRProgram, MonomorphicLIRScalarBoundaryOutcomeEvidence,
    MonomorphicLIRScalarBoundaryRangeEvidence, MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};

/// Renders only facts owned by a sealed monomorphic program.
pub fn dump_monomorphic_lir(program: &MonomorphicLIRProgram) -> String {
    let mut output = String::new();
    for contract in program.reachable_foreign_symbol_contracts() {
        writeln!(
            output,
            "foreign_symbol symbol<{}> `{}` [{:?}]",
            contract.id().index(),
            contract.symbol(),
            contract.calling_convention(),
        )
        .expect("writing to a string cannot fail");
    }
    for foreign in program.foreign_functions() {
        let contract = program
            .foreign_symbol_contract(foreign.linkage().symbol_contract())
            .expect("a rendered foreign linkage belongs to its program");
        let parameters = foreign
            .signature()
            .parameters()
            .iter()
            .map(|parameter| {
                let type_ = match parameter.type_() {
                    crate::MonomorphicLIRForeignParameterType::Value(type_) => {
                        format_type(program, type_)
                    }
                    crate::MonomorphicLIRForeignParameterType::ByteRegion(kind) => {
                        format!("region<{kind:?}>")
                    }
                };
                parameter
                    .external_label()
                    .map_or(type_.clone(), |label| format!("{label}: {type_}"))
            })
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            output,
            "{}foreign {}@foreign<{}> [symbol: `{}`, contract: symbol<{}>]({parameters}) -> {}",
            if foreign
                .signature()
                .effects()
                .requires_unsafe_authorization()
            {
                "unsafe "
            } else {
                ""
            },
            foreign.display_name(),
            foreign.id().index(),
            contract.symbol(),
            contract.id().index(),
            format_type(program, foreign.signature().result_type()),
        )
        .expect("writing to a string cannot fail");
    }
    for operation in program.compiler_operations() {
        let parameters = operation
            .parameters()
            .iter()
            .map(|parameter| {
                let type_ = format_type(program, parameter.type_());
                parameter
                    .external_label()
                    .map_or(type_.clone(), |label| format!("{label}: {type_}"))
            })
            .collect::<Vec<_>>()
            .join(", ");
        let scalar_evidence =
            format_scalar_evidence(operation.scalar_range(), operation.scalar_outcome());
        writeln!(
            output,
            "{}compiler_operation {}@compiler_operation<{}>({parameters}) -> {}{scalar_evidence}",
            if operation.effects().requires_unsafe_authorization() {
                "unsafe "
            } else {
                ""
            },
            operation.kind().qualified_name(),
            operation.id().index(),
            format_type(program, operation.result_type()),
        )
        .expect("writing to a string cannot fail");
    }
    for definition in program.enum_definitions() {
        writeln!(output, "enum {}", format_enum_reference(definition),)
            .expect("writing to a string cannot fail");
        let has_payloads = definition
            .cases()
            .iter()
            .any(|case| !case.payload().is_empty());
        for case in definition.cases() {
            if !has_payloads {
                writeln!(
                    output,
                    "  case {}@case<{}>",
                    case.name(),
                    case.id().ordinal(),
                )
                .expect("writing to a string cannot fail");
                continue;
            }
            let payload = case
                .payload()
                .iter()
                .map(|slot| {
                    let type_ = format_type(program, slot.type_());
                    slot.external_label()
                        .map_or(type_.clone(), |label| format!("{label}: {type_}"))
                })
                .collect::<Vec<_>>()
                .join(", ");
            let runtime = if definition.runtime_possible_cases().contains(&case.id()) {
                "possible"
            } else {
                "impossible"
            };
            let payload = (!payload.is_empty()).then(|| format!("({payload})"));
            writeln!(
                output,
                "  case {}@case<{}>{} [runtime: {runtime}]",
                case.name(),
                case.id().ordinal(),
                payload.as_deref().unwrap_or(""),
            )
            .expect("writing to a string cannot fail");
        }
    }
    for definition in program.struct_definitions() {
        writeln!(
            output,
            "struct {} [constructor: {}]",
            format_struct_reference(definition),
            format_constructor(definition.constructor())
        )
        .expect("writing to a string cannot fail");
        for field in definition.fields() {
            writeln!(
                output,
                "  {} {}: {}",
                field.mutability().introducer_spelling(),
                field.name(),
                format_type(program, field.type_())
            )
            .expect("writing to a string cannot fail");
        }
    }
    for function in program.functions() {
        let parameters = function
            .parameters()
            .iter()
            .map(|parameter| {
                format!(
                    "{}%{} {}: {}",
                    parameter.passing_mode().source_prefix(),
                    parameter.value().index(),
                    parameter.name(),
                    format_type(program, parameter.type_())
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let logical_result = if function.logical_result_type() != function.return_type() {
            format!(
                " [logical result: {}]",
                format_type(program, function.logical_result_type())
            )
        } else {
            String::new()
        };
        writeln!(
            output,
            "{}function {} [linkage: {}]({parameters}) -> {}{logical_result}",
            if function.effects().requires_unsafe_authorization() {
                "unsafe "
            } else {
                ""
            },
            function.display_name(),
            function.linkage_name(),
            format_type(program, function.return_type())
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
                        format_type(program, parameter.type_())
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
                let type_ = format_type(program, instruction.result_type());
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
                    MonomorphicLIRInstructionKind::StringLiteral(value) => {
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
                    MonomorphicLIRInstructionKind::StringCodeUnitCount { operand } => {
                        writeln!(
                            output,
                            "    %{result} = string utf8 count %{} : {type_}",
                            operand.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::StringCodeUnit {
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
                    MonomorphicLIRInstructionKind::ConstructTuple { elements } => {
                        let elements = elements
                            .iter()
                            .map(|element| format!("%{}", element.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(output, "    %{result} = tuple({elements}) : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::ConstructArray { elements } => {
                        let elements = elements
                            .iter()
                            .map(|element| format!("%{}", element.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(output, "    %{result} = array({elements}) : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::RepeatArray { element, count } => {
                        writeln!(
                            output,
                            "    %{result} = repeat array %{}; {count} : {type_}",
                            element.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::ArrayCount { array, .. } => {
                        let array_type = format_type(program, MonomorphicLIRType::Array(*array));
                        writeln!(output, "    %{result} = array count {array_type} : {type_}")
                            .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::CheckArrayIndex {
                        array,
                        index,
                        bounds_evidence,
                    } => {
                        let array_type = format_type(program, MonomorphicLIRType::Array(*array));
                        let bounds = match bounds_evidence {
                            super::MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index } => {
                                format!("known index {index}")
                            }
                            super::MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired => {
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
                    MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds {
                        source,
                        start,
                        count,
                        bounds_evidence,
                    } => {
                        let bounds = match bounds_evidence {
                            super::MonomorphicLIRForeignByteRegionBoundsEvidence::KnownInBounds {
                                start,
                                count,
                            } => format!("known({start}, {count})"),
                            super::MonomorphicLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                                "runtime guard".to_owned()
                            }
                        };
                        let source_type = source
                            .array()
                            .map(MonomorphicLIRType::Array)
                            .unwrap_or(MonomorphicLIRType::String);
                        writeln!(
                            output,
                            "    %{result} = check foreign byte region {:?} %{} as {}[%{} + %{}] [{bounds}] : {type_}",
                            source.kind(),
                            source.value().index(),
                            format_type(program, source_type),
                            start.index(),
                            count.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::SelectArrayElement {
                        array,
                        base,
                        checked_index,
                    } => {
                        let array_type = format_type(program, MonomorphicLIRType::Array(*array));
                        writeln!(
                            output,
                            "    %{result} = select %{}[checked %{}] from {array_type} : {type_}",
                            base.index(),
                            checked_index.index(),
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::UpdateArrayElements {
                        array,
                        base,
                        updates,
                    } => {
                        let array_type = format_type(program, MonomorphicLIRType::Array(*array));
                        let updates = updates
                            .iter()
                            .map(|update| {
                                format!(
                                    "checked %{} = %{}",
                                    update.checked_index().index(),
                                    update.value().index(),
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
                    MonomorphicLIRInstructionKind::ProjectTupleElement { base, ordinal } => {
                        writeln!(
                            output,
                            "    %{result} = project tuple[{ordinal}] from %{} : {type_}",
                            base.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::UpdateTupleElement {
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
                    MonomorphicLIRInstructionKind::ConstructStruct {
                        constructor,
                        initializers,
                    } => {
                        let definition = program
                            .struct_definition_for_constructor(*constructor)
                            .expect("a sealed constructor belongs to its monomorphic program");
                        let fields = initializers
                            .iter()
                            .map(|initializer| {
                                let field = definition
                                    .field(initializer.field())
                                    .expect("a sealed initializer retains exact field identity");
                                format!("{}: %{}", field.name(), initializer.value().index())
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = construct {}({fields}) : {type_}",
                            format_struct_reference(definition)
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::ConstructEnumCase { case, initializers } => {
                        let definition = program
                            .enum_definition(case.enumeration())
                            .expect("a rendered enum construction belongs to its program");
                        let case = definition
                            .case(*case)
                            .expect("a rendered construction retains exact case identity");
                        let initializers = initializers
                            .iter()
                            .map(|initializer| {
                                let slot = definition
                                    .payload_slot(initializer.slot())
                                    .expect("a rendered enum initializer belongs to its case");
                                match slot.external_label() {
                                    Some(label) => {
                                        format!("{label}: %{}", initializer.value().index())
                                    }
                                    None => format!("%{}", initializer.value().index()),
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        if initializers.is_empty() {
                            writeln!(
                                output,
                                "    %{result} = construct case {}.{} : {type_}",
                                format_enum_reference(definition),
                                case.name(),
                            )
                            .expect("writing to a string cannot fail");
                        } else {
                            writeln!(
                                output,
                                "    %{result} = construct case {}.{}({initializers}) : {type_}",
                                format_enum_reference(definition),
                                case.name(),
                            )
                            .expect("writing to a string cannot fail");
                        }
                    }
                    MonomorphicLIRInstructionKind::ProjectField { base, field } => {
                        let (definition, stored) = resolve_field(program, *field);
                        writeln!(
                            output,
                            "    %{result} = project {}.{} from %{} : {type_}",
                            format_struct_reference(definition),
                            stored.name(),
                            base.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::UpdateField { base, field, value } => {
                        let (definition, stored) = resolve_field(program, *field);
                        writeln!(
                            output,
                            "    %{result} = update {}.{} in %{} with %{} : {type_}",
                            format_struct_reference(definition),
                            stored.name(),
                            base.index(),
                            value.index()
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::Call {
                        callable,
                        arguments,
                        authorization,
                    } => {
                        let arguments = arguments
                            .iter()
                            .map(|argument| format!("%{}", argument.index()))
                            .collect::<Vec<_>>()
                            .join(", ");
                        writeln!(
                            output,
                            "    %{result} = {}call {}({arguments}) : {type_}",
                            if authorization.is_explicit() {
                                "unsafe "
                            } else {
                                ""
                            },
                            format_callable(program, *callable)
                        )
                        .expect("writing to a string cannot fail");
                    }
                    MonomorphicLIRInstructionKind::ForeignCall {
                        callable,
                        arguments,
                        authorization,
                    } => {
                        let arguments = arguments
                            .iter()
                            .map(|argument| match argument {
                                crate::MonomorphicLIRForeignCallArgument::Value(value) => {
                                    format!("%{}", value.index())
                                }
                                crate::MonomorphicLIRForeignCallArgument::ByteRegion(region) => {
                                    format!(
                                        "region<{:?}>(%{}, %{}, %{}; checked %{})",
                                        region.kind(),
                                        region.source().value().index(),
                                        region.start().index(),
                                        region.count().index(),
                                        region.bounds_check().index(),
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
                    writeln!(
                        output,
                        "    branch {}",
                        format_destination(program, destination)
                    )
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
                        format_destination(program, true_destination),
                        format_destination(program, false_destination)
                    )
                    .expect("writing to a string cannot fail");
                }
                MonomorphicLIRTerminatorKind::SwitchEnum {
                    scrutinee,
                    case_groups,
                } => {
                    writeln!(output, "    switch_enum %{}", scrutinee.index())
                        .expect("writing to a string cannot fail");
                    for group in case_groups {
                        let cases = group
                            .cases()
                            .iter()
                            .map(|case| {
                                let definition = program
                                    .enum_definition(case.enumeration())
                                    .expect("a rendered switch case belongs to its program");
                                let case = definition
                                    .case(*case)
                                    .expect("a rendered switch retains exact case identity");
                                format!("{}.{}", format_enum_reference(definition), case.name())
                            })
                            .collect::<Vec<_>>()
                            .join(" | ");
                        writeln!(
                            output,
                            "      case {cases} -> {}",
                            format_destination(program, group.destination()),
                        )
                        .expect("writing to a string cannot fail");
                    }
                }
                MonomorphicLIRTerminatorKind::Unreachable { source } => {
                    writeln!(output, "    unreachable %{}", source.index())
                        .expect("writing to a string cannot fail");
                }
                MonomorphicLIRTerminatorKind::Trap => {
                    writeln!(output, "    trap").expect("writing to a string cannot fail");
                }
            }
        }
    }
    output
}

fn format_block_id(id: MonomorphicLIRBlockID) -> String {
    format!("block<{}>", id.index())
}

fn format_destination(
    program: &MonomorphicLIRProgram,
    destination: &MonomorphicLIRBranchDestination,
) -> String {
    let incoming = destination
        .incoming()
        .iter()
        .map(|incoming| match incoming {
            MonomorphicLIRIncomingOperand::Value(value) => format!("%{}", value.index()),
            MonomorphicLIRIncomingOperand::Payload(slot) => {
                let definition = program
                    .enum_definition(slot.case().enumeration())
                    .expect("a rendered payload slot belongs to its sealed enum");
                let case = program
                    .enum_case(slot.case())
                    .expect("a rendered payload slot belongs to its exact case");
                format!(
                    "payload {}.{}[{}]",
                    format_enum_reference(definition),
                    case.name(),
                    slot.ordinal()
                )
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("{}({incoming})", format_block_id(destination.target()))
}

fn format_type(program: &MonomorphicLIRProgram, type_: MonomorphicLIRType) -> String {
    match type_ {
        MonomorphicLIRType::Bool => "Bool".to_owned(),
        MonomorphicLIRType::Byte => "Core.Byte".to_owned(),
        MonomorphicLIRType::String => "Core.String".to_owned(),
        MonomorphicLIRType::Unit => "Unit".to_owned(),
        MonomorphicLIRType::Int => "Int".to_owned(),
        MonomorphicLIRType::Int32 => "Int32".to_owned(),
        MonomorphicLIRType::TargetInteger(type_) => type_.qualified_name().to_owned(),
        MonomorphicLIRType::TargetPointer(type_) => type_.qualified_name(),
        MonomorphicLIRType::Tuple(tuple) => {
            let tuple = program
                .tuple_type(tuple)
                .expect("a rendered tuple type belongs to its monomorphic program");
            format!(
                "Tuple<{}>",
                tuple
                    .elements()
                    .iter()
                    .map(|element| format_type(program, *element))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        MonomorphicLIRType::Array(array) => {
            let array = program
                .array_type(array)
                .expect("a rendered Array type belongs to its monomorphic program");
            format!(
                "Array<{}, {}>",
                array.count(),
                format_type(program, array.element()),
            )
        }
        MonomorphicLIRType::Struct(structure) => {
            let definition = program
                .struct_definition(structure)
                .expect("a rendered nominal type belongs to its monomorphic program");
            format_struct_reference(definition)
        }
        MonomorphicLIRType::Enum(enumeration) => {
            let definition = program
                .enum_definition(enumeration)
                .expect("a rendered nominal enum belongs to its monomorphic program");
            format_enum_reference(definition)
        }
    }
}

fn format_enum_reference(definition: &crate::MonomorphicLIREnumDefinition) -> String {
    format!(
        "{}@enum<{}>",
        definition.display_name(),
        definition.id().index(),
    )
}

fn format_struct_reference(definition: &crate::MonomorphicLIRStructDefinition) -> String {
    format!(
        "{}@struct<{}>",
        definition.display_name(),
        definition.id().index()
    )
}

fn format_constructor(constructor: crate::MonomorphicLIRStructConstructorID) -> String {
    format!("constructor<struct<{}>>", constructor.structure().index())
}

fn resolve_field(
    program: &MonomorphicLIRProgram,
    field: crate::MonomorphicLIRFieldID,
) -> (
    &crate::MonomorphicLIRStructDefinition,
    &crate::MonomorphicLIRStoredField,
) {
    let definition = program
        .struct_definition(field.structure())
        .expect("a rendered field owner belongs to its monomorphic program");
    let stored = definition
        .field(field)
        .expect("a rendered aggregate operation retains exact field identity");
    (definition, stored)
}

fn format_callable(program: &MonomorphicLIRProgram, callable: MonomorphicLIRCallable) -> String {
    match callable {
        MonomorphicLIRCallable::Function(function) => program
            .function(function)
            .expect("a rendered callable belongs to its monomorphic program")
            .linkage_name()
            .to_owned(),
        MonomorphicLIRCallable::ForeignFunction(foreign) => {
            let foreign = program
                .foreign_function(foreign)
                .expect("a rendered foreign callable belongs to its monomorphic program");
            format!(
                "foreign {}@foreign<{}>",
                foreign.display_name(),
                foreign.id().index()
            )
        }
        MonomorphicLIRCallable::CompilerOperation(operation) => {
            let operation = program
                .compiler_operation(operation)
                .expect("a rendered compiler callable belongs to its monomorphic program");
            format!(
                "compiler_operation {}@compiler_operation<{}>",
                operation.kind().qualified_name(),
                operation.id().index()
            )
        }
        MonomorphicLIRCallable::KernelIntrinsic(intrinsic) => {
            format!("kernel::{}", intrinsic.stable_code())
        }
    }
}

/// Renders the selected-target range proof and nominal result constructors.
fn format_scalar_evidence(
    range: Option<MonomorphicLIRScalarBoundaryRangeEvidence>,
    outcome: Option<MonomorphicLIRScalarBoundaryOutcomeEvidence>,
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
