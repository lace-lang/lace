//! Source-facing debug trees for program-owned generic LIR.
//!
//! The dump is an observation surface for compiler tests, not a serialization
//! format. It deliberately resolves every name and structural term through the
//! [`GenericLIRProgram`] that owns it. Consequently
//! the text contains source spellings and deterministic arena-local ordinals,
//! never process-global owner identities or semantic handles.
//!
//! Control flow prints each stable block identity independently from its entry
//! role and optional display name. Branch destinations use only that identity
//! and print each ordered existing-value or edge-produced payload operand.
//! Generic enum definitions print both their telescope and rigid applied
//! template type. Every template case is marked conservatively possible so the
//! definition view cannot be mistaken for the refined inventory of one exact
//! SSA application.

use std::collections::HashSet;
use std::fmt::{self, Write};

use lace_target::IntegerSignedness;

use crate::{
    GenericLIRBinder, GenericLIRBinderPresentation, GenericLIRBindingID, GenericLIRBindingOrigin,
    GenericLIRBuiltinType, GenericLIRCallableReference, GenericLIRCompileTimeIntrinsic,
    GenericLIRCompileTimeTermID, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIRDeclarationID, GenericLIRDeclarationKind, GenericLIRDeclarationReference,
    GenericLIREvidence, GenericLIRForeignFunctionDeclaration, GenericLIRFunction,
    GenericLIRFunctionReference, GenericLIRGeneric, GenericLIRGenericReference,
    GenericLIRImplementationKind, GenericLIRImplementationReference, GenericLIRIncomingOperand,
    GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRModule,
    GenericLIRProgram, GenericLIRProtocolConstructor, GenericLIRProtocolPropositionID,
    GenericLIRRequirementImplementationReference, GenericLIRScalarBoundaryOutcomeEvidence,
    GenericLIRScalarBoundaryRangeEvidence, GenericLIRScalarIntegerDomain,
    GenericLIRStructDefinition, GenericLIRSubstitutionEnvironmentID,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRSynthesizedBindingRole, GenericLIRTerminator,
    GenericLIRTerminatorKind, GenericLIRType, GenericLIRValueID, LIRForeignABIResult,
    LIRForeignABIValueType,
};

/// Formats one complete generic LIR program as a deterministic debug tree.
///
/// Activated environment declarations appear first as inert kind-local metadata,
/// followed by the checked foreign inventory and modules explicitly presented
/// by the program. Referenced prelude, synthesized, and kernel declarations are
/// still resolved for names, types, call targets, propositions, and evidence
/// without gaining top-level presentation membership.
pub fn dump_lir_program(program: &GenericLIRProgram) -> String {
    let mut dumper = GenericLIRTreeDumper::new(program);

    dumper.dump_environment_metadata();
    dumper.dump_foreign_declarations();
    for module in program.modules() {
        dumper.dump_module(module);
    }

    dumper.finish()
}

struct GenericLIRTreeDumper<'program> {
    program: &'program GenericLIRProgram,
    output: String,
    indent: usize,
}

impl<'program> GenericLIRTreeDumper<'program> {
    fn new(program: &'program GenericLIRProgram) -> Self {
        Self {
            program,
            output: String::new(),
            indent: 0,
        }
    }

    fn finish(self) -> String {
        self.output
    }

    /// Writes only activated environment inventories, keeping ordinary dumps stable.
    fn dump_environment_metadata(&mut self) {
        if !self.program.target_carrier_declarations().is_empty() {
            self.line("target carriers");
            self.indented(|dumper| {
                for declaration in dumper.program.target_carrier_declarations() {
                    dumper.line(declaration.carrier().qualified_name());
                }
            });
        }
        if !self
            .program
            .target_pointer_constructor_declarations()
            .is_empty()
        {
            self.line("target pointer constructors");
            self.indented(|dumper| {
                for declaration in dumper.program.target_pointer_constructor_declarations() {
                    dumper.line(format_args!(
                        "{}<{}: {}>",
                        declaration.kind().qualified_name(),
                        declaration.parameter_name(),
                        dumper.render_type(declaration.parameter_type()),
                    ));
                }
            });
        }
        if !self.program.compiler_operation_declarations().is_empty() {
            self.line("compiler operations");
            self.indented(|dumper| {
                for declaration in dumper.program.compiler_operation_declarations() {
                    let parameters = declaration
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            let type_ = dumper.render_type(parameter.type_());
                            parameter
                                .external_label()
                                .map_or(type_.clone(), |label| format!("{label}: {type_}"))
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    let effect = if declaration.effects().requires_unsafe_authorization() {
                        " unsafe"
                    } else {
                        ""
                    };
                    let scalar_evidence = format_scalar_evidence(
                        declaration.scalar_range(),
                        declaration.scalar_outcome(),
                    );
                    dumper.line(format_args!(
                        "{}({parameters}){effect} -> {}{scalar_evidence}",
                        declaration.kind().qualified_name(),
                        dumper.render_type(declaration.result_type()),
                    ));
                }
            });
        }
    }

    /// Writes inert foreign declarations after the target vocabulary they use.
    ///
    /// The logical line retains Lace identity and source parameter structure.
    /// The two indented ABI lines make direct `Unit` erasure observable without
    /// allowing either ABI view to replace that logical callable signature.
    fn dump_foreign_declarations(&mut self) {
        if self.program.foreign_function_declarations().is_empty() {
            return;
        }

        self.line("foreign declarations");
        self.indented(|dumper| {
            for foreign in dumper.program.foreign_function_declarations() {
                dumper.dump_foreign_declaration(foreign);
            }
        });
    }

    fn dump_foreign_declaration(&mut self, foreign: &GenericLIRForeignFunctionDeclaration) {
        let declaration = self
            .program
            .declaration(foreign.declaration())
            .expect("foreign metadata retains its ordinary Lace declaration");
        let binding = self
            .program
            .binding(declaration.binding())
            .expect("a foreign declaration retains its named binding");
        let name = binding
            .name()
            .text()
            .expect("a foreign declaration has a written Lace name");
        let origin = match binding.origin() {
            GenericLIRBindingOrigin::PrimarySource { .. } => "primary".to_owned(),
            GenericLIRBindingOrigin::Environment {
                role,
                source_part_role,
                ..
            } => {
                let part = match source_part_role {
                    lace_sema::EnvironmentModuleSourcePartRole::PublicInterface => "",
                    lace_sema::EnvironmentModuleSourcePartRole::PrivateImplementation => {
                        " private implementation"
                    }
                };
                format!("environment {}{part}", role.stable_name())
            }
            GenericLIRBindingOrigin::Prelude { .. }
            | GenericLIRBindingOrigin::Synthesized { .. }
            | GenericLIRBindingOrigin::Kernel { .. } => {
                unreachable!("generic-LIR validation restricts foreign declaration origins")
            }
        };
        let parameters = foreign
            .parameters()
            .iter()
            .map(|parameter| {
                let names = parameter.external_label().map_or_else(
                    || parameter.internal_name().to_owned(),
                    |label| format!("{label} {}", parameter.internal_name()),
                );
                let type_ = match parameter.type_() {
                    crate::GenericLIRForeignParameterType::Value(type_) => self.render_type(type_),
                    crate::GenericLIRForeignParameterType::ByteRegion(kind) => {
                        format!("region<{kind:?}>")
                    }
                };
                format!("{names}: {type_}")
            })
            .collect::<Vec<_>>()
            .join(", ");
        let contract = foreign.linkage().symbol_contract();
        let unsafe_prefix = if foreign
            .signature()
            .effects()
            .requires_unsafe_authorization()
        {
            "unsafe "
        } else {
            ""
        };
        self.line(format_args!(
            "{origin} {unsafe_prefix}foreign function {name} [{} symbol: \"{}\"]({parameters}) -> {}",
            contract.calling_convention().name(),
            contract.symbol(),
            self.render_type(foreign.signature().result_type()),
        ));
        self.indented(|dumper| {
            let lowering_parameters = foreign
                .abi_lowering_signature()
                .parameters()
                .iter()
                .map(|slot| {
                    format!(
                        "#{}: {}",
                        slot.logical_parameter_ordinal(),
                        render_foreign_abi_value_type(slot.abi_type()),
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            dumper.line(format_args!(
                "ABI lowering ({lowering_parameters}) -> {}",
                render_foreign_abi_result(foreign.abi_lowering_signature().result()),
            ));

            let compatibility_parameters = foreign
                .abi_compatibility_signature()
                .parameter_types()
                .iter()
                .map(|type_| render_foreign_abi_value_type(*type_))
                .collect::<Vec<_>>()
                .join(", ");
            dumper.line(format_args!(
                "ABI compatibility ({compatibility_parameters}) -> {}",
                render_foreign_abi_result(foreign.abi_compatibility_signature().result()),
            ));
        });
    }

    fn dump_module(&mut self, module: &GenericLIRModule) {
        self.line("module");
        self.indented(|dumper| {
            for enumeration in module.enums() {
                let definition = dumper
                    .program
                    .enum_definition(*enumeration)
                    .expect("module enums belong to their generic LIR program");
                dumper.dump_enum_definition(definition);
            }
            for structure in module.structs() {
                let definition = dumper
                    .program
                    .struct_definition(*structure)
                    .expect("module structs belong to their generic LIR program");
                dumper.dump_struct_definition(definition);
            }
            for binding in module.bindings() {
                let binding = dumper
                    .program
                    .binding(*binding)
                    .expect("module bindings belong to their generic LIR program");
                dumper.dump_declaration(binding.outermost_content());
            }
        });
    }

    fn dump_declaration(&mut self, id: GenericLIRDeclarationID) {
        let declaration = self
            .program
            .declaration(id)
            .expect("declaration IDs belong to their generic LIR program");

        match declaration.kind() {
            GenericLIRDeclarationKind::Alias => {
                self.line(format_args!("alias {}", self.declaration_name(id)));
            }
            GenericLIRDeclarationKind::Enum(enumeration) => {
                let definition = self
                    .program
                    .enum_definition(enumeration)
                    .expect("enum declaration content resolves its definition");
                self.dump_enum_definition(definition);
            }
            GenericLIRDeclarationKind::Struct(structure) => {
                let definition = self
                    .program
                    .struct_definition(structure)
                    .expect("struct declaration content resolves its definition");
                self.dump_struct_definition(definition);
            }
            GenericLIRDeclarationKind::Function(function) => {
                let function = self
                    .program
                    .function(function)
                    .expect("function declaration content resolves its template");
                self.dump_function(function);
            }
            GenericLIRDeclarationKind::ForeignFunction(foreign) => {
                let foreign = self
                    .program
                    .foreign_function_declaration(foreign)
                    .expect("foreign declaration content resolves its metadata");
                self.dump_foreign_declaration(foreign);
            }
            GenericLIRDeclarationKind::Generic(generic) => {
                let generic = self
                    .program
                    .generic(generic)
                    .expect("generic declaration content resolves its wrapper");
                self.dump_generic(generic);
            }
            GenericLIRDeclarationKind::Protocol(protocol) => {
                let protocol = self
                    .program
                    .protocol_constructor(protocol)
                    .expect("protocol declaration content resolves its constructor");
                self.dump_protocol(protocol);
            }
            GenericLIRDeclarationKind::FunctionRequirement(requirement) => {
                let requirement = self
                    .program
                    .protocol_requirement(requirement)
                    .expect("requirement declaration content resolves its requirement");
                self.line(format_args!(
                    "requirement function {}",
                    self.declaration_name(requirement.declaration())
                ));
            }
            GenericLIRDeclarationKind::Implementation(implementation) => {
                let implementation = self
                    .program
                    .implementation(implementation)
                    .expect("implementation declaration content resolves its body");
                let heading = match implementation.kind() {
                    GenericLIRImplementationKind::Conformance => "implement conformance",
                    GenericLIRImplementationKind::Plain => "implement",
                };
                self.line(heading);
                self.indented(|dumper| {
                    for member in implementation.direct_members() {
                        dumper.dump_declaration(*member);
                    }
                });
            }
            GenericLIRDeclarationKind::BuiltinType(type_) => {
                self.line(format_args!("builtin type {}", builtin_type_name(type_)));
            }
            GenericLIRDeclarationKind::KernelIntrinsic(intrinsic) => {
                self.line(format_args!("kernel {}", kernel_intrinsic_name(intrinsic)));
            }
            GenericLIRDeclarationKind::FunctionParameter { ordinal, .. }
            | GenericLIRDeclarationKind::FunctionRequirementParameter { ordinal, .. } => {
                self.line(format_args!("parameter #{}", ordinal));
            }
            GenericLIRDeclarationKind::GenericParameter(binder) => {
                let binder = self
                    .program
                    .binder(binder)
                    .expect("generic-parameter content resolves its binder");
                self.line(format_args!("binder {}", self.render_binder(binder)));
            }
        }
    }

    /// Writes one nominal enum and its cases in flattened declaration order.
    fn dump_enum_definition(&mut self, definition: &crate::GenericLIREnumDefinition) {
        let name = self.declaration_name(definition.declaration());
        let declaration = self
            .program
            .declaration(definition.declaration())
            .expect("a dumped enum declaration belongs to its program");
        let is_generic_template = declaration.outer_content().is_some();
        if let Some(outer_id) = declaration.outer_content() {
            let outer = self
                .program
                .declaration(outer_id)
                .expect("a dumped generic enum's enclosing declaration resolves");
            let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
                panic!("a dumped generic enum is enclosed by a Generic declaration")
            };
            let generic = self
                .program
                .generic(generic_id)
                .expect("a dumped generic enum's telescope resolves");
            let binders = generic
                .binders()
                .iter()
                .map(|binder| {
                    self.render_binder(
                        self.program
                            .binder(*binder)
                            .expect("a dumped generic enum binder resolves"),
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            self.line(format_args!(
                "enum {name}<{binders}> [type: {}]",
                self.render_type(definition.type_()),
            ));
        } else {
            self.line(format_args!("enum {name}"));
        }
        self.indented(|dumper| {
            let has_payloads = definition
                .cases()
                .iter()
                .any(|case| !case.payload().is_empty());
            for case in definition.cases() {
                let payload = case
                    .payload()
                    .iter()
                    .map(|slot| {
                        let type_ = dumper.render_type(slot.declared_type());
                        slot.external_label()
                            .map_or(type_.to_owned(), |label| format!("{label}: {type_}"))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let payload = (!payload.is_empty()).then(|| format!("({payload})"));
                // A template inventory deliberately cannot claim that one case
                // is possible for every exact application. Make that
                // uncertainty visible even for payload-free templates, whose
                // lack of payload text would otherwise suppress the existing
                // direct-enum availability annotation.
                //
                let runtime = if is_generic_template {
                    Some(" [runtime: conservatively possible]")
                } else {
                    has_payloads.then(|| {
                        if definition.runtime_possible_cases().contains(&case.id()) {
                            " [runtime: possible]"
                        } else {
                            " [runtime: impossible]"
                        }
                    })
                };
                dumper.line(format_args!(
                    "case {}{}{}",
                    case.name(),
                    payload.as_deref().unwrap_or(""),
                    runtime.unwrap_or(""),
                ));
            }
        });
    }

    /// Writes one nominal definition and its logical fields in declaration order.
    ///
    fn dump_struct_definition(&mut self, definition: &GenericLIRStructDefinition) {
        self.line(format_args!(
            "struct {}",
            self.declaration_name(definition.declaration())
        ));
        self.indented(|dumper| {
            for field in definition.fields() {
                dumper.line(format_args!(
                    "{} {}: {}",
                    field.mutability().introducer_spelling(),
                    field.name(),
                    dumper.render_type(field.declared_type())
                ));
            }
        });
    }

    fn dump_generic(&mut self, generic: &GenericLIRGeneric) {
        let inner = self
            .program
            .declaration(generic.inner_declaration())
            .expect("a generic wrapper's inner declaration belongs to its program");

        // `This` is a representation-level binder, not written interface
        // syntax. Keep protocol declarations source-facing while still making
        // their hidden binder available whenever a term references it.
        if let GenericLIRDeclarationKind::Protocol(protocol) = inner.kind() {
            let protocol = self
                .program
                .protocol_constructor(protocol)
                .expect("generic protocol content resolves its constructor");
            self.dump_protocol_with_generic(protocol, generic);
            return;
        }

        let binders = generic
            .binders()
            .iter()
            .map(|id| {
                let binder = self
                    .program
                    .binder(*id)
                    .expect("generic binder IDs belong to their program");
                self.render_binder(binder)
            })
            .collect::<Vec<_>>()
            .join(", ");
        self.line(format_args!(
            "generic {}<{binders}>",
            self.declaration_name(generic.declaration())
        ));
        self.indented(|dumper| {
            dumper.dump_generic_requirements(generic);
            dumper.dump_declaration(generic.inner_declaration());
        });
    }

    fn dump_generic_requirements(&mut self, generic: &GenericLIRGeneric) {
        for (ordinal, requirement) in generic.requirements().iter().enumerate() {
            let requirement = self
                .program
                .conformance_requirement(*requirement)
                .expect("generic requirement IDs belong to their program");
            self.line(format_args!(
                "requirement #{ordinal}: {}",
                self.render_requirement_proposition(requirement.proposition())
            ));
        }
    }

    fn dump_protocol_with_generic(
        &mut self,
        protocol: &GenericLIRProtocolConstructor,
        generic: &GenericLIRGeneric,
    ) {
        let written_binders = generic
            .binders()
            .iter()
            .filter_map(|id| {
                let binder = self
                    .program
                    .binder(*id)
                    .expect("written protocol binders belong to their program");
                matches!(binder.presentation(), GenericLIRBinderPresentation::Written)
                    .then(|| self.render_binder(binder))
            })
            .collect::<Vec<_>>();
        let name = self.declaration_name(protocol.declaration());
        if written_binders.is_empty() {
            self.line(format_args!("interface {name}"));
        } else {
            self.line(format_args!(
                "interface {name}<{}>",
                written_binders.join(", ")
            ));
        }
        self.indented(|dumper| {
            dumper.dump_generic_requirements(generic);
            dumper.dump_protocol_requirements(protocol);
        });
    }

    fn dump_protocol(&mut self, protocol: &GenericLIRProtocolConstructor) {
        self.line(format_args!(
            "interface {}",
            self.declaration_name(protocol.declaration())
        ));
        self.indented(|dumper| dumper.dump_protocol_requirements(protocol));
    }

    fn dump_protocol_requirements(&mut self, protocol: &GenericLIRProtocolConstructor) {
        for requirement in protocol.requirements() {
            let requirement = self
                .program
                .protocol_requirement(*requirement)
                .expect("protocol requirement IDs belong to their program");
            self.line(format_args!(
                "requirement function {}",
                self.declaration_name(requirement.declaration())
            ));
        }
    }

    fn dump_function(&mut self, function: &GenericLIRFunction) {
        let parameters = function
            .parameters()
            .iter()
            .map(|parameter| {
                format!(
                    "{}{}: {}",
                    parameter.passing_mode().source_prefix(),
                    self.declaration_name(parameter.declaration()),
                    self.render_type(parameter.type_())
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let name = self.declaration_name(function.declaration());
        let result = self.render_type(function.return_type());
        let logical_result = if function.logical_result_type() != function.return_type() {
            format!(
                " [logical result: {}]",
                self.render_type(function.logical_result_type())
            )
        } else {
            String::new()
        };
        let effect = if function.effects().requires_unsafe_authorization() {
            "unsafe "
        } else {
            ""
        };
        if parameters.is_empty() {
            self.line(format_args!(
                "{effect}function {name} -> {result}{logical_result}"
            ));
        } else {
            self.line(format_args!(
                "{effect}function {name}({parameters}) -> {result}{logical_result}"
            ));
        }
        self.indented(|dumper| {
            for block in function.blocks() {
                let id = format_block_id(block.id());
                let parameters = block
                    .parameters()
                    .iter()
                    .map(|parameter| {
                        format!(
                            "{}: {}",
                            value_name(parameter.value()),
                            dumper.render_type(parameter.type_())
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let display_name = block
                    .display_name()
                    .map(|name| format!(" [display: {name}]"))
                    .unwrap_or_default();
                let entry = if block.id() == function.entry_block_id() {
                    " [entry]"
                } else {
                    ""
                };
                dumper.line(format_args!(
                    "block {id}({parameters}){entry}{display_name}"
                ));
                dumper.indented(|dumper| {
                    for instruction in block.instructions() {
                        dumper.dump_instruction(instruction);
                    }
                    dumper.dump_terminator(block.terminator());
                });
            }
        });
    }

    fn dump_instruction(&mut self, instruction: &GenericLIRInstruction) {
        let result = value_name(instruction.result());
        let result_type = self.render_type(instruction.result_type());
        match instruction.kind() {
            GenericLIRInstructionKind::UnitConstant => {
                self.line(format_args!("{result} = unit : {result_type}"));
            }
            GenericLIRInstructionKind::BooleanConstant(value) => {
                self.line(format_args!("{result} = boolean {value} : {result_type}"));
            }
            GenericLIRInstructionKind::IntegerConstant(value) => {
                self.line(format_args!("{result} = integer {value} : {result_type}"))
            }
            GenericLIRInstructionKind::StringLiteral(value) => {
                let bytes = value
                    .utf8_code_units()
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect::<Vec<_>>()
                    .join(" ");
                self.line(format_args!(
                    "{result} = string utf8 [{bytes}] count {} : {result_type}",
                    value.utf8_code_unit_count(),
                ));
            }
            GenericLIRInstructionKind::StringCodeUnitCount { operand } => {
                self.line(format_args!(
                    "{result} = string utf8 count {} : {result_type}",
                    value_name(*operand),
                ));
            }
            GenericLIRInstructionKind::StringCodeUnit {
                operand,
                index,
                bounds_evidence,
            } => {
                let bounds = match bounds_evidence {
                    crate::LIRStringBoundsEvidence::KnownInBounds { index } => {
                        format!("known({index})")
                    }
                    crate::LIRStringBoundsEvidence::RuntimeGuardRequired => "runtime".to_owned(),
                };
                self.line(format_args!(
                    "{result} = string utf8 code-unit {}, {} [bounds: {bounds}] : {result_type}",
                    value_name(*operand),
                    value_name(*index),
                ));
            }
            GenericLIRInstructionKind::ConstructTuple { elements } => {
                let elements = elements
                    .iter()
                    .map(|element| value_name(*element))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.line(format_args!("{result} = tuple({elements}) : {result_type}"));
            }
            GenericLIRInstructionKind::ConstructArray { elements } => {
                let elements = elements
                    .iter()
                    .map(|element| value_name(*element))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.line(format_args!("{result} = array({elements}) : {result_type}"));
            }
            GenericLIRInstructionKind::RepeatArray { element, count } => {
                let element = value_name(*element);
                let count = self.render_term(*count);
                self.line(format_args!(
                    "{result} = repeat array {element}; {count} : {result_type}"
                ));
            }
            GenericLIRInstructionKind::ArrayCount { array_type, .. } => {
                let array_type = self.render_type(*array_type);
                self.line(format_args!(
                    "{result} = array count {array_type} : {result_type}"
                ));
            }
            GenericLIRInstructionKind::CheckArrayIndex {
                index,
                index_span: _,
                array_type,
                normalized_index,
                bounds_evidence,
            } => {
                let array_type = self.render_type(*array_type);
                let normalized_index = normalized_index
                    .map(|index| self.render_term(index))
                    .unwrap_or_else(|| "runtime".to_owned());
                let bounds = match bounds_evidence {
                    crate::GenericLIRArrayBoundsEvidence::KnownInBounds => "known",
                    crate::GenericLIRArrayBoundsEvidence::RuntimeGuardRequired => "runtime",
                    crate::GenericLIRArrayBoundsEvidence::DeferredToSpecialization => "deferred",
                };
                self.line(format_args!(
                    "{result} = check array index {} for {array_type} [normalized: {normalized_index}, bounds: {bounds}] : {result_type}",
                    value_name(*index),
                ));
            }
            GenericLIRInstructionKind::CheckForeignByteRegionBounds {
                source,
                start,
                count,
                bounds_evidence,
            } => {
                let bounds = match bounds_evidence {
                    crate::GenericLIRForeignByteRegionBoundsEvidence::KnownInBounds {
                        start,
                        count,
                    } => format!("known({start}, {count})"),
                    crate::GenericLIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired => {
                        "runtime".to_owned()
                    }
                    crate::GenericLIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                        start,
                        count,
                    } => format!("deferred({start:?}, {count:?})"),
                };
                self.line(format_args!(
                    "{result} = check foreign byte region {:?} {} as {}[{} + {}] [{bounds}] : {result_type}",
                    source.kind(),
                    value_name(source.value()),
                    self.render_type(source.source_type()),
                    value_name(*start),
                    value_name(*count),
                ));
            }
            GenericLIRInstructionKind::SelectArrayElement {
                base,
                checked_index,
                array_type,
            } => {
                let array_type = self.render_type(*array_type);
                self.line(format_args!(
                    "{result} = select array {}[checked {}] as {array_type} : {result_type}",
                    value_name(*base),
                    value_name(*checked_index),
                ));
            }
            GenericLIRInstructionKind::UpdateArrayElements {
                array_type,
                base,
                updates,
            } => {
                let array_type = self.render_type(*array_type);
                let updates = updates
                    .iter()
                    .map(|update| {
                        format!(
                            "checked {} = {}",
                            value_name(update.checked_index()),
                            value_name(update.value()),
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                self.line(format_args!(
                    "{result} = update array {} in {array_type} with [{updates}] : {result_type}",
                    value_name(*base),
                ));
            }
            GenericLIRInstructionKind::ProjectTupleElement { base, ordinal } => {
                self.line(format_args!(
                    "{result} = project tuple[{ordinal}] from {} : {result_type}",
                    value_name(*base),
                ));
            }
            GenericLIRInstructionKind::UpdateTupleElement {
                base,
                ordinal,
                value,
            } => {
                self.line(format_args!(
                    "{result} = update tuple[{ordinal}] in {} with {} : {result_type}",
                    value_name(*base),
                    value_name(*value),
                ));
            }
            GenericLIRInstructionKind::ConstructStruct {
                structure,
                initializers,
            } => {
                let definition = self
                    .program
                    .struct_definition(*structure)
                    .expect("a construction's nominal identity belongs to its LIR program");
                let fields = initializers
                    .iter()
                    .map(|initializer| {
                        let field = definition
                            .fields()
                            .get(initializer.field().ordinal())
                            .filter(|field| field.id() == initializer.field())
                            .expect("validated construction fields resolve by exact identity");
                        format!("{}: {}", field.name(), value_name(initializer.value()))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                self.line(format_args!(
                    "{result} = construct {}({fields}) : {result_type}",
                    self.declaration_name(definition.declaration()),
                ));
            }
            GenericLIRInstructionKind::ConstructEnumCase { case, initializers } => {
                let definition = self
                    .program
                    .enum_definition(case.enumeration())
                    .expect("an enum construction's owner belongs to its LIR program");
                let case = definition
                    .case(*case)
                    .expect("a validated construction retains exact case identity");
                let payload = initializers
                    .iter()
                    .map(|initializer| {
                        let slot = case
                            .payload_slot(initializer.slot())
                            .expect("validated construction slots resolve by exact identity");
                        let label = slot
                            .external_label()
                            .map_or_else(String::new, |label| format!("{label}: "));
                        format!("{label}{}", value_name(initializer.value()))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let payload = (!payload.is_empty()).then(|| format!("({payload})"));
                self.line(format_args!(
                    "{result} = construct case {}.{}{} : {result_type}",
                    self.declaration_name(definition.declaration()),
                    case.name(),
                    payload.as_deref().unwrap_or(""),
                ));
            }
            GenericLIRInstructionKind::ProjectField { base, field } => {
                let definition = self
                    .program
                    .struct_definition(field.structure())
                    .expect("a projection's nominal owner belongs to its LIR program");
                let stored = definition
                    .field(*field)
                    .expect("a validated projection retains exact field identity");
                self.line(format_args!(
                    "{result} = project {}.{} from {} : {result_type}",
                    self.declaration_name(definition.declaration()),
                    stored.name(),
                    value_name(*base),
                ));
            }
            GenericLIRInstructionKind::UpdateField { base, field, value } => {
                let definition = self
                    .program
                    .struct_definition(field.structure())
                    .expect("an update's nominal owner belongs to its LIR program");
                let stored = definition
                    .field(*field)
                    .expect("a validated update retains exact field identity");
                self.line(format_args!(
                    "{result} = update {}.{} in {} with {} : {result_type}",
                    self.declaration_name(definition.declaration()),
                    stored.name(),
                    value_name(*base),
                    value_name(*value),
                ));
            }
            GenericLIRInstructionKind::MaterializeCompileTimeTerm { term } => {
                let term = self.render_term(*term);
                self.line(format_args!(
                    "{result} = materialize {term} : {result_type}"
                ));
            }
            GenericLIRInstructionKind::Call {
                callable,
                arguments,
                authorization,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| value_name(*argument))
                    .collect::<Vec<_>>()
                    .join(", ");
                let (callable, environment) = self.render_callable(*callable);
                let environment = environment
                    .map(|environment| format!(" [substitutions: {environment}]"))
                    .unwrap_or_default();
                let authorization = if authorization.is_explicit() {
                    "unsafe "
                } else {
                    ""
                };
                self.line(format_args!(
                    "{result} = {authorization}call {callable}({arguments}){environment} : {result_type}"
                ));
            }
            GenericLIRInstructionKind::ForeignCall {
                callable,
                arguments,
                authorization,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| match argument {
                        crate::GenericLIRForeignCallArgument::Value(value) => value_name(*value),
                        crate::GenericLIRForeignCallArgument::ByteRegion(region) => format!(
                            "region<{:?}>({}, {}, {}; checked {})",
                            region.kind(),
                            value_name(region.source().value()),
                            value_name(region.start()),
                            value_name(region.count()),
                            value_name(region.bounds_check()),
                        ),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                let (callable, environment) = self.render_callable(*callable);
                assert!(environment.is_none());
                let authorization = if authorization.is_explicit() {
                    "unsafe "
                } else {
                    ""
                };
                self.line(format_args!(
                    "{result} = {authorization}foreign call {callable}({arguments}) : {result_type}"
                ));
            }
        }
    }

    fn dump_terminator(&mut self, terminator: &GenericLIRTerminator) {
        match terminator.kind() {
            GenericLIRTerminatorKind::Return(value) => {
                self.line(format_args!("return {}", value_name(*value)));
            }
            GenericLIRTerminatorKind::Branch(destination) => {
                self.line(format_args!(
                    "branch {}",
                    self.format_destination(destination)
                ));
            }
            GenericLIRTerminatorKind::ConditionalBranch {
                condition,
                true_destination,
                false_destination,
            } => {
                self.line(format_args!(
                    "branch_if {} then {} else {}",
                    value_name(*condition),
                    self.format_destination(true_destination),
                    self.format_destination(false_destination)
                ));
            }
            GenericLIRTerminatorKind::SwitchEnum {
                scrutinee,
                case_groups,
            } => {
                self.line(format_args!("switch_enum {}", value_name(*scrutinee)));
                self.indented(|dumper| {
                    for group in case_groups {
                        let cases = group
                            .cases()
                            .iter()
                            .map(|case| {
                                let definition = dumper
                                    .program
                                    .enum_definition(case.enumeration())
                                    .expect("a rendered switch case retains its enum definition");
                                let case = definition
                                    .case(*case)
                                    .expect("a rendered switch case resolves exactly");
                                format!(
                                    "{}.{}",
                                    dumper.declaration_name(definition.declaration()),
                                    case.name()
                                )
                            })
                            .collect::<Vec<_>>()
                            .join(" | ");
                        dumper.line(format_args!(
                            "case {cases} -> {}",
                            dumper.format_destination(group.destination())
                        ));
                    }
                });
            }
            GenericLIRTerminatorKind::Unreachable { source } => {
                self.line(format_args!("unreachable {}", value_name(*source)));
            }
            GenericLIRTerminatorKind::Trap => self.line("trap"),
        }
    }

    /// Renders one edge without erasing whether its values preexist the edge.
    fn format_destination(&self, destination: &crate::GenericLIRBranchDestination) -> String {
        let incoming = destination
            .incoming()
            .iter()
            .map(|incoming| match incoming {
                GenericLIRIncomingOperand::Value(value) => value_name(*value),
                GenericLIRIncomingOperand::Payload(slot) => {
                    let definition = self
                        .program
                        .enum_definition(slot.case().enumeration())
                        .expect("a rendered payload slot retains its enum definition");
                    let case = definition
                        .case(slot.case())
                        .expect("a rendered payload slot retains its exact enum case");
                    format!(
                        "payload {}.{}[{}]",
                        self.declaration_name(definition.declaration()),
                        case.name(),
                        slot.ordinal()
                    )
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!("{}({incoming})", format_block_id(destination.target()))
    }

    fn render_binder(&self, binder: &GenericLIRBinder) -> String {
        format!(
            "{}: {}",
            self.binder_name(binder),
            self.render_type(binder.parameter_type())
        )
    }

    fn binder_name(&self, binder: &GenericLIRBinder) -> String {
        let declaration = self
            .program
            .declaration(binder.declaration())
            .expect("a binder's declaration belongs to its program");
        if let Some(name) = self.binding_text(declaration.binding()) {
            return name.to_owned();
        }

        match binder.presentation() {
            GenericLIRBinderPresentation::Written => format!("binder#{}", binder.id().index()),
            GenericLIRBinderPresentation::InterfaceThis => "This".to_owned(),
            GenericLIRBinderPresentation::OpaqueFunctionParameter { parameter_ordinal } => {
                format!("some#{}", parameter_ordinal)
            }
        }
    }

    fn render_type(&self, type_: GenericLIRType) -> String {
        self.render_term(type_.term())
    }

    fn render_term(&self, id: GenericLIRCompileTimeTermID) -> String {
        let term = self
            .program
            .term(id)
            .expect("compile-time term IDs belong to their generic LIR program");
        match term.kind() {
            GenericLIRCompileTimeTermKind::Concrete(value) => self.render_concrete_value(value),
            GenericLIRCompileTimeTermKind::Binder(reference) => {
                let binder = self
                    .program
                    .binder(reference.binder())
                    .expect("binder terms resolve their binder in the same program");
                self.render_under_environment(self.binder_name(binder), reference.environment())
            }
            GenericLIRCompileTimeTermKind::TupleType { elements } => {
                let elements = elements
                    .iter()
                    .map(|element| self.render_type(*element))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("Tuple<{elements}>")
            }
            GenericLIRCompileTimeTermKind::ArrayType { count, element } => {
                format!(
                    "Array<{}, {}>",
                    self.render_term(*count),
                    self.render_type(*element),
                )
            }
            GenericLIRCompileTimeTermKind::TargetPointerType {
                constructor,
                pointee,
            } => {
                let constructor = self
                    .program
                    .target_pointer_constructor_declaration(*constructor)
                    .expect("target pointer terms resolve authenticated constructor metadata");
                format!(
                    "{}<{}>",
                    constructor.kind().qualified_name(),
                    self.render_type(*pointee),
                )
            }
            GenericLIRCompileTimeTermKind::IntrinsicApplication {
                intrinsic: GenericLIRCompileTimeIntrinsic::AddInteger,
                arguments,
            } => {
                let [left, right] = arguments.as_slice() else {
                    return format!("add#{}", id.index());
                };
                format!("{} + {}", self.render_term(*left), self.render_term(*right))
            }
            GenericLIRCompileTimeTermKind::FunctionType {
                parameters,
                effects,
                result_type,
            } => {
                let parameters = parameters
                    .iter()
                    .map(|parameter| {
                        let type_ = self.render_type(parameter.type_());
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
                    self.render_type(*result_type)
                )
            }
            GenericLIRCompileTimeTermKind::Specialization {
                declaration,
                arguments,
            } => {
                let environment = declaration.environment();
                let arguments = arguments
                    .iter()
                    .map(|argument| self.render_term(*argument))
                    .collect::<Vec<_>>();
                let declaration = self.declaration_name(declaration.declaration());
                let specialization = if arguments.is_empty() {
                    declaration
                } else {
                    format!("{declaration}<{}>", arguments.join(", "))
                };
                self.render_under_environment(specialization, environment)
            }
        }
    }

    fn render_concrete_value(&self, value: &GenericLIRConcreteValue) -> String {
        match value {
            GenericLIRConcreteValue::SignedInteger { value, .. } => value.to_string(),
            GenericLIRConcreteValue::BuiltinType(type_) => builtin_type_name(*type_).to_owned(),
            GenericLIRConcreteValue::CoreScalarType(crate::GenericLIRCoreScalar::Byte) => {
                "Core.Byte".to_owned()
            }
            GenericLIRConcreteValue::CoreStringType => "Core.String".to_owned(),
            GenericLIRConcreteValue::TargetCarrierType(carrier) => {
                carrier.qualified_name().to_owned()
            }
            GenericLIRConcreteValue::NominalStructType(structure) => self
                .program
                .struct_definition(*structure)
                .map(|definition| self.declaration_name(definition.declaration()))
                .unwrap_or_else(|| format!("struct#{}", structure.index())),
            GenericLIRConcreteValue::NominalEnumType(enumeration) => self
                .program
                .enum_definition(*enumeration)
                .map(|definition| self.declaration_name(definition.declaration()))
                .unwrap_or_else(|| format!("enum#{}", enumeration.index())),
            GenericLIRConcreteValue::Universe(level) => format!("Universe({level})"),
            GenericLIRConcreteValue::ProtocolConstructor(constructor) => self
                .program
                .protocol_constructor(*constructor)
                .map(|constructor| self.declaration_name(constructor.declaration()))
                .unwrap_or_else(|| format!("protocol#{}", constructor.index())),
            GenericLIRConcreteValue::ProtocolProposition(proposition) => {
                self.render_proposition(*proposition)
            }
            GenericLIRConcreteValue::ConformanceWitness(witness) => {
                self.render_concrete_witness(*witness)
            }
        }
    }

    fn render_requirement_proposition(&self, id: GenericLIRProtocolPropositionID) -> String {
        let proposition = self
            .program
            .protocol_proposition(id)
            .expect("generic requirements resolve their proposition in the same program");
        let constructor = self
            .program
            .protocol_constructor(proposition.constructor())
            .expect("protocol propositions resolve their constructor");
        let constructor_name = self.declaration_name(constructor.declaration());
        let Some((subject, parameters)) = proposition.arguments().split_first() else {
            return constructor_name;
        };
        let subject = self.render_term(*subject);
        if parameters.is_empty() {
            format!("{subject}: {constructor_name}")
        } else {
            let parameters = parameters
                .iter()
                .map(|parameter| self.render_term(*parameter))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{subject}: {constructor_name}<{parameters}>")
        }
    }

    fn render_proposition(&self, id: GenericLIRProtocolPropositionID) -> String {
        let proposition = self
            .program
            .protocol_proposition(id)
            .expect("conformance propositions belong to their generic LIR program");
        let constructor = self
            .program
            .protocol_constructor(proposition.constructor())
            .expect("conformance propositions resolve their constructor");
        let constructor = self.declaration_name(constructor.declaration());
        let arguments = proposition
            .arguments()
            .iter()
            .map(|argument| self.render_term(*argument))
            .collect::<Vec<_>>();
        let Some((subject, parameters)) = arguments.split_first() else {
            return constructor;
        };
        if parameters.is_empty() {
            format!("{constructor} for {subject}")
        } else {
            format!("{constructor}<{}> for {subject}", parameters.join(", "))
        }
    }

    fn render_callable(&self, callable: GenericLIRCallableReference) -> (String, Option<String>) {
        match callable {
            GenericLIRCallableReference::Function(function) => {
                self.render_function_reference(function)
            }
            GenericLIRCallableReference::ForeignFunction(foreign) => {
                let foreign = self
                    .program
                    .foreign_function_declaration(foreign)
                    .expect("foreign callable references resolve in the same program");
                (
                    format!("foreign {}", self.declaration_name(foreign.declaration())),
                    None,
                )
            }
            GenericLIRCallableReference::CompilerOperation(operation) => {
                let operation = self
                    .program
                    .compiler_operation_declaration(operation)
                    .expect("compiler callable references resolve in the same program");
                (
                    format!("compiler operation {}", operation.kind().qualified_name()),
                    None,
                )
            }
            GenericLIRCallableReference::KernelIntrinsic(intrinsic) => {
                (kernel_intrinsic_name(intrinsic).to_owned(), None)
            }
        }
    }

    fn render_function_reference(
        &self,
        reference: GenericLIRFunctionReference,
    ) -> (String, Option<String>) {
        let function = self
            .program
            .function(reference.template())
            .expect("callable references resolve their template in the same program");
        let name = self.declaration_name(function.declaration());
        (name, self.render_environment(reference.environment()))
    }

    /// Renders one persistent environment from its outermost frame inward.
    ///
    /// Frame boundaries and generic identities are semantically relevant: the
    /// same flattened argument vector beneath different wrappers does not name
    /// the same specialization. Evidence stays attached to the frame whose
    /// requirement telescope it satisfies for the same reason.
    fn render_environment(
        &self,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Option<String> {
        let mut frames = Vec::new();
        let mut visited = HashSet::new();
        let mut cursor = environment;

        loop {
            if !visited.insert(cursor) {
                return Some(format!("cyclic-environment#{}", cursor.index()));
            }
            let Some(environment) = self.program.environment(cursor) else {
                return Some(format!("foreign-environment#{}", cursor.index()));
            };
            match environment.kind() {
                GenericLIRSubstitutionEnvironmentKind::Empty => break,
                GenericLIRSubstitutionEnvironmentKind::Frame {
                    parent,
                    generic,
                    arguments,
                    evidence,
                } => {
                    frames.push((*parent, *generic, arguments.as_slice(), evidence.as_slice()));
                    cursor = *parent;
                }
            }
        }

        frames.reverse();
        if frames.is_empty() {
            return None;
        }

        Some(
            frames
                .into_iter()
                .map(|(parent, generic, arguments, evidence)| {
                    self.render_environment_frame(parent, generic, arguments, evidence)
                })
                .collect::<Vec<_>>()
                .join(" -> "),
        )
    }

    fn render_environment_frame(
        &self,
        parent: GenericLIRSubstitutionEnvironmentID,
        generic: GenericLIRGenericReference,
        arguments: &[GenericLIRCompileTimeTermID],
        evidence: &[GenericLIREvidence],
    ) -> String {
        let name = self
            .program
            .generic(generic.generic())
            .map(|generic| self.declaration_name(generic.declaration()))
            .unwrap_or_else(|| format!("generic#{}", generic.generic().index()));
        let selection = if generic.environment() == parent {
            String::new()
        } else {
            // A well-formed frame selects its generic under its parent. Keep a
            // deterministic local identity visible if malformed input reaches
            // the debug boundary instead of silently printing it as valid.
            format!("@environment#{}", generic.environment().index())
        };
        let arguments = arguments
            .iter()
            .map(|argument| self.render_term(*argument))
            .collect::<Vec<_>>();
        let application = if arguments.is_empty() {
            format!("frame {name}{selection}")
        } else {
            format!("frame {name}{selection}<{}>", arguments.join(", "))
        };
        if evidence.is_empty() {
            application
        } else {
            let evidence = evidence
                .iter()
                .map(|evidence| self.render_evidence(*evidence))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{application} {{evidence: {evidence}}}")
        }
    }

    fn render_under_environment(
        &self,
        subject: String,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> String {
        self.render_environment(environment)
            .map(|environment| format!("{subject}@{{{environment}}}"))
            .unwrap_or(subject)
    }

    fn render_evidence(&self, evidence: GenericLIREvidence) -> String {
        match evidence {
            GenericLIREvidence::Concrete(witness) => self.render_concrete_witness(witness),
            GenericLIREvidence::Abstract(reference) => {
                let Some(requirement) = self
                    .program
                    .conformance_requirement(reference.requirement())
                else {
                    return self.render_under_environment(
                        format!("abstract requirement#{}", reference.requirement().index()),
                        reference.environment(),
                    );
                };
                let Some(generic) = self.program.generic(requirement.generic()) else {
                    return self.render_under_environment(
                        format!("abstract requirement#{}", reference.requirement().index()),
                        reference.environment(),
                    );
                };
                let ordinal = generic
                    .requirements()
                    .iter()
                    .position(|candidate| *candidate == reference.requirement())
                    .unwrap_or(reference.requirement().index());
                self.render_under_environment(
                    format!(
                        "abstract {}.requirement#{ordinal}",
                        self.declaration_name(generic.declaration())
                    ),
                    reference.environment(),
                )
            }
        }
    }

    fn render_concrete_witness(&self, id: crate::GenericLIRConformanceWitnessID) -> String {
        let Some(witness) = self.program.conformance_witness(id) else {
            return format!("concrete witness#{}", id.index());
        };
        let proposition = self.render_proposition(witness.proposition());
        let implementation = self.render_implementation_reference(witness.implementation());
        let requirements = witness
            .requirements()
            .iter()
            .map(|mapping| {
                format!(
                    "{} -> {}",
                    self.render_declaration_reference(mapping.requirement()),
                    self.render_requirement_implementation(mapping.implementation())
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "concrete witness#{} {{proposition: {proposition}; implementation: {implementation}; requirements: [{requirements}]}}",
            id.index()
        )
    }

    fn render_declaration_reference(&self, reference: GenericLIRDeclarationReference) -> String {
        self.render_under_environment(
            self.declaration_name(reference.declaration()),
            reference.environment(),
        )
    }

    fn render_implementation_reference(
        &self,
        reference: GenericLIRImplementationReference,
    ) -> String {
        let kind = self
            .program
            .implementation(reference.implementation())
            .map(|implementation| match implementation.kind() {
                GenericLIRImplementationKind::Plain => "implementation",
                GenericLIRImplementationKind::Conformance => "conformance",
            })
            .unwrap_or("implementation");
        self.render_under_environment(
            format!("{kind}#{}", reference.implementation().index()),
            reference.environment(),
        )
    }

    fn render_requirement_implementation(
        &self,
        implementation: GenericLIRRequirementImplementationReference,
    ) -> String {
        match implementation {
            GenericLIRRequirementImplementationReference::Function(reference) => {
                let name = self
                    .program
                    .function(reference.template())
                    .map(|function| self.declaration_name(function.declaration()))
                    .unwrap_or_else(|| format!("function#{}", reference.template().index()));
                self.render_under_environment(name, reference.environment())
            }
            GenericLIRRequirementImplementationReference::Generic(reference) => {
                let name = self
                    .program
                    .generic(reference.generic())
                    .map(|generic| self.declaration_name(generic.declaration()))
                    .unwrap_or_else(|| format!("generic#{}", reference.generic().index()));
                self.render_under_environment(name, reference.environment())
            }
            GenericLIRRequirementImplementationReference::ForeignFunction(foreign) => {
                let foreign = self
                    .program
                    .foreign_function_declaration(foreign)
                    .expect("foreign witness targets resolve in the same program");
                format!("foreign {}", self.declaration_name(foreign.declaration()))
            }
            GenericLIRRequirementImplementationReference::CompilerOperation(operation) => {
                let operation = self
                    .program
                    .compiler_operation_declaration(operation)
                    .expect("compiler-operation witness targets resolve in the same program");
                format!("compiler operation {}", operation.kind().qualified_name())
            }
            GenericLIRRequirementImplementationReference::KernelIntrinsic(intrinsic) => {
                kernel_intrinsic_name(intrinsic).to_owned()
            }
        }
    }

    fn declaration_name(&self, id: GenericLIRDeclarationID) -> String {
        let Some(declaration) = self.program.declaration(id) else {
            return format!("declaration#{}", id.index());
        };
        if let Some(name) = self.binding_text(declaration.binding()) {
            return name.to_owned();
        }
        self.anonymous_binding_name(declaration.binding())
    }

    fn binding_text(&self, id: GenericLIRBindingID) -> Option<&str> {
        self.program.binding(id)?.name().text()
    }

    fn anonymous_binding_name(&self, id: GenericLIRBindingID) -> String {
        let Some(binding) = self.program.binding(id) else {
            return format!("binding#{}", id.index());
        };
        match binding.origin() {
            GenericLIRBindingOrigin::Synthesized { role, .. } => match role {
                GenericLIRSynthesizedBindingRole::InterfaceThisParameter => "This".to_owned(),
                GenericLIRSynthesizedBindingRole::ArgumentPositionSomeTypeParameter {
                    parameter_ordinal,
                } => format!("some#{}", parameter_ordinal),
            },
            GenericLIRBindingOrigin::PrimarySource { .. }
            | GenericLIRBindingOrigin::Prelude { .. }
            | GenericLIRBindingOrigin::Environment { .. }
            | GenericLIRBindingOrigin::Kernel { .. } => {
                format!("binding#{}", id.index())
            }
        }
    }

    fn indented(&mut self, write_nested: impl FnOnce(&mut Self)) {
        self.indent += 1;
        write_nested(self);
        self.indent -= 1;
    }

    fn line(&mut self, line: impl fmt::Display) {
        for _ in 0..self.indent {
            self.output.push_str("  ");
        }
        writeln!(&mut self.output, "{line}").expect("writing to a string should not fail");
    }
}

fn builtin_type_name(type_: GenericLIRBuiltinType) -> &'static str {
    match type_ {
        GenericLIRBuiltinType::Bool => "Bool",
        GenericLIRBuiltinType::Int => "Int",
        GenericLIRBuiltinType::Int32 => "Int32",
        GenericLIRBuiltinType::Protocol => "Protocol",
        GenericLIRBuiltinType::Type => "Type",
        GenericLIRBuiltinType::Unit => "Unit",
    }
}

/// Returns one stable reader-facing ABI type spelling for debug presentation.
fn render_foreign_abi_value_type(type_: LIRForeignABIValueType) -> String {
    match type_ {
        LIRForeignABIValueType::Integer(layout) => {
            let signedness = match layout.signedness() {
                IntegerSignedness::Signed => "signed",
                IntegerSignedness::Unsigned => "unsigned",
            };
            format!(
                "{signedness} {}-bit integer, {}-byte alignment",
                layout.bit_width(),
                layout.alignment_in_bytes(),
            )
        }
        LIRForeignABIValueType::Pointer(layout) => format!(
            "{}-bit pointer, {}-byte alignment",
            layout.bit_width(),
            layout.alignment_in_bytes(),
        ),
    }
}

/// Returns one stable reader-facing ABI result spelling for debug presentation.
fn render_foreign_abi_result(result: LIRForeignABIResult) -> String {
    match result {
        LIRForeignABIResult::Void => "void".to_owned(),
        LIRForeignABIResult::Direct(type_) => render_foreign_abi_value_type(type_),
    }
}

/// Renders scalar proof objects beside the callable contract they authorize.
///
/// Generic LIR, specialization plans, and type-specialized LIR use the same
/// domains and outcome evidence. Show each domain with its available layout
/// and identify the exact nominal constructors used by checked conversions.
pub(crate) fn format_scalar_evidence(
    range: Option<GenericLIRScalarBoundaryRangeEvidence>,
    outcome: Option<GenericLIRScalarBoundaryOutcomeEvidence>,
) -> String {
    match (range, outcome) {
        (None, None) => String::new(),
        (Some(range), None) => format!(
            " [range: {} -> {}, outcome: total]",
            format_scalar_domain(range.source()),
            format_scalar_domain(range.destination()),
        ),
        (Some(range), Some(outcome)) => format!(
            " [range: {} -> {}, outcome: checked(Result enum<{}> \
             Success case<{}>.payload<{}> Failure case<{}>.payload<{}>; \
             IntegerConversionError enum<{}> BelowMinimum case<{}> AboveMaximum case<{}>)]",
            format_scalar_domain(range.source()),
            format_scalar_domain(range.destination()),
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

/// Preserves the concrete layout spelling and names missing layout evidence.
fn format_scalar_domain(domain: GenericLIRScalarIntegerDomain) -> String {
    match domain {
        GenericLIRScalarIntegerDomain::LaceInt(Some(layout)) => format!(
            "LaceInt(LaceIntegerLayout {{ bit_width: {}, alignment_in_bytes: {} }})",
            layout.bit_width(),
            layout.alignment_in_bytes(),
        ),
        GenericLIRScalarIntegerDomain::LaceInt(None) => "LaceInt(layout unavailable)".to_owned(),
        _ => format!("{domain:?}"),
    }
}

fn kernel_intrinsic_name(intrinsic: GenericLIRKernelIntrinsic) -> &'static str {
    intrinsic.stable_code()
}

fn value_name(value: GenericLIRValueID) -> String {
    format!("%{}", value.index())
}

fn format_block_id(block: crate::GenericLIRBlockID) -> String {
    format!("block<{}>", block.index())
}

#[cfg(test)]
mod tests {
    use super::{format_scalar_domain, GenericLIRScalarIntegerDomain};

    #[test]
    fn scalar_domain_names_an_unavailable_lace_int_layout() {
        assert_eq!(
            format_scalar_domain(GenericLIRScalarIntegerDomain::LaceInt(None)),
            "LaceInt(layout unavailable)"
        );
    }
}
