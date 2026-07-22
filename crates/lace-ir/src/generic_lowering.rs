//! Checked-program to generic-LIR identity translation.
//!
//! # Problem
//!
//! Checked HIR still names declarations, types, specialization frames, and
//! witnesses in semantic arenas. A backend-independent IR cannot borrow those
//! arenas or reconstruct their decisions later: doing so would make lowering
//! repeat lookup, inference, overload resolution, or conformance search. The
//! translation must instead copy the complete reachable meaning into one new
//! owner while preserving the distinction between declaration templates and
//! references to those templates under substitutions.
//!
//! Two properties make this more than a tree walk. Calls may reach later,
//! recursive, prelude, and implementation-owned functions, so identities must
//! exist before bodies use them. Lowering one signature or witness may also
//! discover declarations absent from executable HIR. Finally, dependent generic
//! arguments must be typed left-to-right under earlier substitutions, and equal
//! normalized terms, frames, propositions, and witnesses must share identity.
//!
//! # Approach
//!
//! [`lower_checked_program`] first preflights function signatures and every
//! nominal struct against the semantic runtime-readiness closure. This check
//! keeps valid but unsupported source constructs out of the implementation
//! lowerer while preserving exact source provenance. Runtime-ready structs then enter a two-phase
//! translation: every nominal identity is reserved before any checked field
//! type is lowered, and complete definitions are populated afterward.
//!
//! Once preflight succeeds, [`Lowerer::lower`] makes graph dependencies
//! explicit as an atomic sequence:
//!
//! 1. reserve presentation roots and all compiler-inventoried implementations;
//! 2. discover the transitive executable-reference closure before linkage is
//!    assigned;
//! 3. populate declaration-shaped arenas to a fixed point;
//! 4. lower each function body once under its retained generic environment;
//! 5. populate any structure discovered while lowering bodies; and
//! 6. publish the completed graph through generic-LIR validation.
//!
//! Reservation and population are separate operations. Every `ensure_*`
//! routine allocates an owner-qualified identity and records its semantic key;
//! `populate_*` routines later fill the corresponding slot. Compile-time terms
//! and evidence use structural interning instead because their equality, rather
//! than source order, defines specialization identity. The validation performed
//! by [`GenericLIRProgram`] is the final construction
//! boundary: an incomplete or internally inconsistent graph never escapes.
//!

use std::collections::{HashMap, HashSet};

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_sema::{
    BuiltinType, CallableEffects, CheckedModuleProvenance, CheckedProgram, CheckedTypeTerm,
    CompileTimeIntrinsic, CompileTimeNormalForm, ConcreteValue, ConformanceEvidence,
    ConformanceWitnessID, DeclBindingID, DeclContentID, DeclContentKind, DeclName, DeclOrigin,
    DeclRef, FieldID, GenericConformanceRequirement, GenericParameterSignature, HIRBindingPattern,
    HIRBlock, HIRDeclaration, HIRExpression, HIRFunction, HIRFunctionCompletion, HIRPlace,
    HIRStatement, ImplementationKind, KernelIntrinsic, NeutralCompileTimeTerm,
    NormalizationEnvironment, ProtocolConstructorID, ProtocolPropositionID, ProtocolSignature,
    SemanticFact, SemanticQuery, StoredFieldMutability, StructDefinition, StructID,
    StructRuntimeReadiness, StructSignature, SubstitutionEnvironment, SubstitutionEnvironmentID,
    SynthesizedDeclRole, TargetCarrier, TypeConvertibilityWitness, TypeData, TypeID,
};
use lace_source::Span;

use crate::generic_cfg_builder::GenericLIRFunctionBuilder;
use crate::*;

mod function_cfg;

use function_cfg::CheckedFunctionCFGLowerer;

/// Rehomes semantic effect evidence without retaining semantic-store identity.
fn lower_callable_effects(effects: CallableEffects) -> LIRCallableEffects {
    if effects.requires_unsafe_authorization() {
        LIRCallableEffects::UNSAFE
    } else {
        LIRCallableEffects::SAFE
    }
}

/// Preserves a complete checked program without choosing concrete instances.
///
/// A successful result owns the complete generic-LIR graph. A failure reports
/// valid checked source whose runtime meaning is outside the current LIR
/// vocabulary; it never publishes a partial program. Malformed checked state
/// or an internally inconsistent generic-LIR graph remains a compiler invariant
/// violation rather than a source diagnostic.
///
pub fn lower_checked_program(
    program: &CheckedProgram,
) -> Result<GenericLIRProgram, GenericLIRLoweringError> {
    let diagnostics = generic_lir_readiness_diagnostics(program);
    if !diagnostics.is_empty() {
        return Err(GenericLIRLoweringError { diagnostics });
    }

    Ok(Lowerer::new(program).lower())
}

/// Returns diagnostics for checked runtime types that generic LIR cannot preserve.
///
/// Direct target-owned signatures and executable target values are checked
/// across module-presented functions and the separate implementation-member
/// inventory. This is intentionally a use-site walk: importing target metadata
/// or defining an unused target-type alias does not block an otherwise ordinary
/// executable. Reachable literals, calls, storage, and pointer specializations
/// stop at the narrow source fact whose representation is still missing.
///
/// Semantic struct readiness is transitive: several enclosing structs may
/// report the same unsupported terminal field. The terminal
/// [`lace_sema::FieldID`] is the source fact that needs a remedy, so
/// deduplicating that identity produces one diagnostic without discarding its
/// exact annotation or checked type.
///
fn generic_lir_readiness_diagnostics(program: &CheckedProgram) -> Vec<Diagnostic> {
    let mut diagnosed_terminal_fields = HashSet::new();
    let mut diagnostics = Vec::new();

    // Merely activating or importing a compiler environment publishes metadata,
    // not runtime values. Module HIR covers module-, prelude-, and environment-
    // owned executable signatures; the following dedicated pass covers members
    // kept only in the implementation inventory. Carrier declarations themselves
    // deliberately remain outside both walks.
    for module in program.module_inventory().iter() {
        let Some(hir) = module.hir() else {
            continue;
        };
        for declaration in hir.declarations() {
            diagnose_unsupported_target_types_in_declaration(
                program,
                declaration,
                &mut diagnostics,
            );
        }
    }
    diagnose_unsupported_implementation_member_target_types(program, &mut diagnostics);

    for definition in program.structs().definitions() {
        let readiness = program
            .struct_runtime_readiness(definition.id())
            .expect("every checked struct must retain runtime-readiness evidence");

        match readiness {
            StructRuntimeReadiness::Ready => {}
            StructRuntimeReadiness::Unsupported(gap) => {
                assert_eq!(
                    gap.root(),
                    definition.id(),
                    "struct runtime readiness must retain the queried root identity"
                );
                let terminal_field = *gap
                    .field_path()
                    .last()
                    .expect("an unsupported struct runtime path must end at one field");
                if !diagnosed_terminal_fields.insert(terminal_field) {
                    continue;
                }

                let field = program
                    .structs()
                    .field(terminal_field)
                    .expect("a runtime-readiness path must name a checked stored field");
                let unsupported_type =
                    format_diagnostic_display(&program.types().display(gap.unsupported_type()));
                if matches!(
                    program.types().data(gap.unsupported_type().type_id()),
                    Some(TypeData::TargetCarrier(_))
                ) {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        "generic LIR cannot represent target-carrier runtime values yet",
                        Label::new(
                            field.annotation_span(),
                            format!(
                                "stored field type `{unsupported_type}` requires target-carrier lowering"
                            ),
                        ),
                    ));
                } else if matches!(
                    program.types().data(gap.unsupported_type().type_id()),
                    Some(TypeData::TargetPointer(_))
                ) {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        "generic LIR cannot represent target-pointer runtime values yet",
                        Label::new(
                            field.annotation_span(),
                            format!(
                                "stored field type `{unsupported_type}` requires target-pointer lowering"
                            ),
                        ),
                    ));
                } else {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        "generic LIR cannot represent a struct field's runtime type",
                        Label::new(
                            field.annotation_span(),
                            format!(
                                "field type `{unsupported_type}` is outside the current generic-LIR runtime vocabulary"
                            ),
                        ),
                    )
                    .with_note(
                        "semantic checking accepted this type; this is a compiler capability limitation",
                    ));
                }
            }
            StructRuntimeReadiness::Poisoned => {
                unreachable!(
                    "successful semantic output retained poisoned runtime readiness for struct `{}`",
                    definition.name()
                );
            }
        }
    }

    diagnostics
}

/// Checks executable members omitted from kind-local module HIR presentation.
///
/// Implementation members retain checked function bodies in the semantic
/// database and enter generic LIR through the program-wide implementation
/// inventory. They therefore require the same signature gate as functions
/// presented directly by an [`lace_sema::HIRModule`].
fn diagnose_unsupported_implementation_member_target_types(
    program: &CheckedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for implementation_binding in program.declarations().implementation_bindings() {
        let implementation_binding = program
            .declarations()
            .binding(*implementation_binding)
            .expect("an implementation inventory entry retains its binding");
        let implementation_content =
            concrete_content_under_generic(program, implementation_binding.outermost_content());
        let DeclContentKind::Implementation(implementation) = program
            .declarations()
            .content(implementation_content)
            .expect("an implementation binding retains its concrete content")
            .kind()
        else {
            unreachable!("the implementation inventory contains implementation bindings")
        };

        for member_binding in implementation.direct_members() {
            let member_binding = program
                .declarations()
                .binding(*member_binding)
                .expect("a direct implementation member retains its binding");
            let member_content =
                concrete_content_under_generic(program, member_binding.outermost_content());
            if !matches!(
                program
                    .declarations()
                    .content(member_content)
                    .expect("a direct implementation member retains its content")
                    .kind(),
                DeclContentKind::Function(_)
            ) {
                continue;
            }
            let function = program
                .function_definition(member_content)
                .expect("a checked implementation function retains its body fact");
            diagnose_unsupported_target_types_in_function(program, function, diagnostics);
        }
    }
}

/// Removes the optional generic wrapper from one indexed declaration.
fn concrete_content_under_generic(
    program: &CheckedProgram,
    content: DeclContentID,
) -> DeclContentID {
    match program
        .declarations()
        .content(content)
        .expect("an indexed binding retains its outermost content")
        .kind()
    {
        DeclContentKind::Generic(generic) => generic.inner_content(),
        _ => content,
    }
}

/// Diagnoses target-owned types where one executable declaration needs them.
fn diagnose_unsupported_target_types_in_declaration(
    program: &CheckedProgram,
    declaration: &HIRDeclaration,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let function = match declaration {
        HIRDeclaration::Function(function) => function,
        HIRDeclaration::Generic(generic) => {
            return diagnose_unsupported_target_types_in_declaration(
                program,
                generic.inner_declaration(),
                diagnostics,
            );
        }
    };

    diagnose_unsupported_target_types_in_function(program, function, diagnostics);
}

/// Diagnoses target-owned values in one parametrically checked function.
///
/// Pointer type arguments are also rejected when they occur in an executable
/// call's retained substitution environment. Alias facts and target-module
/// declarations are absent from this walk, which is what keeps metadata-only
/// pointer use independent from the current generic-LIR capability boundary.
fn diagnose_unsupported_target_types_in_function(
    program: &CheckedProgram,
    function: &HIRFunction,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for parameter in function.parameters() {
        if matches!(
            program.types().data(parameter.checked_type().type_id()),
            Some(TypeData::TargetCarrier(_))
        ) {
            let type_name =
                format_diagnostic_display(&program.types().display(parameter.checked_type()));
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                "generic LIR cannot represent target-carrier runtime values yet",
                Label::new(
                    parameter.span(),
                    format!(
                        "runtime parameter type `{type_name}` requires target-carrier lowering"
                    ),
                ),
            ));
        } else if type_contains_target_pointer(program, parameter.checked_type()) {
            let type_name =
                format_diagnostic_display(&program.types().display(parameter.checked_type()));
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                "generic LIR cannot represent target-pointer runtime values yet",
                Label::new(
                    parameter.span(),
                    format!(
                        "runtime parameter type `{type_name}` requires target-pointer lowering"
                    ),
                ),
            ));
        }
    }

    if matches!(
        program.types().data(function.return_type().type_id()),
        Some(TypeData::TargetCarrier(_))
    ) {
        let type_name = format_diagnostic_display(&program.types().display(function.return_type()));
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "generic LIR cannot represent target-carrier runtime values yet",
            Label::new(
                function.name_span(),
                format!("runtime result type `{type_name}` requires target-carrier lowering"),
            ),
        ));
    } else if type_contains_target_pointer(program, function.return_type()) {
        let type_name = format_diagnostic_display(&program.types().display(function.return_type()));
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            "generic LIR cannot represent target-pointer runtime values yet",
            Label::new(
                function.name_span(),
                format!("runtime result type `{type_name}` requires target-pointer lowering"),
            ),
        ));
    }

    diagnose_unsupported_target_uses_in_block(program, function.body(), diagnostics);
    if let HIRFunctionCompletion::ImplicitUnitReturn(completion) = function.completion() {
        diagnose_unsupported_target_uses_in_expression(
            program,
            completion.expression(),
            diagnostics,
        );
    }
}

/// Reports target pointers nested in the runtime-relevant portion of a type.
///
/// Nominal struct containment has its own cycle-safe whole-program closure.
/// Function types are structural and acyclic, so their parameter and result
/// types can be inspected directly here.
fn type_contains_target_pointer(program: &CheckedProgram, checked: CheckedTypeTerm) -> bool {
    target_pointer_within_type_id(program, checked.type_id()).is_some()
}

/// Returns the first pointer identity nested in one structural type.
fn target_pointer_within_type_id(program: &CheckedProgram, type_id: TypeID) -> Option<TypeID> {
    match program.types().data(type_id) {
        Some(TypeData::TargetPointer(_)) => Some(type_id),
        Some(TypeData::Function(function)) => {
            let function = program
                .types()
                .function_type(function)
                .expect("checked function-type data belongs to its program");
            function
                .parameters()
                .iter()
                .find_map(|parameter| {
                    target_pointer_within_type_id(program, parameter.checked_type().type_id())
                })
                .or_else(|| {
                    target_pointer_within_type_id(program, function.result_type().type_id())
                })
        }
        Some(
            TypeData::Error
            | TypeData::Builtin(_)
            | TypeData::Universe(_)
            | TypeData::ProtocolProposition(_)
            | TypeData::Struct(_)
            | TypeData::TargetCarrier(_)
            | TypeData::RigidParameterType(_),
        ) => None,
        None => unreachable!("checked type identities belong to their checked program"),
    }
}

/// Finds the first target pointer embedded in one normalized compile-time term.
fn target_pointer_in_normal_form(
    program: &CheckedProgram,
    normal: &CompileTimeNormalForm,
) -> Option<TypeID> {
    match normal {
        CompileTimeNormalForm::Concrete(value) => value
            .as_type_value()
            .and_then(|type_id| target_pointer_within_type_id(program, type_id)),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(_))
        | CompileTimeNormalForm::Poisoned { .. } => None,
        CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::IntrinsicApplication { arguments, .. }
            | NeutralCompileTimeTerm::Specialization { arguments, .. },
        ) => arguments
            .iter()
            .find_map(|argument| target_pointer_in_normal_form(program, argument)),
    }
}

/// Finds pointer arguments retained by one executable declaration reference.
fn target_pointer_in_environment(
    program: &CheckedProgram,
    mut environment: SubstitutionEnvironmentID,
) -> Option<TypeID> {
    loop {
        let frame = program
            .declarations()
            .substitution_environment(environment)
            .expect("checked declaration references retain valid environments");
        let SubstitutionEnvironment::Frame {
            parent, arguments, ..
        } = frame
        else {
            return None;
        };
        if let Some(pointer) = arguments
            .iter()
            .find_map(|argument| target_pointer_in_normal_form(program, argument))
        {
            return Some(pointer);
        }
        environment = *parent;
    }
}

/// Renders an authenticated foreign type without fabricating a checked term.
///
/// The evidence gate permits only carriers and recursively formed pointers, so
/// this deliberately closed formatter cannot encounter an ordinary Lace type.
fn format_foreign_type_id(program: &CheckedProgram, type_id: TypeID) -> String {
    match program.types().data(type_id) {
        Some(TypeData::TargetCarrier(carrier)) => carrier.qualified_name().to_owned(),
        Some(TypeData::TargetPointer(pointer)) => format!(
            "{}<{}>",
            pointer.constructor().qualified_name(),
            format_foreign_type_id(program, pointer.pointee()),
        ),
        _ => unreachable!("authenticated pointer pointees carry foreign-object evidence"),
    }
}

/// Traverses executable statements and reports target values LIR cannot retain.
fn diagnose_unsupported_target_uses_in_block(
    program: &CheckedProgram,
    block: &HIRBlock,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for statement in block.statements() {
        match statement {
            HIRStatement::Expression(statement) => diagnose_unsupported_target_uses_in_expression(
                program,
                statement.expression(),
                diagnostics,
            ),
            HIRStatement::Binding(binding) => {
                let mut diagnosed_storage = false;
                if let HIRBindingPattern::Named(local) = binding.pattern() {
                    if matches!(
                        program.types().data(local.stored_type().type_id()),
                        Some(TypeData::TargetCarrier(_))
                    ) {
                        let type_name = format_diagnostic_display(
                            &program.types().display(local.stored_type()),
                        );
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "generic LIR cannot represent target-carrier runtime values yet",
                            Label::new(
                                local.name_span(),
                                format!(
                                    "local storage type `{type_name}` requires target-carrier lowering"
                                ),
                            ),
                        ));
                        diagnosed_storage = true;
                    } else if type_contains_target_pointer(program, local.stored_type()) {
                        let type_name = format_diagnostic_display(
                            &program.types().display(local.stored_type()),
                        );
                        diagnostics.push(Diagnostic::new(
                            Severity::Error,
                            "generic LIR cannot represent target-pointer runtime values yet",
                            Label::new(
                                local.name_span(),
                                format!(
                                    "local storage type `{type_name}` requires target-pointer lowering"
                                ),
                            ),
                        ));
                        diagnosed_storage = true;
                    }
                }
                // A named binding's storage site owns representation failures
                // of the value it stores. Its initializer can still contain an
                // independently unsupported foreign or target-operation call,
                // so retain call-capability traversal while suppressing the
                // duplicate carrier/pointer consequence.
                let initializer_scope = if diagnosed_storage {
                    TargetUseDiagnosticScope::CallCapabilitiesOnly
                } else {
                    TargetUseDiagnosticScope::Complete
                };
                diagnose_unsupported_target_uses_in_expression_with_scope(
                    program,
                    binding.initializer(),
                    diagnostics,
                    initializer_scope,
                );
            }
            HIRStatement::Assignment(assignment) => {
                diagnose_unsupported_target_uses_in_expression(
                    program,
                    assignment.value(),
                    diagnostics,
                );
            }
            HIRStatement::Conditional(conditional) => {
                for arm in conditional.arms() {
                    diagnose_unsupported_target_uses_in_expression(
                        program,
                        arm.condition(),
                        diagnostics,
                    );
                    diagnose_unsupported_target_uses_in_block(program, arm.body(), diagnostics);
                }
                if let Some(else_block) = conditional.else_block() {
                    diagnose_unsupported_target_uses_in_block(program, else_block, diagnostics);
                }
            }
            HIRStatement::While(loop_statement) => {
                diagnose_unsupported_target_uses_in_expression(
                    program,
                    loop_statement.condition(),
                    diagnostics,
                );
                diagnose_unsupported_target_uses_in_block(
                    program,
                    loop_statement.body(),
                    diagnostics,
                );
            }
            HIRStatement::Return(returned) => diagnose_unsupported_target_uses_in_expression(
                program,
                returned.expression(),
                diagnostics,
            ),
            HIRStatement::ScrapReference(scrap) => {
                for body in scrap.definition_bodies() {
                    diagnose_unsupported_target_uses_in_block(program, body, diagnostics);
                }
            }
        }
    }
}

/// Which unsupported facts remain useful beneath an already-unsupported call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TargetUseDiagnosticScope {
    /// Diagnose call capabilities and independently materialized target values.
    Complete,
    /// Diagnose nested call capabilities but suppress representation consequences.
    CallCapabilitiesOnly,
}

/// Traverses one executable expression and reports unsupported target facts.
///
/// A foreign or target-operation call owns the missing runtime representation
/// of its direct carrier operands. Nested foreign and target-operation calls
/// remain independent missing capabilities, however, so the traversal keeps
/// descending in [`TargetUseDiagnosticScope::CallCapabilitiesOnly`] mode.
fn diagnose_unsupported_target_uses_in_expression(
    program: &CheckedProgram,
    expression: &HIRExpression,
    diagnostics: &mut Vec<Diagnostic>,
) {
    diagnose_unsupported_target_uses_in_expression_with_scope(
        program,
        expression,
        diagnostics,
        TargetUseDiagnosticScope::Complete,
    );
}

fn diagnose_unsupported_target_uses_in_expression_with_scope(
    program: &CheckedProgram,
    expression: &HIRExpression,
    diagnostics: &mut Vec<Diagnostic>,
    scope: TargetUseDiagnosticScope,
) {
    match expression {
        HIRExpression::Error(_)
        | HIRExpression::Unit(_)
        | HIRExpression::BooleanLiteral(_)
        | HIRExpression::ParameterReference(_)
        | HIRExpression::PlaceRead(_) => {}
        HIRExpression::IntegerLiteral(literal) => {
            if scope == TargetUseDiagnosticScope::Complete {
                if let Some(TypeData::TargetCarrier(carrier)) =
                    program.types().data(literal.checked_type().type_id())
                {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        "generic LIR cannot represent target-carrier integer literals yet",
                        Label::new(
                            literal.span(),
                            format!(
                                "this `{}` literal requires target-carrier lowering",
                                carrier.qualified_name(),
                            ),
                        ),
                    ));
                }
            }
        }
        HIRExpression::Call(call) => {
            let callee_content = program
                .declarations()
                .content(call.callee().content())
                .expect("a checked call retains indexed callee content");
            if let DeclContentKind::ForeignFunction(foreign) = callee_content.kind() {
                let checked = program
                    .foreign_function(foreign.foreign_function())
                    .expect("foreign declaration content resolves through its checked store");
                diagnostics.push(
                    Diagnostic::new(
                        Severity::Error,
                        "generic LIR cannot lower foreign function calls yet",
                        Label::new(
                            call.span(),
                            format!(
                                "this call to foreign function `{}` (symbol `{}`) requires foreign-call lowering",
                                call.callee_name(),
                                checked.linkage().symbol(),
                            ),
                        ),
                    )
                    .with_note("foreign-call lowering is deferred to later implementation"),
                );
                for argument in call.arguments() {
                    diagnose_unsupported_target_uses_in_expression_with_scope(
                        program,
                        argument,
                        diagnostics,
                        TargetUseDiagnosticScope::CallCapabilitiesOnly,
                    );
                }
                return;
            }
            if let DeclContentKind::TargetOperation(operation) = callee_content.kind() {
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    "generic LIR cannot lower target operations yet",
                    Label::new(
                        call.span(),
                        format!(
                            "this call to `{}` requires target-operation lowering",
                            operation.operation().qualified_name(),
                        ),
                    ),
                ));
                for argument in call.arguments() {
                    diagnose_unsupported_target_uses_in_expression_with_scope(
                        program,
                        argument,
                        diagnostics,
                        TargetUseDiagnosticScope::CallCapabilitiesOnly,
                    );
                }
                return;
            }
            if scope == TargetUseDiagnosticScope::Complete {
                if let Some(pointer) =
                    target_pointer_in_environment(program, call.callee().substitutions())
                {
                    diagnostics.push(Diagnostic::new(
                        Severity::Error,
                        "generic LIR cannot preserve target-pointer type arguments yet",
                        Label::new(
                            call.span(),
                            format!(
                                "this executable specialization uses `{}`",
                                format_foreign_type_id(program, pointer),
                            ),
                        ),
                    ));
                }
            }
            for argument in call.arguments() {
                diagnose_unsupported_target_uses_in_expression_with_scope(
                    program,
                    argument,
                    diagnostics,
                    scope,
                );
            }
        }
        HIRExpression::StructConstruction(construction) => {
            for initializer in construction.initializers() {
                diagnose_unsupported_target_uses_in_expression_with_scope(
                    program,
                    initializer.value(),
                    diagnostics,
                    scope,
                );
            }
        }
        HIRExpression::StoredFieldProjection(projection) => {
            diagnose_unsupported_target_uses_in_expression_with_scope(
                program,
                projection.base(),
                diagnostics,
                scope,
            );
        }
        HIRExpression::Coercion(coercion) => {
            diagnose_unsupported_target_uses_in_expression_with_scope(
                program,
                coercion.operand(),
                diagnostics,
                scope,
            );
        }
    }
}

type RequirementKey = (DeclContentID, usize);
type TermKey = (GenericLIRCompileTimeTermType, GenericLIRCompileTimeTermKind);
type PropositionKey = (
    GenericLIRProtocolConstructorID,
    Vec<GenericLIRCompileTimeTermID>,
);
type WitnessKey = (
    GenericLIRProtocolPropositionID,
    GenericLIRImplementationReference,
    Vec<GenericLIRRequirementWitness>,
);

struct GenericShape {
    parameters: Vec<GenericParameterSignature>,
    written_parameter_count: usize,
    requirements: Vec<GenericConformanceRequirement>,
    inner: DeclRef,
}

fn generic_shape_from_signature(signature: &lace_sema::GenericSignature) -> GenericShape {
    GenericShape {
        parameters: signature.parameters().to_vec(),
        written_parameter_count: signature.written_parameter_count(),
        requirements: signature.requirements().to_vec(),
        inner: signature.inner_declaration(),
    }
}

/// Mutable state for one atomic semantic-to-LIR translation.
///
/// The fields deliberately fall into three groups. The output arenas accumulate
/// records owned by `owner`; `None` marks a reserved declaration-shaped slot
/// whose dependencies are not populated yet. The semantic-key maps preserve one
/// stable LIR identity per semantic declaration or occurrence. The structural
/// interning maps canonicalize values whose identity follows their complete
/// contents. None of this transient state becomes visible until the completed
/// graph crosses [`GenericLIRProgram`]'s validation boundary.
struct Lowerer<'program> {
    program: &'program CheckedProgram,
    owner: GenericLIRProgramID,
    empty: GenericLIRSubstitutionEnvironmentID,

    // Program-owned output arenas. Declaration-shaped arenas use reserved
    // `Option` slots; structural arenas are appended only after construction.
    modules: Vec<GenericLIRModule>,
    bindings: Vec<Option<GenericLIRBinding>>,
    declarations: Vec<Option<GenericLIRDeclaration>>,
    struct_definitions: Vec<Option<GenericLIRStructDefinition>>,
    functions: Vec<Option<GenericLIRFunction>>,
    generics: Vec<Option<GenericLIRGeneric>>,
    binders: Vec<Option<GenericLIRBinder>>,
    requirements: Vec<Option<GenericLIRConformanceRequirement>>,
    protocol_requirements: Vec<Option<GenericLIRProtocolRequirement>>,
    terms: Vec<GenericLIRCompileTimeTerm>,
    environments: Vec<GenericLIRSubstitutionEnvironment>,
    constructors: Vec<Option<GenericLIRProtocolConstructor>>,
    propositions: Vec<GenericLIRProtocolProposition>,
    witnesses: Vec<GenericLIRConformanceWitness>,
    implementations: Vec<Option<GenericLIRImplementation>>,

    // Presentation facts needed downstream but intentionally not inferred from
    // every reachable function. Only direct, concrete module functions may own
    // the process-entry linkage symbol.
    direct_module_functions: HashSet<DeclContentID>,

    // Stable translations from semantic declaration identity to LIR identity,
    // plus insertion-order keys used by fixed-point population.
    binding_ids: HashMap<DeclBindingID, GenericLIRBindingID>,
    binding_keys: Vec<DeclBindingID>,
    declaration_ids: HashMap<DeclContentID, GenericLIRDeclarationID>,
    declaration_keys: Vec<DeclContentID>,
    struct_ids: HashMap<StructID, GenericLIRStructID>,
    struct_keys: Vec<StructID>,
    function_ids: HashMap<DeclContentID, GenericLIRFunctionID>,
    function_keys: Vec<DeclContentID>,
    generic_ids: HashMap<DeclContentID, GenericLIRGenericID>,
    generic_keys: Vec<DeclContentID>,
    binder_ids: HashMap<DeclContentID, GenericLIRBinderID>,
    binder_keys: Vec<DeclContentID>,
    requirement_ids: HashMap<RequirementKey, GenericLIRConformanceRequirementID>,
    requirement_keys: Vec<RequirementKey>,
    protocol_requirement_ids: HashMap<DeclContentID, GenericLIRProtocolRequirementID>,
    protocol_requirement_keys: Vec<DeclContentID>,
    constructor_ids: HashMap<ProtocolConstructorID, GenericLIRProtocolConstructorID>,
    constructor_keys: Vec<ProtocolConstructorID>,
    implementation_ids: HashMap<DeclContentID, GenericLIRImplementationID>,
    implementation_keys: Vec<DeclContentID>,

    // Occurrence and structural interning tables. These make equal normalized
    // substitutions and evidence converge without consulting semantic state in
    // later phases.
    semantic_environments: HashMap<SubstitutionEnvironmentID, GenericLIRSubstitutionEnvironmentID>,
    term_ids: HashMap<TermKey, GenericLIRCompileTimeTermID>,
    environment_ids:
        HashMap<GenericLIRSubstitutionEnvironmentKind, GenericLIRSubstitutionEnvironmentID>,
    proposition_ids: HashMap<PropositionKey, GenericLIRProtocolPropositionID>,
    semantic_propositions: HashMap<ProtocolPropositionID, GenericLIRProtocolPropositionID>,
    witness_ids: HashMap<WitnessKey, GenericLIRConformanceWitnessID>,
    semantic_witnesses: HashMap<ConformanceWitnessID, GenericLIRConformanceWitnessID>,
}

impl<'program> Lowerer<'program> {
    fn new(program: &'program CheckedProgram) -> Self {
        let owner = GenericLIRProgram::fresh_id();
        let empty = GenericLIRSubstitutionEnvironmentID::new(owner, 0);
        let semantic_empty = program.compile_time_normalizer().empty_environment().base();
        let empty_kind = GenericLIRSubstitutionEnvironmentKind::Empty;
        Self {
            program,
            owner,
            empty,
            modules: Vec::new(),
            bindings: Vec::new(),
            declarations: Vec::new(),
            struct_definitions: Vec::new(),
            functions: Vec::new(),
            generics: Vec::new(),
            binders: Vec::new(),
            requirements: Vec::new(),
            protocol_requirements: Vec::new(),
            terms: Vec::new(),
            environments: vec![GenericLIRSubstitutionEnvironment {
                id: empty,
                kind: empty_kind.clone(),
            }],
            constructors: Vec::new(),
            propositions: Vec::new(),
            witnesses: Vec::new(),
            implementations: Vec::new(),
            direct_module_functions: HashSet::new(),
            binding_ids: HashMap::new(),
            binding_keys: Vec::new(),
            declaration_ids: HashMap::new(),
            declaration_keys: Vec::new(),
            struct_ids: HashMap::new(),
            struct_keys: Vec::new(),
            function_ids: HashMap::new(),
            function_keys: Vec::new(),
            generic_ids: HashMap::new(),
            generic_keys: Vec::new(),
            binder_ids: HashMap::new(),
            binder_keys: Vec::new(),
            requirement_ids: HashMap::new(),
            requirement_keys: Vec::new(),
            protocol_requirement_ids: HashMap::new(),
            protocol_requirement_keys: Vec::new(),
            constructor_ids: HashMap::new(),
            constructor_keys: Vec::new(),
            implementation_ids: HashMap::new(),
            implementation_keys: Vec::new(),
            semantic_environments: HashMap::from([(semantic_empty, empty)]),
            term_ids: HashMap::new(),
            environment_ids: HashMap::from([(empty_kind, empty)]),
            proposition_ids: HashMap::new(),
            semantic_propositions: HashMap::new(),
            witness_ids: HashMap::new(),
            semantic_witnesses: HashMap::new(),
        }
    }

    fn lower(mut self) -> GenericLIRProgram {
        // These phases intentionally alternate graph discovery and population.
        // Structure exposed by a signature can reserve more structure, while a
        // body can reach new executable templates. Publication happens only
        // after both forms of discovery have reached a fixed point.
        self.preindex();
        self.discover_function_references();
        self.populate_structure();
        self.populate_functions();
        self.populate_structure();
        GenericLIRProgram::from_parts(
            self.owner,
            GenericLIRProgramParts {
                empty_environment: self.empty,
                modules: self.modules,
                bindings: complete(self.bindings, "binding"),
                declarations: complete(self.declarations, "declaration"),
                struct_definitions: complete(self.struct_definitions, "struct definition"),
                functions: complete(self.functions, "function"),
                generics: complete(self.generics, "generic"),
                binders: complete(self.binders, "binder"),
                conformance_requirements: complete(self.requirements, "conformance requirement"),
                protocol_requirements: complete(self.protocol_requirements, "protocol requirement"),
                terms: self.terms,
                environments: self.environments,
                protocol_constructors: complete(self.constructors, "protocol constructor"),
                protocol_propositions: self.propositions,
                conformance_witnesses: self.witnesses,
                implementations: complete(self.implementations, "implementation"),
            },
        )
    }

    /// Preindexes nominal and declaration identities with exact module membership.
    ///
    /// Hidden and dependency declarations enter the same arenas only when
    /// checked identities reach them. Struct membership comes from semantic
    /// placement rather than source spans so literate definition blocks cannot
    /// steal ownership from their referencing module.
    ///
    fn preindex(&mut self) {
        // Nominal identities precede every declaration and type traversal.
        // Forward field containment then resolves an already reserved target
        // without recursively demanding the target's definition.
        //
        let struct_ids = self
            .program
            .structs()
            .definitions()
            .map(|definition| definition.id())
            .collect::<Vec<_>>();
        for structure in struct_ids {
            self.ensure_struct(structure);
        }

        let module = self.program.primary_hir_module();
        let id = GenericLIRModuleID::new(self.owner, self.modules.len());
        let semantic_structs = module.nominal_structs().to_vec();
        let mut structs = Vec::with_capacity(semantic_structs.len());
        for structure in semantic_structs {
            let lowered = self.ensure_struct(structure);
            let declaration = self
                .program
                .struct_signature(structure)
                .expect("a presented struct retains its checked signature")
                .declaration();
            self.ensure_reference(declaration);
            structs.push(lowered);
        }
        let mut bindings = Vec::new();
        for declaration in module.declarations() {
            let reference = hir_reference(declaration);
            if let HIRDeclaration::Function(function) = declaration {
                let inserted = self
                    .direct_module_functions
                    .insert(function.declaration_content());
                assert!(inserted, "a direct module function is preindexed once");
            }
            self.ensure_reference(reference);
            let binding = self.content(reference.content()).binding();
            let binding = self.ensure_binding(binding);
            if !bindings.contains(&binding) {
                bindings.push(binding);
            }
            self.ensure_hir(declaration);
        }
        self.modules.push(GenericLIRModule {
            id,
            source_span: match self.program.primary_module().source_chunks() {
                [chunk] => Some(chunk.span()),
                _ => None,
            },
            structs,
            bindings,
        });
        for dependency in self.program.module_inventory().iter().filter(|module| {
            module.id() != self.program.primary_module().id()
                && module.provenance() != CheckedModuleProvenance::Kernel
        }) {
            let Some(dependency_hir) = dependency.hir() else {
                continue;
            };
            for structure in dependency_hir.nominal_structs() {
                let signature = self
                    .program
                    .struct_signature(*structure)
                    .expect("a dependency struct retains its checked signature");
                self.ensure_reference(signature.declaration());
            }
            for declaration in dependency_hir.declarations() {
                self.ensure_hir(declaration);
            }
        }
        let implementations = self
            .program
            .declarations()
            .implementation_bindings()
            .to_vec();
        for binding in implementations {
            self.ensure_binding(binding);
        }
    }

    fn ensure_hir(&mut self, declaration: &HIRDeclaration) {
        self.ensure_reference(hir_reference(declaration));
        if let HIRDeclaration::Generic(generic) = declaration {
            self.ensure_hir(generic.inner_declaration());
        }
    }

    fn ensure_binding(&mut self, key: DeclBindingID) -> GenericLIRBindingID {
        if let Some(id) = self.binding_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRBindingID::new(self.owner, self.bindings.len());
        self.binding_ids.insert(key, id);
        self.binding_keys.push(key);
        self.bindings.push(None);
        let binding = self.binding(key).clone();
        if let DeclOrigin::Synthesized(origin) = binding.origin() {
            self.ensure_binding(origin.parent());
        }
        self.ensure_content(binding.outermost_content());
        id
    }

    fn ensure_reference(&mut self, key: DeclRef) -> GenericLIRDeclarationID {
        self.ensure_environment(key.substitutions());
        self.ensure_content(key.content())
    }

    fn ensure_content(&mut self, key: DeclContentID) -> GenericLIRDeclarationID {
        if let Some(id) = self.declaration_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRDeclarationID::new(self.owner, self.declarations.len());
        self.declaration_ids.insert(key, id);
        self.declaration_keys.push(key);
        self.declarations.push(None);
        let content = self.content(key).clone();
        self.ensure_binding(content.binding());
        if let Some(outer) = content.outer_content() {
            self.ensure_content(outer);
        }
        match content.kind() {
            DeclContentKind::Alias(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::KernelIntrinsic(_) => {}
            DeclContentKind::ForeignFunction(foreign) => panic!(
                "foreign function #{} entered executable generic-LIR reachability",
                foreign.foreign_function().index(),
            ),
            DeclContentKind::TargetCarrier(carrier) => panic!(
                "target carrier {} entered executable generic-LIR reachability",
                carrier.carrier().qualified_name(),
            ),
            DeclContentKind::TargetPointerConstructor(constructor) => panic!(
                "target pointer constructor {} entered executable generic-LIR reachability",
                constructor.constructor().qualified_name(),
            ),
            DeclContentKind::TargetOperation(operation) => panic!(
                "target operation {} entered executable generic-LIR reachability",
                operation.operation().qualified_name(),
            ),
            DeclContentKind::Struct(structure) => {
                self.ensure_struct(structure.struct_id());
            }
            DeclContentKind::Function(function) => {
                self.ensure_function(key);
                for binding in function.parameters() {
                    self.ensure_binding(*binding);
                }
            }
            DeclContentKind::FunctionParameter(parameter) => {
                self.ensure_content(parameter.function_content());
                if let Some(binding) = parameter.opaque_type_parameter() {
                    self.ensure_binding(binding);
                }
            }
            DeclContentKind::Generic(generic) => {
                self.ensure_generic(key);
                for binding in generic.parameters() {
                    self.ensure_binding(*binding);
                }
                self.ensure_content(generic.inner_content());
            }
            DeclContentKind::GenericParameter(parameter) => {
                self.ensure_binder(key);
                self.ensure_content(parameter.generic_content());
            }
            DeclContentKind::Protocol(protocol) => {
                self.ensure_binding(protocol.this_parameter());
                for binding in protocol.requirements() {
                    self.ensure_binding(*binding);
                }
                self.ensure_constructor_for_protocol(key);
            }
            DeclContentKind::FunctionRequirement(requirement) => {
                self.ensure_protocol_requirement(key);
                self.ensure_content(requirement.protocol_content());
                for binding in requirement.parameters() {
                    self.ensure_binding(*binding);
                }
            }
            DeclContentKind::FunctionRequirementParameter(parameter) => {
                self.ensure_content(parameter.requirement_content());
            }
            DeclContentKind::Implementation(implementation) => {
                self.ensure_implementation(key);
                for binding in implementation.direct_members() {
                    self.ensure_binding(*binding);
                }
            }
        }
        id
    }

    /// Reserves one nominal definition without demanding any field type.
    ///
    fn ensure_struct(&mut self, key: StructID) -> GenericLIRStructID {
        if let Some(id) = self.struct_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRStructID::new(self.owner, self.struct_definitions.len());
        self.struct_ids.insert(key, id);
        self.struct_keys.push(key);
        self.struct_definitions.push(None);
        id
    }

    /// Translates one semantic aggregate field after proving its exact owner.
    ///
    /// Field ordinals are stable only within their owner. Resolving through
    /// the semantic store before rebuilding that structural identity prevents
    /// a foreign or unknown field from being smuggled into aggregate LIR by an
    /// apparently plausible ordinal.
    ///
    fn lower_struct_field(&mut self, field: FieldID) -> GenericLIRFieldID {
        let stored = self
            .program
            .structs()
            .field(field)
            .expect("checked HIR construction fields resolve in the semantic struct store");
        assert_eq!(
            stored.id(),
            field,
            "semantic field lookup preserves exact owner-qualified identity",
        );
        GenericLIRFieldID::new(self.ensure_struct(field.owner()), field.ordinal())
    }

    fn ensure_function(&mut self, key: DeclContentID) -> GenericLIRFunctionID {
        if let Some(id) = self.function_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRFunctionID::new(self.owner, self.functions.len());
        self.function_ids.insert(key, id);
        self.function_keys.push(key);
        self.functions.push(None);
        id
    }
    fn ensure_generic(&mut self, key: DeclContentID) -> GenericLIRGenericID {
        if let Some(id) = self.generic_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRGenericID::new(self.owner, self.generics.len());
        self.generic_ids.insert(key, id);
        self.generic_keys.push(key);
        self.generics.push(None);
        id
    }
    fn ensure_binder(&mut self, key: DeclContentID) -> GenericLIRBinderID {
        if let Some(id) = self.binder_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRBinderID::new(self.owner, self.binders.len());
        self.binder_ids.insert(key, id);
        self.binder_keys.push(key);
        self.binders.push(None);
        id
    }
    fn ensure_requirement(&mut self, key: RequirementKey) -> GenericLIRConformanceRequirementID {
        if let Some(id) = self.requirement_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRConformanceRequirementID::new(self.owner, self.requirements.len());
        self.requirement_ids.insert(key, id);
        self.requirement_keys.push(key);
        self.requirements.push(None);
        id
    }
    fn ensure_protocol_requirement(
        &mut self,
        key: DeclContentID,
    ) -> GenericLIRProtocolRequirementID {
        let exposed = self
            .binding(self.content(key).binding())
            .outermost_content();
        if let Some(id) = self.protocol_requirement_ids.get(&exposed).copied() {
            return id;
        }
        let id = GenericLIRProtocolRequirementID::new(self.owner, self.protocol_requirements.len());
        self.protocol_requirement_ids.insert(exposed, id);
        self.protocol_requirement_keys.push(exposed);
        self.protocol_requirements.push(None);
        id
    }
    fn ensure_implementation(&mut self, key: DeclContentID) -> GenericLIRImplementationID {
        if let Some(id) = self.implementation_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRImplementationID::new(self.owner, self.implementations.len());
        self.implementation_ids.insert(key, id);
        self.implementation_keys.push(key);
        self.implementations.push(None);
        id
    }

    fn ensure_constructor_for_protocol(
        &mut self,
        protocol: DeclContentID,
    ) -> GenericLIRProtocolConstructorID {
        let generic = self
            .content(protocol)
            .outer_content()
            .expect("protocol content has a generic wrapper");
        let reference = self.definition_reference(generic);
        let constructor = self
            .program
            .protocols()
            .constructor_for_declaration(reference)
            .expect("checked protocol content has a registered constructor");
        self.ensure_constructor(constructor)
    }

    fn ensure_constructor(
        &mut self,
        key: ProtocolConstructorID,
    ) -> GenericLIRProtocolConstructorID {
        if let Some(id) = self.constructor_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRProtocolConstructorID::new(self.owner, self.constructors.len());
        self.constructor_ids.insert(key, id);
        self.constructor_keys.push(key);
        self.constructors.push(None);
        let constructor = self
            .program
            .protocols()
            .constructor(key)
            .expect("constructor resolves")
            .clone();
        self.ensure_reference(constructor.declaration());
        for requirement in constructor.requirements() {
            self.ensure_content(*requirement);
        }
        id
    }

    /// Rebuilds a semantic frame parent-first and interns its complete tuple.
    /// Semantic construction already guarantees acyclicity; recursion strictly
    /// follows the earlier parent identity before allocating the child.
    fn ensure_environment(
        &mut self,
        key: SubstitutionEnvironmentID,
    ) -> GenericLIRSubstitutionEnvironmentID {
        if let Some(id) = self.semantic_environments.get(&key).copied() {
            return id;
        }
        let environment = self
            .program
            .declarations()
            .substitution_environment(key)
            .expect("checked reference environment resolves")
            .clone();
        let SubstitutionEnvironment::Frame {
            parent,
            generic,
            arguments,
            evidence,
        } = environment
        else {
            panic!("the unique empty environment is preindexed")
        };
        let parent_id = self.ensure_environment(parent);
        self.ensure_reference(generic);
        let generic_id = self.ensure_generic(generic.content());
        let generic_environment = self.ensure_environment(generic.substitutions());
        assert_eq!(
            generic_environment, parent_id,
            "a frame applies its generic under exactly its parent environment"
        );
        let shape = self.generic_shape(generic);
        assert_eq!(
            arguments.len(),
            shape.parameters.len(),
            "frame arguments exactly cover the generic telescope"
        );
        assert_eq!(
            evidence.len(),
            shape.requirements.len(),
            "frame evidence exactly covers generic requirements"
        );
        let arguments = self.lower_arguments_for_parameters(generic, &shape.parameters, &arguments);
        let evidence = evidence
            .iter()
            .copied()
            .map(|item| self.lower_evidence(item))
            .collect();
        let kind = GenericLIRSubstitutionEnvironmentKind::Frame {
            parent: parent_id,
            generic: GenericLIRGenericReference::new(generic_id, generic_environment),
            arguments,
            evidence,
        };
        let id = if let Some(id) = self.environment_ids.get(&kind).copied() {
            id
        } else {
            let id = GenericLIRSubstitutionEnvironmentID::new(self.owner, self.environments.len());
            self.environments.push(GenericLIRSubstitutionEnvironment {
                id,
                kind: kind.clone(),
            });
            self.environment_ids.insert(kind, id);
            id
        };
        self.semantic_environments.insert(key, id);
        id
    }

    /// Some signatures reveal declarations not present in executable HIR.
    /// Repeating arena filling to a fixed point keeps that discovery explicit.
    fn populate_structure(&mut self) {
        loop {
            self.populate_bindings();
            self.populate_declarations();
            self.populate_struct_definitions();
            self.populate_generics();
            self.populate_binders();
            self.populate_requirements();
            self.populate_constructors();
            self.populate_protocol_requirements();
            self.populate_implementations();
            if self.unpopulated() == 0 {
                break;
            }
        }
    }

    fn unpopulated(&self) -> usize {
        fn missing<T>(items: &[Option<T>]) -> usize {
            items.iter().filter(|item| item.is_none()).count()
        }
        missing(&self.bindings)
            + missing(&self.declarations)
            + missing(&self.struct_definitions)
            + missing(&self.generics)
            + missing(&self.binders)
            + missing(&self.requirements)
            + missing(&self.constructors)
            + missing(&self.protocol_requirements)
            + missing(&self.implementations)
    }

    fn populate_bindings(&mut self) {
        for (index, key) in self.binding_keys.clone().into_iter().enumerate() {
            if self.bindings[index].is_some() {
                continue;
            }
            let binding = self.binding(key).clone();
            let name = match binding.name() {
                DeclName::Named(name) => GenericLIRBindingName::Named {
                    text: name.text().to_owned(),
                    written_span: name.written_span(),
                },
                DeclName::Anonymous => GenericLIRBindingName::Anonymous,
            };
            let origin = match binding.origin() {
                DeclOrigin::Source(_) => {
                    let declaration_span = self
                        .program
                        .declarations()
                        .declaration_span_for_binding(key)
                        .expect("source binding retains its declaration span");
                    match self
                        .program
                        .module(binding.module())
                        .expect("a source binding retains its logical module")
                        .provenance()
                    {
                        CheckedModuleProvenance::PrimarySource => {
                            GenericLIRBindingOrigin::PrimarySource { declaration_span }
                        }
                        CheckedModuleProvenance::Environment(role) => {
                            GenericLIRBindingOrigin::Environment {
                                role,
                                declaration_span,
                            }
                        }
                        CheckedModuleProvenance::Kernel | CheckedModuleProvenance::Prelude => {
                            unreachable!("source provenance agrees with its logical module role")
                        }
                    }
                }
                DeclOrigin::Prelude(_) => GenericLIRBindingOrigin::Prelude {
                    declaration_span: self
                        .program
                        .declarations()
                        .declaration_span_for_binding(key)
                        .expect("prelude binding retains its declaration span"),
                },
                DeclOrigin::Synthesized(origin) => GenericLIRBindingOrigin::Synthesized {
                    parent: self.ensure_binding(origin.parent()),
                    role: lower_synthesized_role(origin.role()),
                    diagnostic_anchor: origin.diagnostic_anchor(),
                },
                DeclOrigin::Kernel(_) => GenericLIRBindingOrigin::Kernel {
                    declaration_span: self
                        .program
                        .declarations()
                        .declaration_span_for_binding(key)
                        .expect("kernel binding retains its trusted declaration span"),
                },
                DeclOrigin::TargetFacility(_) => {
                    unreachable!("target-facility bindings never enter executable generic LIR")
                }
            };
            self.bindings[index] = Some(GenericLIRBinding {
                id: GenericLIRBindingID::new(self.owner, index),
                name,
                origin,
                outermost_content: self.ensure_content(binding.outermost_content()),
            });
        }
    }

    fn populate_declarations(&mut self) {
        for (index, key) in self.declaration_keys.clone().into_iter().enumerate() {
            if self.declarations[index].is_some() {
                continue;
            }
            let content = self.content(key).clone();
            let kind = match content.kind() {
                DeclContentKind::Alias(_) => GenericLIRDeclarationKind::Alias,
                DeclContentKind::Struct(structure) => {
                    GenericLIRDeclarationKind::Struct(self.ensure_struct(structure.struct_id()))
                }
                DeclContentKind::Function(_) => {
                    GenericLIRDeclarationKind::Function(self.ensure_function(key))
                }
                DeclContentKind::FunctionParameter(parameter) => {
                    GenericLIRDeclarationKind::FunctionParameter {
                        function: self.ensure_content(parameter.function_content()),
                        ordinal: parameter.ordinal(),
                        opaque_type_parameter: parameter
                            .opaque_type_parameter()
                            .map(|id| self.ensure_binding(id)),
                    }
                }
                DeclContentKind::Generic(_) => {
                    GenericLIRDeclarationKind::Generic(self.ensure_generic(key))
                }
                DeclContentKind::GenericParameter(_) => {
                    GenericLIRDeclarationKind::GenericParameter(self.ensure_binder(key))
                }
                DeclContentKind::Protocol(_) => {
                    GenericLIRDeclarationKind::Protocol(self.ensure_constructor_for_protocol(key))
                }
                DeclContentKind::FunctionRequirement(_) => {
                    GenericLIRDeclarationKind::FunctionRequirement(
                        self.ensure_protocol_requirement(key),
                    )
                }
                DeclContentKind::FunctionRequirementParameter(parameter) => {
                    GenericLIRDeclarationKind::FunctionRequirementParameter {
                        requirement: self.ensure_content(parameter.requirement_content()),
                        ordinal: parameter.ordinal(),
                    }
                }
                DeclContentKind::Implementation(_) => {
                    GenericLIRDeclarationKind::Implementation(self.ensure_implementation(key))
                }
                DeclContentKind::BuiltinType(builtin) => GenericLIRDeclarationKind::BuiltinType(
                    self.builtin_from_checked(builtin.checked_type()),
                ),
                DeclContentKind::KernelIntrinsic(intrinsic) => {
                    GenericLIRDeclarationKind::KernelIntrinsic(lower_kernel(intrinsic.intrinsic()))
                }
                DeclContentKind::ForeignFunction(_) => {
                    unreachable!("foreign declarations are checked-HIR metadata only")
                }
                DeclContentKind::TargetCarrier(_) => {
                    unreachable!("target-carrier declarations are checked-HIR metadata only")
                }
                DeclContentKind::TargetPointerConstructor(_) => unreachable!(
                    "target-pointer constructor declarations are checked-HIR metadata only"
                ),
                DeclContentKind::TargetOperation(_) => {
                    unreachable!("target-operation declarations are checked-HIR metadata only")
                }
            };
            self.declarations[index] = Some(GenericLIRDeclaration {
                id: GenericLIRDeclarationID::new(self.owner, index),
                binding: self.ensure_binding(content.binding()),
                outer_content: content
                    .outer_content()
                    .map(|outer| self.ensure_content(outer)),
                kind,
            });
        }
    }

    /// Populates complete ordered fields after all nominal identities exist.
    ///
    fn populate_struct_definitions(&mut self) {
        for (index, key) in self.struct_keys.clone().into_iter().enumerate() {
            if self.struct_definitions[index].is_some() {
                continue;
            }
            let definition = self.lower_struct_definition(key);
            self.struct_definitions[index] = Some(definition);
        }
    }

    /// Joins one indexed definition with its independently checked type facts.
    ///
    /// The indexed layer is authoritative for identity, order, spelling,
    /// mutability, and source provenance. The signature is authoritative for
    /// normalized field types and the declaration reference. Requiring the two
    /// sequences to agree before lowering prevents positional `zip` truncation
    /// from silently publishing an incomplete product.
    ///
    fn lower_struct_definition(&mut self, key: StructID) -> GenericLIRStructDefinition {
        let definition = self
            .program
            .structs()
            .definition(key)
            .expect("a reserved struct identity has a complete checked definition")
            .clone();
        let signature = self
            .program
            .struct_signature(key)
            .expect("a reserved struct identity has a healthy checked signature")
            .clone();
        assert_eq!(
            definition.fields().len(),
            signature.fields().len(),
            "generic LIR copies every checked stored field"
        );

        let normalization = self.normalization(signature.declaration().substitutions());
        let structure = self.ensure_struct(key);
        let fields = self.lower_struct_fields(&definition, &signature, structure, &normalization);
        GenericLIRStructDefinition {
            id: structure,
            declaration: self.ensure_reference(signature.declaration()),
            type_: self.lower_checked_type(signature.checked_type(), &normalization),
            source_span: definition.span(),
            name_span: definition.name_span(),
            indexed_field_count: definition.fields().len(),
            fields,
        }
    }

    /// Lowers the exact owner-and-ordinal field sequence of one definition.
    ///
    fn lower_struct_fields(
        &mut self,
        definition: &StructDefinition,
        signature: &StructSignature,
        structure: GenericLIRStructID,
        normalization: &NormalizationEnvironment,
    ) -> Vec<GenericLIRStoredField> {
        definition
            .fields()
            .iter()
            .zip(signature.fields())
            .enumerate()
            .map(|(ordinal, (stored, checked))| {
                assert_eq!(
                    stored.id(),
                    checked.field(),
                    "generic LIR joins field source and type facts by exact identity"
                );
                GenericLIRStoredField {
                    id: GenericLIRFieldID::new(structure, ordinal),
                    name: stored.name().to_owned(),
                    source_span: stored.span(),
                    name_span: stored.name_span(),
                    annotation_span: stored.annotation_span(),
                    declared_type: self.lower_checked_type(checked.checked_type(), normalization),
                    mutability: lower_stored_field_mutability(stored.mutability()),
                }
            })
            .collect()
    }

    fn populate_generics(&mut self) {
        for (index, key) in self.generic_keys.clone().into_iter().enumerate() {
            if self.generics[index].is_some() {
                continue;
            }
            let reference = self.definition_reference(key);
            let shape = self.generic_shape(reference);
            let binders = shape
                .parameters
                .iter()
                .map(|parameter| self.ensure_binder(parameter.declaration().content()))
                .collect();
            let requirements = shape
                .requirements
                .iter()
                .enumerate()
                .map(|(ordinal, requirement)| {
                    assert_eq!(requirement.reference().ordinal(), ordinal);
                    assert_eq!(requirement.reference().generic(), reference);
                    self.ensure_requirement((key, ordinal))
                })
                .collect();
            self.generics[index] = Some(GenericLIRGeneric {
                id: GenericLIRGenericID::new(self.owner, index),
                declaration: self.ensure_content(key),
                source_span: self.span_for_content(key),
                binders,
                written_parameter_count: shape.written_parameter_count,
                requirements,
                inner_declaration: self.ensure_reference(shape.inner),
            });
        }
    }

    fn populate_binders(&mut self) {
        for (index, key) in self.binder_keys.clone().into_iter().enumerate() {
            if self.binders[index].is_some() {
                continue;
            }
            let DeclContentKind::GenericParameter(parameter) = self.content(key).kind() else {
                unreachable!("binder arena keys generic parameters")
            };
            let parameter = *parameter;
            let generic_content = parameter.generic_content();
            let generic = self.definition_reference(generic_content);
            let shape = self.generic_shape(generic);
            let semantic = shape.parameters[parameter.ordinal()];
            assert_eq!(semantic.declaration().content(), key);
            let binding = self.content(key).binding();
            let presentation = match self.binding(binding).origin() {
                DeclOrigin::Synthesized(origin) => match origin.role() {
                    SynthesizedDeclRole::InterfaceThisParameter => {
                        GenericLIRBinderPresentation::InterfaceThis
                    }
                    SynthesizedDeclRole::ArgumentPositionSomeTypeParameter {
                        parameter_ordinal,
                    } => {
                        GenericLIRBinderPresentation::OpaqueFunctionParameter { parameter_ordinal }
                    }
                },
                _ => GenericLIRBinderPresentation::Written,
            };
            let normalization = self.normalization(generic.substitutions());
            let parameter_type = self.lower_checked_type(semantic.declared_type(), &normalization);
            self.binders[index] = Some(GenericLIRBinder {
                id: GenericLIRBinderID::new(self.owner, index),
                declaration: self.ensure_content(key),
                generic: self.ensure_generic(generic_content),
                parameter_type,
                presentation,
            });
        }
    }

    fn populate_requirements(&mut self) {
        for (index, (generic, ordinal)) in self.requirement_keys.clone().into_iter().enumerate() {
            if self.requirements[index].is_some() {
                continue;
            }
            let reference = self.definition_reference(generic);
            let signature = self
                .program
                .generic_signature(reference)
                .expect("requirement owner signature resolves");
            let requirement = signature.requirements()[ordinal].clone();
            self.requirements[index] = Some(GenericLIRConformanceRequirement {
                id: GenericLIRConformanceRequirementID::new(self.owner, index),
                generic: self.ensure_generic(generic),
                proposition: self.lower_proposition(requirement.proposition()),
                source_span: Some(requirement.source_span()),
            });
        }
    }

    fn populate_constructors(&mut self) {
        for (index, key) in self.constructor_keys.clone().into_iter().enumerate() {
            if self.constructors[index].is_some() {
                continue;
            }
            let constructor = self
                .program
                .protocols()
                .constructor(key)
                .expect("constructor arena key resolves")
                .clone();
            let signature = self.protocol_signature(key);
            assert_eq!(signature.parameters().len(), constructor.parameter_count());
            let DeclContentKind::Generic(generic) =
                self.content(constructor.declaration().content()).kind()
            else {
                panic!("a protocol constructor is introduced by generic content")
            };
            let protocol_content = generic.inner_content();
            let DeclContentKind::Protocol(protocol) = self.content(protocol_content).kind() else {
                panic!("registered protocol constructor wraps protocol content")
            };
            let this_content = self.binding(protocol.this_parameter()).outermost_content();
            assert_eq!(
                constructor.requirements().len(),
                protocol.requirements().len()
            );
            self.constructors[index] = Some(GenericLIRProtocolConstructor {
                id: GenericLIRProtocolConstructorID::new(self.owner, index),
                declaration: self.ensure_content(protocol_content),
                this_parameter: self.ensure_binder(this_content),
                requirements: constructor
                    .requirements()
                    .iter()
                    .map(|content| self.ensure_protocol_requirement(*content))
                    .collect(),
            });
        }
    }

    fn populate_protocol_requirements(&mut self) {
        for (index, key) in self
            .protocol_requirement_keys
            .clone()
            .into_iter()
            .enumerate()
        {
            if self.protocol_requirements[index].is_some() {
                continue;
            }
            let mut callable = key;
            loop {
                match self.content(callable).kind() {
                    DeclContentKind::Generic(generic) => callable = generic.inner_content(),
                    DeclContentKind::FunctionRequirement(_) => break,
                    _ => unreachable!(
                        "protocol requirement arena keys exposed callable requirement chains"
                    ),
                }
            }
            let DeclContentKind::FunctionRequirement(requirement) = self.content(callable).kind()
            else {
                unreachable!("the loop stops at callable requirement content")
            };
            let requirement = requirement.clone();
            let parameters = requirement
                .parameters()
                .iter()
                .map(|binding| {
                    let content = self.binding(*binding).outermost_content();
                    self.ensure_content(content)
                })
                .collect();
            self.protocol_requirements[index] = Some(GenericLIRProtocolRequirement {
                id: GenericLIRProtocolRequirementID::new(self.owner, index),
                exposed_declaration: self.ensure_content(key),
                declaration: self.ensure_content(callable),
                protocol: self.ensure_constructor_for_protocol(requirement.protocol_content()),
                parameters,
                source_span: self.span_for_content(key),
            });
        }
    }

    fn populate_implementations(&mut self) {
        for (index, key) in self.implementation_keys.clone().into_iter().enumerate() {
            if self.implementations[index].is_some() {
                continue;
            }
            let DeclContentKind::Implementation(implementation) = self.content(key).kind() else {
                unreachable!("implementation arena keys implementation content")
            };
            let implementation = implementation.clone();
            let direct_members = implementation
                .direct_members()
                .iter()
                .map(|binding| {
                    let content = self.binding(*binding).outermost_content();
                    self.ensure_content(content)
                })
                .collect();
            self.implementations[index] = Some(GenericLIRImplementation {
                id: GenericLIRImplementationID::new(self.owner, index),
                kind: match implementation.kind() {
                    ImplementationKind::Plain => GenericLIRImplementationKind::Plain,
                    ImplementationKind::Conformance => GenericLIRImplementationKind::Conformance,
                },
                declaration: self.ensure_content(key),
                direct_members,
            });
        }
    }

    fn populate_functions(&mut self) {
        let linkage_stems = self.linkage_stems();
        let mut index = 0;
        while index < self.function_keys.len() {
            if self.functions[index].is_none() {
                let function = self
                    .program
                    .function_definition(self.function_keys[index])
                    .expect("preindexed callable template has a checked body")
                    .clone();
                self.functions[index] = Some(
                    self.lower_function(
                        GenericLIRFunctionID::new(self.owner, index),
                        &function,
                        linkage_stems
                            .get(&self.function_keys[index])
                            .expect("every preindexed function receives a linkage stem"),
                    ),
                );
            }
            index += 1;
        }
    }

    fn lower_function(
        &mut self,
        id: GenericLIRFunctionID,
        function: &HIRFunction,
        linkage_stem: &str,
    ) -> GenericLIRFunction {
        self.ensure_reference(function.declaration());
        let normalization = self.normalization(function.declaration().substitutions());
        let return_type = self.lower_checked_type(function.return_type(), &normalization);
        let declaration = self.ensure_content(function.declaration_content());
        let mut function_builder = GenericLIRFunctionBuilder::new(
            id,
            declaration,
            Some(function.span()),
            linkage_stem.to_owned(),
            lower_callable_effects(function.effects()),
            return_type,
        );
        let mut parameter_values = HashMap::new();
        for parameter in function.parameters() {
            let declaration = self.ensure_reference(parameter.declaration());
            let type_ = self.lower_checked_type(parameter.checked_type(), &normalization);
            let value = function_builder
                .append_function_parameter(declaration, type_)
                .expect("runtime parameters precede generic LIR block allocation");
            assert!(parameter_values
                .insert(parameter.declaration(), value)
                .is_none());
        }
        let entry_block =
            function_builder.create_block(Some("entry".to_owned()), Some(function.body().span()));
        function_builder
            .select_entry_block(entry_block)
            .expect("the freshly allocated entry block is selected exactly once");
        CheckedFunctionCFGLowerer::new(
            id,
            function_builder,
            entry_block,
            function.declaration(),
            function.exit_target(),
            normalization,
            parameter_values,
        )
        .lower_and_seal(function.body(), function.completion(), self)
    }

    fn linkage_stems(&self) -> HashMap<DeclContentID, String> {
        let functions = self
            .function_keys
            .iter()
            .map(|content| {
                (
                    *content,
                    self.program
                        .function_definition(*content)
                        .expect("preindexed function body resolves"),
                )
            })
            .collect::<Vec<_>>();
        let eligible_main = functions
            .iter()
            .filter(|(content, function)| {
                self.direct_module_functions.contains(content)
                    && function.name() == "main"
                    && function.parameters().is_empty()
                    && function.return_type() == self.program.types().int32()
            })
            .map(|(content, _)| *content)
            .collect::<Vec<_>>();
        let mut ordinals = HashMap::<&str, usize>::new();
        functions
            .into_iter()
            .map(|(content, function)| {
                let ordinal = ordinals.entry(function.name()).or_default();
                let stem = if eligible_main.as_slice() == [content] {
                    "main".to_owned()
                } else {
                    encoded_linkage_stem(function.name(), *ordinal)
                };
                *ordinal += 1;
                (content, stem)
            })
            .collect()
    }

    // A generic-LIR type is itself a typed compile-time term. Concrete
    // universes stop classifier recursion through `UniverseSuccessor`.
    fn lower_checked_type(
        &mut self,
        checked: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> GenericLIRType {
        assert!(
            !checked.contains_error(),
            "poisoned checked types cannot enter generic LIR"
        );
        let normal = self
            .program
            .compile_time_normalizer()
            .normalize(checked.as_compile_time_term(), environment)
            .expect("checked type normalization succeeds");
        self.lower_normalized_type(&normal, checked, environment)
    }

    fn lower_normalized_type(
        &mut self,
        normal: &CompileTimeNormalForm,
        hint: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> GenericLIRType {
        if let CompileTimeNormalForm::Concrete(value) = normal {
            if let Some(type_id) = value.as_type_value() {
                return GenericLIRType::new(self.lower_type_value(type_id));
            }
        }
        let classifier = self
            .program
            .types()
            .most_specific_type_of(hint)
            .expect("checked type classifier resolves");
        let normal_classifier = self
            .program
            .compile_time_normalizer()
            .normalize(classifier.as_compile_time_term(), environment)
            .expect("checked type classifier normalizes");
        let classifier = self.lower_normalized_type(&normal_classifier, classifier, environment);
        GenericLIRType::new(self.lower_normal(normal, classifier))
    }

    fn lower_type_value(&mut self, id: TypeID) -> GenericLIRCompileTimeTermID {
        match self
            .program
            .types()
            .data(id)
            .expect("concrete type belongs to checked program")
        {
            TypeData::Error => panic!("poisoned type cannot enter generic LIR"),
            TypeData::Universe(level) => self.intern_term(
                GenericLIRCompileTimeTermType::UniverseSuccessor(level.value()),
                GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::Universe(
                    level.value(),
                )),
            ),
            TypeData::Builtin(builtin) => {
                let descriptor = match builtin {
                    BuiltinType::Type | BuiltinType::Protocol => {
                        GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                            self.universe_term(2),
                        ))
                    }
                    _ => GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                        self.builtin_term(GenericLIRBuiltinType::Type),
                    )),
                };
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                        lower_builtin(builtin),
                    )),
                )
            }
            TypeData::ProtocolProposition(proposition) => {
                let proposition = self.lower_proposition(proposition);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Protocol),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::ProtocolProposition(proposition),
                    ),
                )
            }
            TypeData::Function(function_type) => {
                // Function types are compile-time structure even when their
                // component types retain generic binders. Lowering those
                // children recursively keeps substitution visible to the LIR
                // planner; it does not introduce a runtime callable value.
                //
                let function_type = self
                    .program
                    .types()
                    .function_type(function_type)
                    .expect("function-type data belongs to the checked program");
                let parameters = function_type
                    .parameters()
                    .iter()
                    .map(|parameter| GenericLIRFunctionTypeParameter {
                        external_label: parameter.external_label().map(str::to_owned),
                        type_: GenericLIRType::new(
                            self.lower_type_value(parameter.checked_type().type_id()),
                        ),
                    })
                    .collect();
                let result_type = GenericLIRType::new(
                    self.lower_type_value(function_type.result_type().type_id()),
                );
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::FunctionType {
                        parameters,
                        effects: lower_callable_effects(function_type.effects()),
                        result_type,
                    },
                )
            }
            TypeData::TargetPointer(pointer) => unreachable!(
                "generic-LIR readiness rejects every executable use of {} before type lowering",
                pointer.constructor().qualified_name(),
            ),
            TypeData::RigidParameterType(reference) => {
                let reference = self.lower_binder_reference(reference);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(descriptor, GenericLIRCompileTimeTermKind::Binder(reference))
            }
            TypeData::Struct(structure) => {
                let structure = self.ensure_struct(structure);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::NominalStructType(structure),
                    ),
                )
            }
            TypeData::TargetCarrier(carrier) => {
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::TargetCarrierType(lower_target_carrier(carrier)),
                    ),
                )
            }
        }
    }

    fn universe_term(&mut self, level: u32) -> GenericLIRCompileTimeTermID {
        self.intern_term(
            GenericLIRCompileTimeTermType::UniverseSuccessor(level),
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::Universe(level)),
        )
    }

    fn builtin_term(&mut self, builtin: GenericLIRBuiltinType) -> GenericLIRCompileTimeTermID {
        let checked = match builtin {
            GenericLIRBuiltinType::Type => self.program.types().type_classifier(),
            GenericLIRBuiltinType::Protocol => self.program.types().protocol_classifier(),
            GenericLIRBuiltinType::Unit => self.program.types().unit(),
            GenericLIRBuiltinType::Bool => self.program.types().bool_type(),
            GenericLIRBuiltinType::Int => self.program.types().int(),
            GenericLIRBuiltinType::Int32 => self.program.types().int32(),
        };
        self.lower_type_value(checked.type_id())
    }

    fn builtin_from_checked(&self, checked: CheckedTypeTerm) -> GenericLIRBuiltinType {
        let TypeData::Builtin(builtin) = self
            .program
            .types()
            .data(checked.type_id())
            .expect("builtin declaration type resolves")
        else {
            panic!("builtin content denotes builtin type")
        };
        lower_builtin(builtin)
    }

    fn lower_normal(
        &mut self,
        normal: &CompileTimeNormalForm,
        expected_type: GenericLIRType,
    ) -> GenericLIRCompileTimeTermID {
        if let CompileTimeNormalForm::Concrete(value) = normal {
            if let Some(type_id) = value.as_type_value() {
                return self.lower_type_value(type_id);
            }
        }
        let kind = match normal {
            CompileTimeNormalForm::Concrete(value) => {
                GenericLIRCompileTimeTermKind::Concrete(self.lower_concrete(*value, expected_type))
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(reference)) => {
                GenericLIRCompileTimeTermKind::Binder(self.lower_binder_reference(*reference))
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic,
                arguments,
            }) => GenericLIRCompileTimeTermKind::IntrinsicApplication {
                intrinsic: match intrinsic {
                    CompileTimeIntrinsic::IntegerAdd => GenericLIRCompileTimeIntrinsic::AddInteger,
                },
                arguments: arguments
                    .iter()
                    .map(|argument| self.lower_normal(argument, expected_type))
                    .collect(),
            },
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => GenericLIRCompileTimeTermKind::Specialization {
                declaration: self.lower_declaration_reference(*declaration),
                arguments: self.lower_generic_arguments(*declaration, arguments),
            },
            CompileTimeNormalForm::Poisoned { .. } => {
                panic!("poisoned normal form cannot enter generic LIR")
            }
        };
        self.intern_term(GenericLIRCompileTimeTermType::Known(expected_type), kind)
    }

    fn lower_concrete(
        &mut self,
        value: ConcreteValue,
        expected_type: GenericLIRType,
    ) -> GenericLIRConcreteValue {
        assert!(
            value.as_type_value().is_none(),
            "concrete type values use the type lowering path"
        );
        if let Some((_, bit_width, value)) = value.as_signed_integer() {
            return GenericLIRConcreteValue::SignedInteger {
                type_: expected_type,
                bit_width,
                value,
            };
        }
        if let Some(constructor) = value.as_protocol_constructor() {
            return GenericLIRConcreteValue::ProtocolConstructor(
                self.ensure_constructor(constructor),
            );
        }
        if let Some(witness) = value.as_conformance_witness() {
            return GenericLIRConcreteValue::ConformanceWitness(self.lower_witness(witness));
        }
        unreachable!("semantic concrete values have exhaustive public projections")
    }

    fn intern_term(
        &mut self,
        type_descriptor: GenericLIRCompileTimeTermType,
        kind: GenericLIRCompileTimeTermKind,
    ) -> GenericLIRCompileTimeTermID {
        let key = (type_descriptor, kind);
        if let Some(id) = self.term_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIRCompileTimeTermID::new(self.owner, self.terms.len());
        self.terms.push(GenericLIRCompileTimeTerm {
            id,
            type_descriptor,
            kind: key.1.clone(),
        });
        self.term_ids.insert(key, id);
        id
    }

    /// Argument types are interpreted left-to-right under a normalization
    /// overlay containing every earlier argument in the dependent telescope.
    fn lower_generic_arguments(
        &mut self,
        generic: DeclRef,
        arguments: &[CompileTimeNormalForm],
    ) -> Vec<GenericLIRCompileTimeTermID> {
        let shape = self.generic_shape(generic);
        self.lower_arguments_for_parameters(generic, &shape.parameters, arguments)
    }

    fn lower_arguments_for_parameters(
        &mut self,
        owner: DeclRef,
        parameters: &[lace_sema::GenericParameterSignature],
        arguments: &[CompileTimeNormalForm],
    ) -> Vec<GenericLIRCompileTimeTermID> {
        assert_eq!(arguments.len(), parameters.len());
        let mut normalization = self.normalization(owner.substitutions());
        let mut lowered = Vec::with_capacity(arguments.len());
        for (parameter, argument) in parameters.iter().zip(arguments) {
            let expected = self.lower_checked_type(parameter.declared_type(), &normalization);
            lowered.push(self.lower_normal(argument, expected));
            normalization =
                normalization.with_substitution(parameter.declaration(), argument.clone());
        }
        lowered
    }

    fn lower_binder_reference(&mut self, reference: DeclRef) -> GenericLIRBinderReference {
        self.ensure_reference(reference);
        GenericLIRBinderReference::new(
            self.ensure_binder(reference.content()),
            self.ensure_environment(reference.substitutions()),
        )
    }

    fn lower_declaration_reference(
        &mut self,
        reference: DeclRef,
    ) -> GenericLIRDeclarationReference {
        GenericLIRDeclarationReference::new(
            self.ensure_reference(reference),
            self.ensure_environment(reference.substitutions()),
        )
    }

    fn lower_evidence(&mut self, evidence: ConformanceEvidence) -> GenericLIREvidence {
        match evidence {
            ConformanceEvidence::Abstract(reference) => {
                let generic = reference.generic();
                self.ensure_reference(generic);
                let signature = self
                    .program
                    .generic_signature(generic)
                    .expect("abstract evidence owner signature resolves");
                assert!(reference.ordinal() < signature.requirements().len());
                GenericLIREvidence::Abstract(GenericLIRConformanceRequirementReference::new(
                    self.ensure_requirement((generic.content(), reference.ordinal())),
                    self.ensure_environment(generic.substitutions()),
                ))
            }
            ConformanceEvidence::Concrete(witness) => {
                GenericLIREvidence::Concrete(self.lower_witness(witness))
            }
        }
    }

    fn lower_proposition(&mut self, key: ProtocolPropositionID) -> GenericLIRProtocolPropositionID {
        if let Some(id) = self.semantic_propositions.get(&key).copied() {
            return id;
        }
        let proposition = self
            .program
            .protocols()
            .proposition(key)
            .expect("proposition resolves")
            .clone();
        let semantic_constructor = self
            .program
            .protocols()
            .constructor(proposition.constructor())
            .expect("proposition constructor resolves")
            .clone();
        assert_eq!(
            proposition.arguments().len(),
            semantic_constructor.parameter_count()
        );
        let constructor = self.ensure_constructor(proposition.constructor());
        let signature = self.protocol_signature(proposition.constructor()).clone();
        let arguments = self.lower_arguments_for_parameters(
            signature.declaration(),
            signature.parameters(),
            proposition.arguments(),
        );
        let structural = (constructor, arguments);
        let id = if let Some(id) = self.proposition_ids.get(&structural).copied() {
            id
        } else {
            let id = GenericLIRProtocolPropositionID::new(self.owner, self.propositions.len());
            self.propositions.push(GenericLIRProtocolProposition {
                id,
                constructor,
                arguments: structural.1.clone(),
            });
            self.proposition_ids.insert(structural, id);
            id
        };
        self.semantic_propositions.insert(key, id);
        id
    }

    fn lower_witness(&mut self, key: ConformanceWitnessID) -> GenericLIRConformanceWitnessID {
        if let Some(id) = self.semantic_witnesses.get(&key).copied() {
            return id;
        }
        let witness = self
            .program
            .protocols()
            .witness(key)
            .expect("witness resolves")
            .clone();
        let proposition_data = self
            .program
            .protocols()
            .proposition(witness.proposition())
            .expect("witness proposition resolves");
        let constructor = self
            .program
            .protocols()
            .constructor(proposition_data.constructor())
            .expect("witness constructor resolves");
        assert_eq!(
            witness.requirement_implementations().len(),
            constructor.requirements().len(),
            "a complete witness maps every constructor requirement exactly once"
        );
        for (mapping, required_content) in witness
            .requirement_implementations()
            .iter()
            .zip(constructor.requirements())
        {
            assert_eq!(
                mapping.requirement().content(),
                *required_content,
                "witness mappings preserve constructor requirement order without duplicates"
            );
        }
        let proposition = self.lower_proposition(witness.proposition());
        let declaration = witness.implementation();
        self.ensure_reference(declaration);
        let implementation = GenericLIRImplementationReference::new(
            self.ensure_implementation(declaration.content()),
            self.ensure_environment(declaration.substitutions()),
        );
        let requirements = witness
            .requirement_implementations()
            .iter()
            .copied()
            .map(|mapping| {
                GenericLIRRequirementWitness::new(
                    self.lower_declaration_reference(mapping.requirement()),
                    self.lower_requirement_implementation(mapping.implementation()),
                )
            })
            .collect::<Vec<_>>();
        let structural = (proposition, implementation, requirements);
        let id = if let Some(id) = self.witness_ids.get(&structural).copied() {
            id
        } else {
            let id = GenericLIRConformanceWitnessID::new(self.owner, self.witnesses.len());
            self.witnesses.push(GenericLIRConformanceWitness {
                id,
                proposition,
                implementation,
                requirements: structural.2.clone(),
            });
            self.witness_ids.insert(structural, id);
            id
        };
        self.semantic_witnesses.insert(key, id);
        id
    }

    fn lower_callable(&mut self, reference: DeclRef) -> GenericLIRCallableReference {
        self.ensure_reference(reference);
        let kind = self.content(reference.content()).kind().clone();
        match kind {
            DeclContentKind::Function(_) => {
                GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
                    self.ensure_function(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ))
            }
            DeclContentKind::KernelIntrinsic(intrinsic) => {
                GenericLIRCallableReference::KernelIntrinsic(lower_kernel(intrinsic.intrinsic()))
            }
            _ => panic!("checked executable selection denotes a function or kernel intrinsic"),
        }
    }

    /// Preserves a selected witness-table entry at its declaration boundary.
    ///
    /// Generic protocol requirements are satisfied by generic declaration
    /// wrappers, not by a function that can already be invoked. Runtime calls
    /// never take this path; their semantic callee is necessarily the inner
    /// function under a complete substitution environment.
    fn lower_requirement_implementation(
        &mut self,
        reference: DeclRef,
    ) -> GenericLIRRequirementImplementationReference {
        self.ensure_reference(reference);
        match self.content(reference.content()).kind().clone() {
            DeclContentKind::Function(_) => GenericLIRRequirementImplementationReference::Function(
                GenericLIRFunctionReference::new(
                    self.ensure_function(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ),
            ),
            DeclContentKind::Generic(_) => GenericLIRRequirementImplementationReference::Generic(
                GenericLIRGenericReference::new(
                    self.ensure_generic(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ),
            ),
            DeclContentKind::KernelIntrinsic(intrinsic) => {
                GenericLIRRequirementImplementationReference::KernelIntrinsic(lower_kernel(
                    intrinsic.intrinsic(),
                ))
            }
            _ => panic!("checked requirement implementation denotes executable content"),
        }
    }

    /// Protocol checking owns interface telescopes, while ordinary generic
    /// declarations own `GenericSignature` facts. This adapter preserves the
    /// shared LIR concept without requiring either semantic query to fabricate
    /// the other fact kind.
    fn generic_shape(&self, reference: DeclRef) -> GenericShape {
        if let Some(signature) = self.program.generic_signature(reference) {
            return generic_shape_from_signature(signature);
        }

        let DeclContentKind::Generic(generic) = self.content(reference.content()).kind() else {
            panic!("a generic LIR template starts from semantic generic content")
        };
        let inner = self
            .program
            .declarations()
            .select_content_under_substitutions(generic.inner_content(), reference.substitutions())
            .expect("generic inner content shares its wrapper environment");
        match self.content(inner.content()).kind() {
            DeclContentKind::Protocol(_) => {
                let constructor = self
                    .program
                    .protocols()
                    .constructor_for_declaration(reference)
                    .expect("checked protocol generic has a registered constructor");
                let signature = self.protocol_signature(constructor);
                let written_parameter_count = signature
                    .parameters()
                    .iter()
                    .filter(|parameter| {
                        !matches!(
                            self.binding(parameter.binding()).origin(),
                            DeclOrigin::Synthesized(_)
                        )
                    })
                    .count();
                GenericShape {
                    parameters: signature.parameters().to_vec(),
                    written_parameter_count,
                    requirements: Vec::new(),
                    inner,
                }
            }
            DeclContentKind::FunctionRequirement(requirement) => {
                let protocol_content = self.content(requirement.protocol_content());
                let protocol_generic = protocol_content
                    .outer_content()
                    .expect("a function requirement's protocol has a generic wrapper");
                let protocol_reference = self.definition_reference(protocol_generic);
                let constructor = self
                    .program
                    .protocols()
                    .constructor_for_declaration(protocol_reference)
                    .expect("a checked requirement's protocol constructor resolves");
                let local = self
                    .protocol_signature(constructor)
                    .requirements()
                    .iter()
                    .find_map(|requirement| {
                        let contract = requirement.contract();
                        (contract.exposed_declaration().content() == reference.content())
                            .then(|| contract.local_generic_signature())
                            .flatten()
                    })
                    .expect("a generic requirement retains its protocol-owned local telescope");
                generic_shape_from_signature(local)
            }
            _ => panic!(
                "generic templates without standalone signature facts are protocols or protocol requirements"
            ),
        }
    }

    /// Finds all executable dependencies before assigning any body instructions.
    /// The work list grows when a body references a prelude or implementation
    /// member, which preserves forward calls and gives linkage naming the whole
    /// reachable template set.
    fn discover_function_references(&mut self) {
        let mut index = 0;
        while index < self.function_keys.len() {
            let function = self
                .program
                .function_definition(self.function_keys[index])
                .expect("preindexed function has checked HIR")
                .clone();
            self.discover_block(function.body());
            if let HIRFunctionCompletion::ImplicitUnitReturn(completion) = function.completion() {
                self.discover_expression(completion.expression());
            }
            index += 1;
        }
    }

    /// Discovers every executable dependency in source evaluation order.
    ///
    /// A conditional contributes every structurally reachable alternative to
    /// the program closure even though a runtime execution selects only one.
    /// Conditions precede their true bodies, later conditions remain on the
    /// preceding false path, and a final else follows all condition-bearing
    /// arms. This traversal fixes deterministic declaration discovery without
    /// rechecking Bool conversion, lexical scope, or structural flow.
    fn discover_block(&mut self, block: &HIRBlock) {
        for statement in block.statements() {
            match statement {
                HIRStatement::Expression(statement) => {
                    self.discover_expression(statement.expression())
                }
                HIRStatement::Binding(binding) => self.discover_expression(binding.initializer()),
                HIRStatement::Assignment(assignment) => {
                    self.discover_place(assignment.destination());
                    self.discover_expression(assignment.value())
                }
                HIRStatement::Conditional(conditional) => {
                    for arm in conditional.arms() {
                        self.discover_expression(arm.condition());
                        self.discover_block(arm.body());
                    }
                    if let Some(else_block) = conditional.else_block() {
                        self.discover_block(else_block);
                    }
                }
                HIRStatement::While(loop_statement) => {
                    self.discover_expression(loop_statement.condition());
                    self.discover_block(loop_statement.body());
                }
                HIRStatement::Return(returned) => self.discover_expression(returned.expression()),
                HIRStatement::ScrapReference(scrap) => {
                    for body in scrap.definition_bodies() {
                        self.discover_block(body);
                    }
                }
            }
        }
    }

    fn discover_expression(&mut self, expression: &HIRExpression) {
        match expression {
            HIRExpression::Error(_)
            | HIRExpression::Unit(_)
            | HIRExpression::BooleanLiteral(_)
            | HIRExpression::IntegerLiteral(_) => {}
            HIRExpression::PlaceRead(read) => self.discover_place(read.place()),
            HIRExpression::ParameterReference(reference) => {
                self.ensure_reference(reference.declaration());
            }
            HIRExpression::Call(call) => {
                self.lower_callable(call.callee());
                for argument in call.arguments() {
                    self.discover_expression(argument);
                }
            }
            HIRExpression::StructConstruction(construction) => {
                self.ensure_struct(construction.constructor().owner());
                for initializer in construction.initializers() {
                    self.lower_struct_field(initializer.field());
                    self.discover_expression(initializer.value());
                }
            }
            HIRExpression::StoredFieldProjection(projection) => {
                self.lower_struct_field(projection.field());
                self.discover_expression(projection.base());
            }
            HIRExpression::Coercion(coercion) => {
                self.discover_expression(coercion.operand());
                if let TypeConvertibilityWitness::UserDefined(witness) = coercion.witness() {
                    self.lower_witness(witness.conformance_witness());
                    self.lower_requirement_implementation(
                        witness.requirement_implementation().implementation(),
                    );
                }
            }
        }
    }

    /// Discovers nominal identities retained by a local-rooted field path.
    fn discover_place(&mut self, place: &HIRPlace) {
        if let HIRPlace::StoredField(place) = place {
            for projection in place.projections() {
                self.lower_struct_field(projection.field());
            }
        }
    }

    fn normalization(&self, environment: SubstitutionEnvironmentID) -> NormalizationEnvironment {
        self.program
            .compile_time_normalizer()
            .environment_for(environment)
            .expect("checked substitution environment belongs to this program")
    }

    fn protocol_signature(&self, constructor: ProtocolConstructorID) -> &ProtocolSignature {
        let record = self
            .program
            .semantic_database()
            .record(SemanticQuery::ProtocolSignature(constructor))
            .expect("checked protocol constructor retains its completed signature");
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            unreachable!("a protocol-signature query stores its matching fact")
        };
        signature
    }

    /// Selects declaration metadata in its canonical definition environment.
    ///
    /// An occurrence can reach the same nested template through many enclosing
    /// applications. Those occurrence environments belong exclusively on LIR
    /// references and substitution frames: using the first one discovered to
    /// lower the template would make traversal order specialize its binders and
    /// signature. Semantic definition contracts use the unique empty
    /// environment—either as a standalone generic-signature key or as part of
    /// the owning protocol contract—and preserve lexically outer rigid binders
    /// inside their terms. That environment is therefore the stable context
    /// for all declaration-shaped metadata.
    fn definition_reference(&self, content: DeclContentID) -> DeclRef {
        let empty = self
            .program
            .compile_time_normalizer()
            .empty_environment()
            .base();
        self.program
            .declarations()
            .select_content_under_substitutions(content, empty)
            .expect("preindexed content belongs to this checked program")
    }
    fn binding(&self, id: DeclBindingID) -> &lace_sema::DeclBinding {
        self.program
            .declarations()
            .binding(id)
            .expect("preindexed binding resolves")
    }
    fn content(&self, id: DeclContentID) -> &lace_sema::DeclContent {
        self.program
            .declarations()
            .content(id)
            .expect("preindexed content resolves")
    }
    fn span_for_content(&self, content: DeclContentID) -> Option<Span> {
        self.program
            .declarations()
            .diagnostic_span_for_binding(self.content(content).binding())
    }
}

/// Encodes one source spelling and same-spelling ordinal as an injective symbol.
///
/// Full UTF-8 bytes avoid hash collisions and keep arbitrary symbolic operator
/// names out of backend-specific identifier grammars. Encoding every non-entry
/// callable, rather than only punctuation, also prevents an ordinary source
/// identifier from impersonating the escape chosen for an operator. The sole
/// unmangled spelling is the separately validated hosted entry point `main`.
fn encoded_linkage_stem(name: &str, ordinal: usize) -> String {
    use std::fmt::Write as _;

    let mut encoded = format!("lace_fn_n{}_", name.len());
    for byte in name.as_bytes() {
        write!(&mut encoded, "{byte:02x}").expect("writing to a String cannot fail");
    }
    write!(&mut encoded, "_o{ordinal}").expect("writing to a String cannot fail");
    encoded
}

fn hir_reference(declaration: &HIRDeclaration) -> DeclRef {
    match declaration {
        HIRDeclaration::Function(function) => function.declaration(),
        HIRDeclaration::Generic(generic) => generic.declaration(),
    }
}

fn lower_synthesized_role(role: SynthesizedDeclRole) -> GenericLIRSynthesizedBindingRole {
    match role {
        SynthesizedDeclRole::InterfaceThisParameter => {
            GenericLIRSynthesizedBindingRole::InterfaceThisParameter
        }
        SynthesizedDeclRole::ArgumentPositionSomeTypeParameter { parameter_ordinal } => {
            GenericLIRSynthesizedBindingRole::ArgumentPositionSomeTypeParameter {
                parameter_ordinal,
            }
        }
    }
}

fn lower_builtin(builtin: BuiltinType) -> GenericLIRBuiltinType {
    match builtin {
        BuiltinType::Bool => GenericLIRBuiltinType::Bool,
        BuiltinType::Int => GenericLIRBuiltinType::Int,
        BuiltinType::Int32 => GenericLIRBuiltinType::Int32,
        BuiltinType::Protocol => GenericLIRBuiltinType::Protocol,
        BuiltinType::Type => GenericLIRBuiltinType::Type,
        BuiltinType::Unit => GenericLIRBuiltinType::Unit,
    }
}

/// Rehomes target identity without copying target-description layout facts.
fn lower_target_carrier(carrier: TargetCarrier) -> GenericLIRTargetCarrier {
    match carrier {
        TargetCarrier::CInt => GenericLIRTargetCarrier::CInt,
        TargetCarrier::CSize => GenericLIRTargetCarrier::CSize,
        TargetCarrier::CRawPointer => GenericLIRTargetCarrier::CRawPointer,
        TargetCarrier::POSIXSSize => GenericLIRTargetCarrier::POSIXSSize,
    }
}

/// Preserves stored-field replacement semantics across the IR boundary.
///
fn lower_stored_field_mutability(
    mutability: StoredFieldMutability,
) -> GenericLIRStoredFieldMutability {
    match mutability {
        StoredFieldMutability::Immutable => GenericLIRStoredFieldMutability::Immutable,
        StoredFieldMutability::Mutable => GenericLIRStoredFieldMutability::Mutable,
    }
}

fn lower_kernel(intrinsic: KernelIntrinsic) -> GenericLIRKernelIntrinsic {
    match intrinsic {
        KernelIntrinsic::WidenInt32ToInt => GenericLIRKernelIntrinsic::WidenInt32ToInt,
        KernelIntrinsic::CheckedAddInt32 => GenericLIRKernelIntrinsic::CheckedAddInt32,
        KernelIntrinsic::CheckedSubtractInt32 => GenericLIRKernelIntrinsic::CheckedSubtractInt32,
        KernelIntrinsic::CheckedMultiplyInt32 => GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
        KernelIntrinsic::SignedLessThanInt32 => GenericLIRKernelIntrinsic::SignedLessThanInt32,
    }
}

fn complete<T>(arena: Vec<Option<T>>, name: &str) -> Vec<T> {
    arena
        .into_iter()
        .map(|item| item.unwrap_or_else(|| panic!("every preindexed {name} is populated")))
        .collect()
}
