//! Checked-program to generic-LIR identity translation.
//!
//! # Problem
//!
//! Checked HIR still names declarations, types, specialization frames, and
//! witnesses in semantic arenas. A backend-independent IR cannot borrow those
//! arenas or reconstruct their decisions later: doing so would make lowering
//! repeat lookup, inference, overload resolution, or conformance search. The
//! translation must instead copy both complete admitted metadata inventories
//! and the complete reachable executable meaning into one new owner. Within
//! the executable graph it must also preserve the distinction between
//! declaration templates and references to those templates under substitutions.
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
//! [`lower_checked_program`] first consults semantic runtime readiness for
//! concrete non-generic structs. Nominal definitions then cross as one source
//! inventory each.
//! Direct definitions retain a closed canonical type; generic structs and enums
//! retain one binder-bearing template whose eventual runtime shape depends on
//! the exact application selected by a reachable use.
//! Enum construction and exact-case payload bindings cross through
//! owner-qualified case and slot identities, while every SSA value preserves
//! the direct or applied enum type needed to interpret those source identities.
//! Switch edges distinguish existing SSA values from payload values produced by
//! selecting one exact case. The specialization planner owns later closed-shape
//! and physical-readiness judgments. The authenticated `Core.Byte` scalar
//! crosses as a closed target-independent logical term, while target carriers
//! and pointers likewise enter generic LIR losslessly so planning can close
//! them without consulting semantic arenas. Admitted structs then enter a
//! two-phase translation: every nominal identity is reserved before any checked
//! field type is lowered, and complete definitions are populated afterward.
//!
//! Once preflight succeeds, [`Lowerer::lower`] makes inventory and graph
//! dependencies explicit as an atomic sequence:
//!
//! 1. reserve target and foreign metadata identities in their checked
//!    inventories, then populate target metadata needed by later type copying;
//! 2. reserve presentation roots, nominal identities, and all
//!    compiler-inventoried implementations without perturbing their established
//!    order with inert foreign declarations;
//! 3. join every foreign record to its ordinary Lace binding/declaration and
//!    copy its logical, source, linkage, and independently checked ABI views;
//! 4. discover the transitive executable-reference closure before linkage is
//!    assigned;
//! 5. populate declaration-shaped arenas to a fixed point;
//! 6. lower each function body once under its retained generic environment;
//! 7. populate any structure discovered while lowering bodies; and
//! 8. publish the completed graph and inert inventories through generic-LIR
//!    validation.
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
    CompileTimeIntrinsic, CompileTimeNormalForm, CompilerOperation, CompilerOperationID,
    ConcreteValue, ConformanceEvidence, ConformanceWitnessID, DeclBindingID, DeclContentID,
    DeclContentKind, DeclName, DeclOrigin, DeclRef, EnumCaseID, EnumCasePayloadSlotID,
    EnumDefinition, EnumID, EnvironmentModuleRole, FieldID, ForeignABIParameterProjection,
    ForeignABIResult, ForeignABIValueType, ForeignFunctionID, GenericConformanceRequirement,
    GenericParameterSignature, HIRArrayCountBase, HIRBlock, HIRCallArgument, HIRDeclaration,
    HIRExpression, HIRForeignByteRegionSource, HIRFunction, HIRFunctionCompletion, HIRPlace,
    HIRPlaceProjection, HIRStatement, ImplementationKind, KernelIntrinsic, NeutralCompileTimeTerm,
    NormalizationEnvironment, ParameterPassingMode, ProtocolConstructorID, ProtocolPropositionID,
    ProtocolSignature, ScalarBoundaryOperation, SemanticFact, SemanticQuery, StoredFieldMutability,
    StructDefinition, StructID, StructRuntimeReadiness, StructSignature, SubstitutionEnvironment,
    SubstitutionEnvironmentID, SynthesizedDeclRole, TargetCarrier, TargetPointerConstructorID,
    TypeConvertibilityWitness, TypeData, TypeID,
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

/// Rehomes the checked transfer category without inventing an address model.
///
fn lower_parameter_passing_mode(mode: ParameterPassingMode) -> LIRParameterPassingMode {
    match mode {
        ParameterPassingMode::Value => LIRParameterPassingMode::Value,
        ParameterPassingMode::Inout => LIRParameterPassingMode::Inout,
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

/// Returns diagnostics for checked constructs generic LIR cannot represent.
///
/// Struct readiness remains transitive: several enclosing structs may report
/// the same unsupported type contained by one terminal field. Structural
/// layers are transparent in the retained nominal field path, so the leaf need
/// not be the field's exact declared type. The terminal
/// [`lace_sema::FieldID`] is still the source fact that needs a remedy;
/// deduplicating that identity produces one diagnostic without discarding its
/// exact annotation or unsupported leaf.
///
fn generic_lir_readiness_diagnostics(program: &CheckedProgram) -> Vec<Diagnostic> {
    let mut diagnosed_terminal_fields = HashSet::new();
    let mut diagnosed_string_regions = Vec::new();
    let mut diagnostics = Vec::new();

    // `Core.String` deliberately stops at checked HIR in the static-literal
    // increment. Detect it before generic lowering reserves identities: that
    // keeps the HIR contract independently testable without silently choosing
    // the storage and ownership model assigned to the next increment. One
    // diagnostic per function is enough even when a signature and several
    // expressions all carry String.
    for (_, function) in program.function_definitions() {
        let signature_use = function
            .parameters()
            .iter()
            .find(|parameter| type_contains_core_string(program, parameter.checked_type()))
            .map(|parameter| parameter.span())
            .or_else(|| {
                type_contains_core_string(program, function.return_type())
                    .then_some(function.name_span())
            });
        let body_use = first_core_string_use_in_block(program, function.body());
        if let Some(span) = signature_use.or(body_use) {
            diagnostics.push(core_string_runtime_capability_diagnostic(span));
            diagnosed_string_regions.push(function.span());
        }
    }

    // Enum payloads do not participate in the struct-readiness closure below,
    // but their declaration types are lowered into the same generic inventory.
    // Reject String at the exact payload annotation for both rigid templates
    // and concrete enums so no later phase reaches an unrepresentable leaf.
    for definition in program.enums().definitions() {
        let signature = program
            .enum_signature(definition.id())
            .expect("every checked enum must retain one rigid source signature");
        for slot in signature
            .cases()
            .iter()
            .flat_map(|case| case.payload())
            .filter(|slot| type_contains_core_string(program, slot.checked_type()))
        {
            diagnosed_string_regions.push(slot.type_expression_span());
            diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    "generic LIR cannot yet represent `Core.String` in an enum payload",
                    Label::new(
                        slot.type_expression_span(),
                        "this payload type contains the deferred String runtime representation",
                    ),
                )
                .with_note(
                    "semantic checking accepted this type; this is a compiler capability limitation",
                ),
            );
        }
    }

    // Interface requirements are declaration contracts, not function bodies.
    // They can therefore be present in a complete checked program even when
    // no conformance witness or call has made their signature executable HIR.
    // Generic LIR nevertheless copies every reachable requirement contract, so
    // its preflight must inspect the protocol inventory directly. The precise
    // type-expression occurrence is retained separately from the canonical
    // contract and supplies the preferred source anchor.
    for (constructor, _) in program.protocols().constructors() {
        let signature = program
            .protocol_signature(constructor)
            .expect("every checked interface retains one healthy parametric signature");
        for requirement in signature.requirements() {
            let callable = requirement.contract().signature();
            let contains_string = callable
                .parameters()
                .iter()
                .any(|parameter| type_contains_core_string(program, parameter.checked_type()))
                || type_contains_core_string(program, callable.return_type());
            if !contains_string {
                continue;
            }

            let declaration = requirement.contract().exposed_declaration();
            let content = program
                .declarations()
                .content(declaration.content())
                .expect("a checked requirement declaration resolves");
            let declaration_span = program
                .declarations()
                .declaration_span_for_binding(content.binding())
                .expect("a source requirement retains its declaration span");
            let anchor = first_core_string_type_expression_within(program, declaration_span)
                .unwrap_or(declaration_span);
            diagnostics.push(core_string_runtime_capability_diagnostic(anchor));
            diagnosed_string_regions.push(declaration_span);
        }
    }

    for definition in program.structs().definitions() {
        let signature = program
            .struct_signature(definition.id())
            .expect("every checked struct must retain one rigid source signature");

        // Rigid generic templates intentionally defer ordinary runtime
        // readiness, but Core.String is a known capability gap independent of
        // their eventual arguments. Diagnose every direct structural route to
        // String now; the ordinary readiness path below will skip the same
        // terminal field for concrete structs.
        for field in signature
            .fields()
            .iter()
            .filter(|field| type_contains_core_string(program, field.checked_type()))
        {
            if !diagnosed_terminal_fields.insert(field.field()) {
                continue;
            }
            let stored_field = program
                .structs()
                .field(field.field())
                .expect("a checked struct signature names one indexed stored field");
            diagnosed_string_regions.push(stored_field.annotation_span());
            diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    "generic LIR cannot represent a runtime type contained by a struct field",
                    Label::new(
                        stored_field.annotation_span(),
                        "this field contains runtime type `Core.String`, which is outside the current generic-LIR runtime vocabulary",
                    ),
                )
                .with_note(
                    "semantic checking accepted this type; this is a compiler capability limitation",
                ),
            );
        }

        let content = program
            .declarations()
            .content(signature.declaration().content())
            .expect("a checked struct signature selects indexed inner content");
        let is_generic = content
            .outer_content()
            .and_then(|outer| program.declarations().content(outer))
            .is_some_and(|outer| matches!(outer.kind(), DeclContentKind::Generic(_)));
        if is_generic {
            // A rigid template is not itself a runtime layout. Its fields may
            // contain binders, unsupported leaves, or source recursion that
            // becomes finite or inert depending on reachable applications.
            // Generic-LIR validation proves the parametric shape; planning
            // later diagnoses only the closed instances that native execution
            // actually requests.
            //
            continue;
        }

        let readiness = program
            .struct_runtime_readiness(definition.id())
            .expect("every checked struct must retain runtime-readiness evidence");

        match readiness {
            StructRuntimeReadiness::Ready => {}
            StructRuntimeReadiness::DeferredGeneric => {
                unreachable!(
                    "generic struct templates were already deferred to specialization planning"
                )
            }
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
                diagnostics.push(Diagnostic::new(
                    Severity::Error,
                    "generic LIR cannot represent a runtime type contained by a struct field",
                    Label::new(
                        field.annotation_span(),
                        format!(
                            "this field contains runtime type `{unsupported_type}`, which is outside the current generic-LIR runtime vocabulary"
                        ),
                    ),
                )
                .with_note(
                    "semantic checking accepted this type; this is a compiler capability limitation",
                ));
            }
            StructRuntimeReadiness::Poisoned => {
                unreachable!(
                    "successful semantic output retained poisoned runtime readiness for struct `{}`",
                    definition.name()
                );
            }
        }
    }

    // Keep the capability boundary closed over declaration forms that do not
    // own one of the inventories above. Generic parameter types, implementation
    // targets, aliases, and future signature-bearing declarations all pass
    // through the source type-expression ledger. Existing region diagnostics
    // suppress duplicates, while the authenticated Core operation signatures
    // are compiler metadata rather than runtime values. Selecting only
    // outermost remaining occurrences prevents one nested type expression from
    // producing a cascade for each structural subexpression.
    let trusted_core_operation_regions = program
        .string_operations()
        .operations()
        .map(|operation| operation.signature_span())
        .collect::<Vec<_>>();
    let remaining_string_types = program
        .checked_type_expressions()
        .filter(|occurrence| {
            type_contains_core_string(program, occurrence.checked_type())
                && !diagnosed_string_regions
                    .iter()
                    .any(|region| span_contains(*region, occurrence.span()))
                && !trusted_core_operation_regions
                    .iter()
                    .any(|region| span_contains(*region, occurrence.span()))
        })
        .collect::<Vec<_>>();
    for occurrence in &remaining_string_types {
        let nested_in_another_occurrence = remaining_string_types.iter().any(|other| {
            other.span() != occurrence.span() && span_contains(other.span(), occurrence.span())
        });
        if nested_in_another_occurrence {
            continue;
        }
        diagnostics.push(core_string_runtime_capability_diagnostic(occurrence.span()));
    }

    diagnostics
}

/// Builds the one structured boundary diagnostic shared by String value sites.
fn core_string_runtime_capability_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::new(
        Severity::Error,
        "generic LIR cannot yet represent `Core.String` runtime values",
        Label::new(
            span,
            "this checked String use requires the deferred runtime storage model",
        ),
    )
    .with_note(
        "String literal decoding, type checking, and UTF-8 operation checking completed successfully",
    )
    .with_note(
        "native String storage and lowering are intentionally deferred to the next compiler increment",
    )
}

/// Finds the first String-bearing type occurrence inside one declaration.
fn first_core_string_type_expression_within(
    program: &CheckedProgram,
    declaration_span: Span,
) -> Option<Span> {
    program
        .checked_type_expressions()
        .filter(|occurrence| {
            span_contains(declaration_span, occurrence.span())
                && type_contains_core_string(program, occurrence.checked_type())
        })
        .min_by_key(|occurrence| occurrence.span().start().offset())
        .map(|occurrence| occurrence.span())
}

/// Reports lexical containment without conflating offsets from distinct files.
fn span_contains(outer: Span, inner: Span) -> bool {
    outer.source_id() == inner.source_id()
        && outer.start().offset() <= inner.start().offset()
        && outer.end().offset() >= inner.end().offset()
}

/// Finds String nested in a checked runtime type without assigning it layout.
///
/// Structural types and nominal specialization arguments are transparent for
/// this capability query. Pointer pointees also remain logical LIR type terms,
/// so they need the deferred String representation even though they do not
/// contribute by-value storage to an enclosing aggregate.
fn type_contains_core_string(program: &CheckedProgram, checked: CheckedTypeTerm) -> bool {
    fn visit(program: &CheckedProgram, type_id: TypeID, visited: &mut HashSet<TypeID>) -> bool {
        if !visited.insert(type_id) {
            return false;
        }
        match program.types().data(type_id) {
            Some(TypeData::CoreString) => true,
            Some(TypeData::Function(function)) => {
                let function = program
                    .types()
                    .function_type(function)
                    .expect("checked function-type data belongs to its program");
                function
                    .parameters()
                    .iter()
                    .any(|parameter| visit(program, parameter.checked_type().type_id(), visited))
                    || visit(program, function.result_type().type_id(), visited)
            }
            Some(TypeData::Tuple(tuple)) => {
                let tuple = program
                    .types()
                    .tuple_type(tuple)
                    .expect("checked tuple-type data belongs to its program");
                tuple
                    .elements()
                    .iter()
                    .any(|element| visit(program, element.type_id(), visited))
            }
            Some(TypeData::Array(array)) => {
                let array = program
                    .types()
                    .array_type(array)
                    .expect("checked Array data belongs to its program");
                visit(program, array.element().type_id(), visited)
            }
            Some(TypeData::TargetPointer(pointer)) => visit(program, pointer.pointee(), visited),
            Some(TypeData::Struct(structure)) => substitution_contains_core_string(
                program,
                structure.declaration().substitutions(),
                visited,
            ),
            Some(TypeData::Enum(enumeration)) => substitution_contains_core_string(
                program,
                enumeration.declaration().substitutions(),
                visited,
            ),
            Some(
                TypeData::Error
                | TypeData::Builtin(_)
                | TypeData::Universe(_)
                | TypeData::ProtocolProposition(_)
                | TypeData::CoreByte
                | TypeData::ForeignByteRegion(_)
                | TypeData::TargetCarrier(_)
                | TypeData::RigidParameterType(_),
            )
            | None => false,
        }
    }

    fn substitution_contains_core_string(
        program: &CheckedProgram,
        mut environment: SubstitutionEnvironmentID,
        visited: &mut HashSet<TypeID>,
    ) -> bool {
        loop {
            let frame = program
                .declarations()
                .substitution_environment(environment)
                .expect("checked type substitutions belong to their program");
            if frame.arguments().iter().any(|argument| {
                let CompileTimeNormalForm::Concrete(value) = argument else {
                    return false;
                };
                value
                    .as_type_value()
                    .is_some_and(|type_id| visit(program, type_id, visited))
            }) {
                return true;
            }
            let Some(parent) = frame.parent() else {
                return false;
            };
            environment = parent;
        }
    }

    visit(program, checked.type_id(), &mut HashSet::new())
}

/// Locates the first evaluated expression whose tree needs String lowering.
///
/// The traversal mirrors source evaluation structure and returns the narrowest
/// String-bearing expression available. Signature-only uses are handled by the
/// caller, while this walk catches local literals and String operands nested
/// under otherwise representable calls and projections.
fn first_core_string_use_in_block(program: &CheckedProgram, block: &HIRBlock) -> Option<Span> {
    for statement in block.statements() {
        let found = match statement {
            HIRStatement::Expression(statement) => {
                first_core_string_use_in_expression(program, statement.expression())
            }
            HIRStatement::Binding(binding) => {
                first_core_string_use_in_expression(program, binding.initializer())
            }
            HIRStatement::Assignment(assignment) => {
                first_core_string_use_in_place(program, assignment.destination())
                    .or_else(|| first_core_string_use_in_expression(program, assignment.value()))
            }
            HIRStatement::Conditional(conditional) => conditional
                .arms()
                .iter()
                .find_map(|arm| {
                    first_core_string_use_in_expression(program, arm.condition())
                        .or_else(|| first_core_string_use_in_block(program, arm.body()))
                })
                .or_else(|| {
                    conditional
                        .else_block()
                        .and_then(|body| first_core_string_use_in_block(program, body))
                }),
            HIRStatement::Match(matched) => {
                first_core_string_use_in_expression(program, matched.scrutinee()).or_else(|| {
                    matched
                        .arms()
                        .iter()
                        .find_map(|arm| first_core_string_use_in_block(program, arm.body()))
                })
            }
            HIRStatement::While(loop_statement) => {
                first_core_string_use_in_expression(program, loop_statement.condition())
                    .or_else(|| first_core_string_use_in_block(program, loop_statement.body()))
            }
            HIRStatement::Return(returned) => {
                first_core_string_use_in_expression(program, returned.expression())
            }
            HIRStatement::ScrapReference(scrap) => scrap
                .definition_bodies()
                .iter()
                .find_map(|body| first_core_string_use_in_block(program, body)),
        };
        if found.is_some() {
            return found;
        }
    }
    None
}

fn first_core_string_use_in_expression(
    program: &CheckedProgram,
    expression: &HIRExpression,
) -> Option<Span> {
    if type_contains_core_string(program, expression.checked_type()) {
        return Some(expression.span());
    }
    match expression {
        HIRExpression::Error(_)
        | HIRExpression::Unit(_)
        | HIRExpression::BooleanLiteral(_)
        | HIRExpression::IntegerLiteral(_)
        | HIRExpression::StringLiteral(_)
        | HIRExpression::ParameterReference(_) => None,
        HIRExpression::Coercion(coercion) => {
            first_core_string_use_in_expression(program, coercion.operand())
        }
        HIRExpression::PlaceRead(read) => first_core_string_use_in_place(program, read.place()),
        HIRExpression::StoredFieldProjection(projection) => {
            first_core_string_use_in_expression(program, projection.base())
        }
        HIRExpression::TupleElementProjection(projection) => {
            first_core_string_use_in_expression(program, projection.base())
        }
        HIRExpression::Call(call) => call.arguments().iter().find_map(|argument| match argument {
            HIRCallArgument::Value(value) => first_core_string_use_in_expression(program, value),
            HIRCallArgument::Inout(argument) => {
                first_core_string_use_in_place(program, argument.place())
            }
            HIRCallArgument::ForeignByteRegion(argument) => {
                let source_use = match argument.source() {
                    HIRForeignByteRegionSource::ReadOnlyArray(source) => {
                        first_core_string_use_in_expression(program, source)
                    }
                    HIRForeignByteRegionSource::MutableArray(source) => {
                        first_core_string_use_in_place(program, source.place())
                    }
                };
                source_use
                    .or_else(|| first_core_string_use_in_expression(program, argument.start()))
                    .or_else(|| first_core_string_use_in_expression(program, argument.count()))
            }
        }),
        HIRExpression::StructConstruction(construction) => {
            construction.initializers().iter().find_map(|initializer| {
                first_core_string_use_in_expression(program, initializer.value())
            })
        }
        HIRExpression::EnumCaseConstruction(construction) => {
            construction.initializers().iter().find_map(|initializer| {
                first_core_string_use_in_expression(program, initializer.value())
            })
        }
        HIRExpression::Tuple(tuple) => tuple
            .elements()
            .iter()
            .find_map(|element| first_core_string_use_in_expression(program, element)),
        HIRExpression::Array(array) => array
            .elements()
            .iter()
            .find_map(|element| first_core_string_use_in_expression(program, element)),
        HIRExpression::RepeatedArray(array) => {
            first_core_string_use_in_expression(program, array.element())
        }
        HIRExpression::ArrayCount(count) => match count.base() {
            HIRArrayCountBase::Value(base) => first_core_string_use_in_expression(program, base),
            HIRArrayCountBase::Place(place) => first_core_string_use_in_place(program, place),
        },
        HIRExpression::ArrayIndex(index) => {
            first_core_string_use_in_expression(program, index.base())
                .or_else(|| first_core_string_use_in_expression(program, index.index()))
        }
        HIRExpression::StringCodeUnitCount(count) => {
            first_core_string_use_in_expression(program, count.operand())
        }
        HIRExpression::StringCodeUnit(code_unit) => {
            first_core_string_use_in_expression(program, code_unit.operand())
                .or_else(|| first_core_string_use_in_expression(program, code_unit.index()))
        }
        HIRExpression::Match(matched) => {
            first_core_string_use_in_expression(program, matched.scrutinee()).or_else(|| {
                matched
                    .arms()
                    .iter()
                    .find_map(|arm| first_core_string_use_in_expression(program, arm.expression()))
            })
        }
    }
}

fn first_core_string_use_in_place(program: &CheckedProgram, place: &HIRPlace) -> Option<Span> {
    if type_contains_core_string(program, place.stored_type()) {
        return Some(place.span());
    }
    let HIRPlace::Projected(place) = place else {
        return None;
    };
    place.projections().iter().find_map(|projection| {
        projection
            .as_array_element()
            .and_then(|selection| first_core_string_use_in_expression(program, selection.index()))
    })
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
    target_carrier_declarations: Vec<Option<GenericLIRTargetCarrierDeclaration>>,
    target_pointer_constructor_declarations:
        Vec<Option<GenericLIRTargetPointerConstructorDeclaration>>,
    compiler_operation_declarations: Vec<Option<GenericLIRCompilerOperationDeclaration>>,
    foreign_function_declarations: Vec<Option<GenericLIRForeignFunctionDeclaration>>,
    modules: Vec<GenericLIRModule>,
    bindings: Vec<Option<GenericLIRBinding>>,
    declarations: Vec<Option<GenericLIRDeclaration>>,
    enum_definitions: Vec<Option<GenericLIREnumDefinition>>,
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
    enum_ids: HashMap<EnumID, GenericLIREnumID>,
    enum_keys: Vec<EnumID>,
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
    target_carrier_declaration_keys: Vec<(
        EnvironmentModuleRole,
        DeclRef,
        GenericLIRTargetCarrierDeclarationID,
    )>,
    target_pointer_constructor_ids:
        HashMap<TargetPointerConstructorID, GenericLIRTargetPointerConstructorDeclarationID>,
    target_pointer_constructor_declaration_keys: Vec<(
        EnvironmentModuleRole,
        TargetPointerConstructorID,
        GenericLIRTargetPointerConstructorDeclarationID,
    )>,
    compiler_operation_declaration_ids:
        HashMap<CompilerOperationID, GenericLIRCompilerOperationDeclarationID>,
    compiler_operation_declaration_keys: Vec<(
        EnvironmentModuleRole,
        CompilerOperationID,
        GenericLIRCompilerOperationDeclarationID,
    )>,
    foreign_function_declaration_ids:
        HashMap<ForeignFunctionID, GenericLIRForeignFunctionDeclarationID>,
    foreign_function_declaration_keys:
        Vec<(ForeignFunctionID, GenericLIRForeignFunctionDeclarationID)>,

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
            target_carrier_declarations: Vec::new(),
            target_pointer_constructor_declarations: Vec::new(),
            compiler_operation_declarations: Vec::new(),
            foreign_function_declarations: Vec::new(),
            modules: Vec::new(),
            bindings: Vec::new(),
            declarations: Vec::new(),
            enum_definitions: Vec::new(),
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
            enum_ids: HashMap::new(),
            enum_keys: Vec::new(),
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
            target_carrier_declaration_keys: Vec::new(),
            target_pointer_constructor_ids: HashMap::new(),
            target_pointer_constructor_declaration_keys: Vec::new(),
            compiler_operation_declaration_ids: HashMap::new(),
            compiler_operation_declaration_keys: Vec::new(),
            foreign_function_declaration_ids: HashMap::new(),
            foreign_function_declaration_keys: Vec::new(),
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
                target_description: self.program.target_description(),
                empty_environment: self.empty,
                target_carrier_declarations: complete(
                    self.target_carrier_declarations,
                    "target carrier declaration",
                ),
                target_pointer_constructor_declarations: complete(
                    self.target_pointer_constructor_declarations,
                    "target pointer constructor",
                ),
                compiler_operation_declarations: complete(
                    self.compiler_operation_declarations,
                    "compiler operation declaration",
                ),
                foreign_function_declarations: complete(
                    self.foreign_function_declarations,
                    "foreign function declaration",
                ),
                modules: self.modules,
                bindings: complete(self.bindings, "binding"),
                declarations: complete(self.declarations, "declaration"),
                enum_definitions: complete(self.enum_definitions, "enum definition"),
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

    /// Reserves every authenticated environment identity before lowering metadata types.
    ///
    /// Checked modules and each HIR kind already carry the only truthful order.
    /// Flattening that order independently for carriers, pointer constructors,
    /// and operations preserves it without inventing cross-kind source order.
    /// Reserving all pointer and operation slots up front also lets a recursive
    /// structural type refer to authenticated metadata that has not yet been
    /// populated, just as nominal declarations are reserved before fields.
    fn reserve_environment_metadata(&mut self) {
        let modules = self
            .program
            .module_inventory()
            .iter()
            .filter_map(|module| {
                let CheckedModuleProvenance::Environment(role) = module.provenance() else {
                    return None;
                };
                let hir = module
                    .hir()
                    .expect("ordinary environment modules retain checked HIR");
                Some((
                    role,
                    hir.target_carriers().to_vec(),
                    hir.target_pointer_constructors().to_vec(),
                    hir.compiler_operations()
                        .iter()
                        .map(|operation| operation.operation())
                        .collect::<Vec<_>>(),
                ))
            })
            .collect::<Vec<_>>();

        for (role, carriers, _, _) in &modules {
            for declaration in carriers {
                let id = GenericLIRTargetCarrierDeclarationID::new(
                    self.owner,
                    self.target_carrier_declarations.len(),
                );
                self.target_carrier_declaration_keys
                    .push((*role, *declaration, id));
                self.target_carrier_declarations.push(None);
            }
        }
        for (role, _, constructors, _) in &modules {
            for constructor in constructors {
                let id = GenericLIRTargetPointerConstructorDeclarationID::new(
                    self.owner,
                    self.target_pointer_constructor_declarations.len(),
                );
                assert!(
                    self.target_pointer_constructor_ids
                        .insert(*constructor, id)
                        .is_none(),
                    "checked HIR presents each target pointer constructor once",
                );
                self.target_pointer_constructor_declaration_keys
                    .push((*role, *constructor, id));
                self.target_pointer_constructor_declarations.push(None);
            }
        }
        for (role, _, _, operations) in modules {
            for operation in operations {
                if matches!(operation.operation(), CompilerOperation::String(_)) {
                    // Static String operations specialize into dedicated HIR.
                    // Their executable representation belongs to the same
                    // deferred storage increment as String values themselves,
                    // so publishing inert generic-LIR metadata here would
                    // falsely imply that this boundary can lower their types.
                    continue;
                }
                let id = GenericLIRCompilerOperationDeclarationID::new(
                    self.owner,
                    self.compiler_operation_declarations.len(),
                );
                assert!(
                    self.compiler_operation_declaration_ids
                        .insert(operation, id)
                        .is_none(),
                    "checked HIR presents each compiler operation exactly once",
                );
                self.compiler_operation_declaration_keys
                    .push((role, operation, id));
                self.compiler_operation_declarations.push(None);
            }
        }
    }

    /// Copies checked environment declarations into phase-owned, non-executable records.
    fn populate_environment_metadata(&mut self) {
        for (index, (role, declaration, id)) in self
            .target_carrier_declaration_keys
            .clone()
            .into_iter()
            .enumerate()
        {
            let content = self.content(declaration.content()).clone();
            let DeclContentKind::TargetCarrier(carrier) = content.kind() else {
                unreachable!("target-carrier HIR membership names target-carrier content")
            };
            let binding = self
                .program
                .declarations()
                .binding(content.binding())
                .expect("target carrier content retains its declaration binding");
            let declaration_span = self
                .program
                .declarations()
                .declaration_span_for_binding(content.binding())
                .expect("authenticated target carriers retain declaration spans");
            let name_span = binding
                .name()
                .written_span()
                .expect("authenticated target carriers retain written names");
            let carrier_kind = lower_target_carrier(carrier.carrier());
            let checked_type = carrier.checked_type();
            self.target_carrier_declarations[index] = Some(GenericLIRTargetCarrierDeclaration {
                id,
                environment_module_role: role,
                carrier: carrier_kind,
                declaration_span,
                name_span,
                declared_type: self.lower_closed_checked_type(checked_type),
            });
        }

        for (index, (role, constructor_id, id)) in self
            .target_pointer_constructor_declaration_keys
            .clone()
            .into_iter()
            .enumerate()
        {
            let constructor = self
                .program
                .target_facilities()
                .pointer_constructor()
                .filter(|constructor| constructor.id() == constructor_id)
                .expect("target-pointer HIR membership resolves authenticated evidence")
                .clone();
            let constructor_content = self.content(constructor.declaration().content());
            let declaration_span = self
                .program
                .declarations()
                .declaration_span_for_binding(constructor_content.binding())
                .expect("authenticated target pointers retain declaration spans");
            let parameter_type = constructor.parameter_type();
            self.target_pointer_constructor_declarations[index] =
                Some(GenericLIRTargetPointerConstructorDeclaration {
                    id,
                    environment_module_role: role,
                    kind: GenericLIRTargetPointerConstructorKind::CPtr,
                    declaration_span,
                    name_span: constructor.name_span(),
                    parameter_name: constructor.parameter_name().to_owned(),
                    parameter_span: constructor.parameter_span(),
                    annotation_span: constructor.annotation_span(),
                    parameter_type: self.lower_closed_checked_type(parameter_type),
                });
        }

        for (index, (role, operation_id, id)) in self
            .compiler_operation_declaration_keys
            .clone()
            .into_iter()
            .enumerate()
        {
            let (signature, declaration_span, name_span, signature_span) = match operation_id
                .operation()
            {
                CompilerOperation::Target(target) => {
                    let operation = self
                        .program
                        .target_facilities()
                        .operation(target)
                        .filter(|operation| operation.id() == operation_id)
                        .expect("target compiler-operation HIR resolves authenticated evidence");
                    (
                        operation.signature().clone(),
                        operation.declaration_span(),
                        operation.name_span(),
                        operation.signature_span(),
                    )
                }
                CompilerOperation::ScalarBoundary(scalar) => {
                    let operation = self
                        .program
                        .scalar_boundary_operations()
                        .operation(scalar)
                        .filter(|operation| operation.id().compiler_operation() == operation_id)
                        .expect("scalar compiler-operation HIR resolves exact evidence");
                    (
                        operation.signature().clone(),
                        operation.declaration_span(),
                        operation.name_span(),
                        operation.signature_span(),
                    )
                }
                CompilerOperation::String(_) => unreachable!(
                    "String compiler operations remain checked-HIR-only until String storage lowering"
                ),
            };
            let parameters = signature
                .parameters()
                .iter()
                .map(|parameter| GenericLIRCompilerOperationParameter {
                    external_label: parameter.external_label().map(str::to_owned),
                    type_: self.lower_closed_checked_type(parameter.checked_type()),
                })
                .collect();
            let result_type = self.lower_closed_checked_type(signature.return_type());
            let scalar_outcome = match operation_id.operation() {
                CompilerOperation::Target(_) => None,
                CompilerOperation::ScalarBoundary(scalar) => self
                    .program
                    .scalar_boundary_operations()
                    .operation(scalar)
                    .and_then(|operation| operation.outcome())
                    .map(|evidence| self.lower_scalar_outcome_evidence(evidence)),
                CompilerOperation::String(_) => unreachable!(
                    "String compiler operations remain checked-HIR-only until String storage lowering"
                ),
            };
            let kind = lower_compiler_operation(operation_id.operation());
            let scalar_range = match kind {
                GenericLIRCompilerOperationKind::Target(_) => None,
                GenericLIRCompilerOperationKind::ScalarBoundary(operation) => {
                    Some(operation.expected_range(self.program.target_description()))
                }
            };
            self.compiler_operation_declarations[index] =
                Some(GenericLIRCompilerOperationDeclaration {
                    id,
                    environment_module_role: role,
                    kind,
                    declaration_span,
                    name_span,
                    signature_span,
                    parameters,
                    effects: lower_callable_effects(signature.effects()),
                    result_type,
                    scalar_outcome,
                    scalar_range,
                });
        }
    }

    /// Reserves every checked foreign identity in artifact-contract order.
    ///
    /// The complete ID map must exist before any foreign content is ensured:
    /// each foreign content layer points to its dedicated metadata identity,
    /// while the metadata record points back to that same content. Module-
    /// inventory order followed by each HIR foreign list is the checked order
    /// shared with artifact-wide symbol compatibility. Ordinary preindexing
    /// deliberately runs before those contents are added, so dormant metadata
    /// cannot perturb established executable declaration ordinals.
    fn reserve_foreign_function_declarations(&mut self) {
        let ordered_foreign_functions = self
            .program
            .module_inventory()
            .iter()
            .filter_map(|module| module.hir())
            .flat_map(|hir| hir.foreign_functions())
            .map(|foreign| foreign.foreign_function())
            .collect::<Vec<_>>();

        for foreign_function in &ordered_foreign_functions {
            let id = GenericLIRForeignFunctionDeclarationID::new(
                self.owner,
                self.foreign_function_declarations.len(),
            );
            assert!(
                self.foreign_function_declaration_ids
                    .insert(*foreign_function, id)
                    .is_none(),
                "checked HIR presents each foreign declaration exactly once",
            );
            self.foreign_function_declaration_keys
                .push((*foreign_function, id));
            self.foreign_function_declarations.push(None);
        }
        assert_eq!(
            ordered_foreign_functions.len(),
            self.program.foreign_functions().declaration_count(),
            "the admitted module inventory presents every checked foreign declaration once",
        );
    }

    /// Adds foreign Lace declarations after established ordinary preindex order.
    fn ensure_foreign_function_declarations(&mut self) {
        let declarations = self
            .foreign_function_declaration_keys
            .iter()
            .map(|(foreign_function, _)| {
                self.program
                    .foreign_function(*foreign_function)
                    .expect("reserved foreign identity resolves through its checked store")
                    .declaration()
            })
            .collect::<Vec<_>>();
        for declaration in declarations {
            self.ensure_reference(declaration);
        }
    }

    /// Copies logical, source, and independently checked ABI views into LIR.
    fn populate_foreign_function_declarations(&mut self) {
        for (index, (foreign_function, id)) in self
            .foreign_function_declaration_keys
            .clone()
            .into_iter()
            .enumerate()
        {
            let checked = self
                .program
                .foreign_function(foreign_function)
                .expect("foreign HIR identity resolves through its checked store")
                .clone();
            let logical_parameters = checked
                .signature()
                .parameters()
                .iter()
                .map(|parameter| GenericLIRForeignFunctionSignatureParameter {
                    external_label: parameter.external_label().map(str::to_owned),
                    type_: self.lower_foreign_parameter_type(parameter.checked_type()),
                })
                .collect::<Vec<_>>()
                .into_boxed_slice();
            let parameters = checked
                .parameters()
                .iter()
                .map(|parameter| GenericLIRForeignFunctionParameter {
                    logical_ordinal: parameter.logical_ordinal(),
                    external_label: parameter.external_label().map(str::to_owned),
                    internal_name: parameter.internal_name().to_owned(),
                    span: parameter.span(),
                    external_label_span: parameter.external_label_span(),
                    internal_name_span: parameter.internal_name_span(),
                    type_span: parameter.type_span(),
                    type_: self.lower_foreign_parameter_type(parameter.checked_type()),
                })
                .collect::<Vec<_>>()
                .into_boxed_slice();
            let signature = GenericLIRForeignFunctionSignature {
                parameters: logical_parameters,
                effects: lower_callable_effects(checked.signature().effects()),
                result_type: self.lower_closed_checked_type(checked.signature().return_type()),
            };
            let abi_lowering_signature = LIRForeignABILoweringSignature {
                parameters: checked
                    .abi_lowering_signature()
                    .parameters()
                    .iter()
                    .map(|slot| LIRForeignABIParameterSlot {
                        logical_parameter_ordinal: slot.logical_parameter_ordinal(),
                        projection: lower_foreign_abi_parameter_projection(slot.projection()),
                        abi_type: lower_foreign_abi_value_type(slot.abi_type()),
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
                result: lower_foreign_abi_result(checked.abi_lowering_signature().result()),
            };
            // The compatibility view is copied from its independent checked
            // authority. The publication seal later proves that it is exactly
            // the ordinal-erased projection of the copied lowering view.
            let compatibility_signature = LIRForeignABICompatibilitySignature {
                parameter_types: checked
                    .abi_compatibility_signature()
                    .parameter_types()
                    .iter()
                    .copied()
                    .map(lower_foreign_abi_value_type)
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
                result: lower_foreign_abi_result(checked.abi_compatibility_signature().result()),
            };
            let checked_linkage = checked.linkage();
            let linkage = GenericLIRForeignLinkage {
                symbol_contract: LIRForeignSymbolContract {
                    symbol: LIRForeignSymbolName::from_checked_bytes(
                        checked_linkage.symbol().as_bytes(),
                    ),
                    target_description: checked_linkage.target_description(),
                    calling_convention: checked_linkage.calling_convention(),
                    compatibility_signature,
                },
                clause_span: checked_linkage.clause_span(),
                calling_convention_span: checked_linkage.calling_convention_span(),
                symbol_span: checked_linkage.symbol_span(),
            };
            self.foreign_function_declarations[index] =
                Some(GenericLIRForeignFunctionDeclaration {
                    id,
                    declaration: self.ensure_reference(checked.declaration()),
                    code_block_index: checked.code_block_index(),
                    declaration_span: checked.declaration_span(),
                    name_span: checked.name_span(),
                    signature_span: checked.signature_span(),
                    terminator_span: checked.terminator_span(),
                    parameters,
                    signature,
                    linkage,
                    abi_lowering_signature,
                });
        }
    }

    /// Preindexes nominal and declaration identities with exact module membership.
    ///
    /// Hidden and dependency declarations enter the same arenas only when
    /// checked identities reach them. Enum and struct membership comes from
    /// semantic placement rather than source spans so literate definition
    /// blocks cannot steal ownership from their referencing module.
    ///
    fn preindex(&mut self) {
        self.reserve_environment_metadata();
        self.reserve_foreign_function_declarations();
        self.populate_environment_metadata();

        // Enum and struct identities precede every declaration and type
        // traversal. Forward nominal references and field containment then
        // resolve an already reserved target without recursively demanding its
        // definition.
        //
        let enum_ids = self
            .program
            .enums()
            .definitions()
            .map(|definition| definition.id())
            .collect::<Vec<_>>();
        for enumeration in enum_ids {
            self.ensure_enum(enumeration);
        }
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
        let semantic_enums = module.nominal_enums().to_vec();
        let mut enums = Vec::with_capacity(semantic_enums.len());
        for enumeration in semantic_enums {
            let lowered = self.ensure_enum(enumeration);
            let declaration = self
                .program
                .enum_signature(enumeration)
                .expect("a presented enum retains its checked signature")
                .declaration();
            self.ensure_reference(declaration);
            enums.push(lowered);
        }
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
            enums,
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
            for enumeration in dependency_hir.nominal_enums() {
                let signature = self
                    .program
                    .enum_signature(*enumeration)
                    .expect("a dependency enum retains its checked signature");
                self.ensure_reference(signature.declaration());
            }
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
        self.ensure_foreign_function_declarations();
        self.populate_foreign_function_declarations();
    }

    fn ensure_hir(&mut self, declaration: &HIRDeclaration) {
        if self.hir_is_checked_metadata_only(declaration) {
            return;
        }
        self.ensure_reference(hir_reference(declaration));
        if let HIRDeclaration::Generic(generic) = declaration {
            self.ensure_hir(generic.inner_declaration());
        }
    }

    /// Recognizes checked declarations whose meaning enters LIR without a body.
    ///
    /// Semantic lookup gives Core scalars, core and kernel structural families,
    /// target carriers, target pointer constructors, and compiler operations
    /// ordinary HIR declaration wrappers. None is an executable Lace
    /// declaration that should become a generic template. Core scalars and
    /// structural applications instead lower to compact compile-time terms;
    /// target carriers and pointer applications enter the authenticated
    /// target-type inventory; and compiler operations enter the inert
    /// external-callable inventory when reachable. Skipping their HIR wrappers
    /// prevents those representations from also acquiring unusable generic
    /// declarations with bodies that cannot cross this boundary.
    fn hir_is_checked_metadata_only(&self, declaration: &HIRDeclaration) -> bool {
        match declaration {
            HIRDeclaration::Generic(generic) => {
                self.hir_is_checked_metadata_only(generic.inner_declaration())
            }
            HIRDeclaration::Function(function) => matches!(
                self.content(function.declaration().content()).kind(),
                DeclContentKind::CoreScalarType(_)
                    | DeclContentKind::CoreStringType(_)
                    | DeclContentKind::CoreStructuralType(_)
                    | DeclContentKind::KernelStructuralType(_)
                    | DeclContentKind::TargetCarrier(_)
                    | DeclContentKind::TargetPointerConstructor(_)
                    | DeclContentKind::CompilerOperation(_)
            ),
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
            DeclContentKind::CoreStructuralType(structural) => panic!(
                "Core structural type family {:?} entered executable generic-LIR reachability",
                structural.structural_type(),
            ),
            DeclContentKind::CoreScalarType(scalar) => panic!(
                "Core scalar type {:?} entered executable generic-LIR reachability",
                scalar.scalar_type(),
            ),
            DeclContentKind::CoreStringType(_) => panic!(
                "Core.String entered executable generic-LIR reachability before its storage model"
            ),
            DeclContentKind::KernelStructuralType(structural) => panic!(
                "kernel structural type family {:?} entered executable generic-LIR reachability",
                structural.role(),
            ),
            DeclContentKind::ForeignFunction(foreign) => {
                self.foreign_function_declaration_ids
                    .get(&foreign.foreign_function())
                    .expect("every admitted foreign declaration is reserved before traversal");
            }
            DeclContentKind::TargetCarrier(carrier) => panic!(
                "target carrier {} entered executable generic-LIR reachability",
                carrier.carrier().qualified_name(),
            ),
            DeclContentKind::TargetPointerConstructor(constructor) => panic!(
                "target pointer constructor {} entered executable generic-LIR reachability",
                constructor.constructor().qualified_name(),
            ),
            DeclContentKind::CompilerOperation(operation) => panic!(
                "compiler operation {} entered executable generic-LIR reachability",
                operation.operation().qualified_name(),
            ),
            DeclContentKind::ForeignByteRegionType(region) => panic!(
                "foreign byte-region type {:?} entered ordinary generic-LIR reachability",
                region.region_type().kind(),
            ),
            DeclContentKind::ForeignByteRegionOperation(_) => {
                panic!("foreign byte-region constructors exist only in checked call arguments",)
            }
            DeclContentKind::Struct(structure) => {
                self.ensure_struct(structure.struct_id());
            }
            DeclContentKind::Enum(enumeration) => {
                self.ensure_enum(enumeration.enum_id());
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

    /// Reserves one nominal enum without demanding its canonical type.
    fn ensure_enum(&mut self, key: EnumID) -> GenericLIREnumID {
        if let Some(id) = self.enum_ids.get(&key).copied() {
            return id;
        }
        let id = GenericLIREnumID::new(self.owner, self.enum_definitions.len());
        self.enum_ids.insert(key, id);
        self.enum_keys.push(key);
        self.enum_definitions.push(None);
        id
    }

    /// Rehomes one semantic case after exact owner-local resolution.
    fn lower_enum_case(&mut self, case: EnumCaseID) -> GenericLIREnumCaseID {
        let stored = self
            .program
            .enums()
            .case(case)
            .expect("checked enum construction cases resolve in the semantic enum store");
        assert_eq!(
            stored.id(),
            case,
            "semantic case lookup preserves exact owner-qualified identity",
        );
        GenericLIREnumCaseID::new(self.ensure_enum(case.owner()), case.ordinal())
    }

    /// Rehomes one checked payload position under its translated case owner.
    fn lower_enum_payload_slot(
        &mut self,
        slot: EnumCasePayloadSlotID,
    ) -> GenericLIREnumPayloadSlotID {
        let signature = self
            .program
            .enum_signature(slot.owner())
            .expect("checked enum payload slots retain one healthy owner signature");
        let stored = signature
            .payload_for_case(slot.case())
            .and_then(|payload| payload.get(slot.ordinal()))
            .filter(|stored| stored.id() == slot)
            .expect("checked enum payload slots retain exact owner-local identity");
        assert_eq!(
            stored.id(),
            slot,
            "semantic payload-slot lookup preserves exact owner-qualified identity",
        );
        GenericLIREnumPayloadSlotID::new(self.lower_enum_case(slot.case()), slot.ordinal())
    }

    /// Rehomes already-authenticated scalar outcome constructors without name lookup.
    fn lower_scalar_outcome_evidence(
        &mut self,
        evidence: lace_sema::ScalarBoundaryOutcomeEvidence,
    ) -> GenericLIRScalarBoundaryOutcomeEvidence {
        GenericLIRScalarBoundaryOutcomeEvidence {
            result_enum: self.ensure_enum(evidence.result_enum()),
            success_case: self.lower_enum_case(evidence.success_case()),
            success_payload: self.lower_enum_payload_slot(evidence.success_payload()),
            failure_case: self.lower_enum_case(evidence.failure_case()),
            failure_payload: self.lower_enum_payload_slot(evidence.failure_payload()),
            integer_conversion_error_enum: self
                .ensure_enum(evidence.integer_conversion_error_enum()),
            below_minimum_case: self.lower_enum_case(evidence.below_minimum_case()),
            above_maximum_case: self.lower_enum_case(evidence.above_maximum_case()),
        }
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
            self.populate_enum_definitions();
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
            + missing(&self.enum_definitions)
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
                DeclOrigin::Core(_) => {
                    unreachable!("Core structural type declarations have no generic-LIR form")
                }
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
                DeclContentKind::Enum(enumeration) => {
                    GenericLIRDeclarationKind::Enum(self.ensure_enum(enumeration.enum_id()))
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
                DeclContentKind::KernelStructuralType(_) => unreachable!(
                    "kernel structural type declarations are checked-HIR metadata only"
                ),
                DeclContentKind::CoreStructuralType(_) => {
                    unreachable!("Core structural type declarations are checked-HIR metadata only")
                }
                DeclContentKind::CoreScalarType(_) => {
                    unreachable!("Core scalar type declarations are checked-HIR metadata only")
                }
                DeclContentKind::CoreStringType(_) => {
                    unreachable!("Core.String declarations are checked-HIR metadata only")
                }
                DeclContentKind::ForeignFunction(foreign) => {
                    GenericLIRDeclarationKind::ForeignFunction(
                        *self
                            .foreign_function_declaration_ids
                            .get(&foreign.foreign_function())
                            .expect("every foreign content resolves its dedicated LIR record"),
                    )
                }
                DeclContentKind::TargetCarrier(_) => {
                    unreachable!("target-carrier declarations are checked-HIR metadata only")
                }
                DeclContentKind::TargetPointerConstructor(_) => unreachable!(
                    "target-pointer constructor declarations are checked-HIR metadata only"
                ),
                DeclContentKind::CompilerOperation(_) => {
                    unreachable!("compiler-operation declarations are checked-HIR metadata only")
                }
                DeclContentKind::ForeignByteRegionType(_)
                | DeclContentKind::ForeignByteRegionOperation(_) => unreachable!(
                    "foreign byte-region declarations are checked-HIR capability metadata only"
                ),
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

    /// Populates complete ordered cases and payload products after reservation.
    fn populate_enum_definitions(&mut self) {
        for (index, key) in self.enum_keys.clone().into_iter().enumerate() {
            if self.enum_definitions[index].is_some() {
                continue;
            }
            let definition = self.lower_enum_definition(key);
            self.enum_definitions[index] = Some(definition);
        }
    }

    /// Joins indexed enum provenance to its checked declaration and type fact.
    fn lower_enum_definition(&mut self, key: EnumID) -> GenericLIREnumDefinition {
        let definition = self
            .program
            .enums()
            .definition(key)
            .expect("a reserved enum identity has a complete checked definition")
            .clone();
        let signature = self
            .program
            .enum_signature(key)
            .expect("a reserved enum identity has a healthy checked signature")
            .clone();
        assert_eq!(
            signature.cases().len(),
            definition.cases().len(),
            "generic LIR copies every checked enum case signature",
        );
        let normalization = self.normalization(signature.declaration().substitutions());
        let enumeration = self.ensure_enum(key);
        let cases = self.lower_enum_cases(&definition, &signature, enumeration, &normalization);
        // A source template cannot select one application, so a rigid generic
        // case remains conservatively possible even when some closed
        // applications later disprove it. Direct enums retain the stronger
        // checked result. Exact SSA types supply the missing application at
        // construction and switch occurrences.
        //
        let runtime_possible_cases = definition
            .cases()
            .iter()
            .filter(|case| {
                self.program
                    .enum_case_may_be_inhabited(case.id())
                    .unwrap_or(true)
            })
            .map(|case| GenericLIREnumCaseID::new(enumeration, case.id().ordinal()))
            .collect();
        GenericLIREnumDefinition {
            id: enumeration,
            declaration: self.ensure_reference(signature.declaration()),
            type_: self.lower_checked_type(signature.checked_type(), &normalization),
            source_span: definition.span(),
            name_span: definition.name_span(),
            indexed_case_count: definition.cases().len(),
            cases,
            runtime_possible_cases,
        }
    }

    fn lower_enum_cases(
        &mut self,
        definition: &EnumDefinition,
        signature: &lace_sema::EnumSignature,
        enumeration: GenericLIREnumID,
        normalization: &NormalizationEnvironment,
    ) -> Vec<GenericLIREnumCase> {
        definition
            .cases()
            .iter()
            .zip(signature.cases())
            .enumerate()
            .map(|(ordinal, (case, checked_case))| {
                assert_eq!(case.id().owner(), definition.id());
                assert_eq!(case.id().ordinal(), ordinal);
                assert_eq!(checked_case.case(), case.id());
                let case_id = GenericLIREnumCaseID::new(enumeration, ordinal);
                let payload = checked_case
                    .payload()
                    .iter()
                    .enumerate()
                    .map(|(slot_ordinal, slot)| {
                        assert_eq!(slot.id().case(), case.id());
                        assert_eq!(slot.id().ordinal(), slot_ordinal);
                        GenericLIREnumPayloadSlot {
                            id: GenericLIREnumPayloadSlotID::new(case_id, slot_ordinal),
                            external_label: slot.external_label().map(str::to_owned),
                            declaration_evidence_span: slot.declaration_evidence_span(),
                            type_expression_span: slot.type_expression_span(),
                            declared_type: self
                                .lower_checked_type(slot.checked_type(), normalization),
                        }
                    })
                    .collect();
                GenericLIREnumCase {
                    id: case_id,
                    name: case.name().to_owned(),
                    source_span: case.span(),
                    name_span: case.name_span(),
                    payload,
                }
            })
            .collect()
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
        let logical_result_type = self.lower_checked_type(function.return_type(), &normalization);
        let declaration = self.ensure_content(function.declaration_content());
        let mut function_builder = GenericLIRFunctionBuilder::new(
            id,
            declaration,
            Some(function.span()),
            linkage_stem.to_owned(),
            lower_callable_effects(function.effects()),
            logical_result_type,
        );
        let mut parameter_values = HashMap::new();
        let mut inout_parameter_values = Vec::new();
        let mut outcome_elements = vec![logical_result_type];
        for parameter in function.parameters() {
            let declaration = self.ensure_reference(parameter.declaration());
            let type_ = self.lower_checked_type(parameter.checked_type(), &normalization);
            let passing_mode = lower_parameter_passing_mode(parameter.passing_mode());
            let value = function_builder
                .append_function_parameter_with_mode(declaration, passing_mode, type_)
                .expect("runtime parameters precede generic LIR block allocation");
            match parameter.passing_mode() {
                ParameterPassingMode::Value => {
                    assert!(parameter_values
                        .insert(parameter.declaration(), value)
                        .is_none());
                }
                ParameterPassingMode::Inout => {
                    outcome_elements.push(type_);
                    inout_parameter_values.push((
                        parameter.declaration(),
                        parameter.checked_type(),
                        value,
                    ));
                }
            }
        }
        let hidden_outcome_type = (!inout_parameter_values.is_empty()).then(|| {
            let outcome_type = self.intern_structural_tuple_type(outcome_elements);
            function_builder
                .select_hidden_outcome_type(outcome_type)
                .expect("the hidden outcome is selected before body block allocation");
            outcome_type
        });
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
            inout_parameter_values,
            hidden_outcome_type,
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
        if matches!(
            self.program.types().data(hint.type_id()),
            Some(TypeData::Array(_))
        ) {
            // Semantic Array identity already decomposes the authenticated
            // Core family application into `(N, T)`. Preserve that structure
            // directly: lowering the neutral source application would instead
            // treat the compiler-owned family declaration as an executable
            // callable dependency.
            return GenericLIRType::new(self.lower_type_value(hint.type_id(), environment));
        }
        if let CompileTimeNormalForm::Concrete(value) = normal {
            if let Some(type_id) = value.as_type_value() {
                return GenericLIRType::new(self.lower_type_value(type_id, environment));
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
        GenericLIRType::new(self.lower_normal(normal, classifier, environment))
    }

    /// Rehomes a checked type whose meaning requires no enclosing substitutions.
    ///
    /// Target and foreign inventories use this path because their authenticated
    /// contracts are closed before Generic LIR is constructed. Keeping the
    /// helper in terms of a complete [`CheckedTypeTerm`] also preserves any
    /// canonical compound structure rather than reconstructing meaning from a
    /// bare semantic type identity.
    fn lower_closed_checked_type(&mut self, checked: CheckedTypeTerm) -> GenericLIRType {
        let empty = self
            .program
            .compile_time_normalizer()
            .empty_environment()
            .base();
        let normalization = self.normalization(empty);
        self.lower_checked_type(checked, &normalization)
    }

    /// Rehomes one foreign parameter without turning a capability into a value type.
    fn lower_foreign_parameter_type(
        &mut self,
        checked: CheckedTypeTerm,
    ) -> GenericLIRForeignParameterType {
        match self.program.types().foreign_byte_region_kind(checked) {
            Some(kind) => GenericLIRForeignParameterType::ByteRegion(kind),
            None => GenericLIRForeignParameterType::Value(self.lower_closed_checked_type(checked)),
        }
    }

    /// Rehomes one concrete semantic type identity under the active context.
    ///
    /// Structural semantic descriptors retain complete checked children.
    /// Lowering those children through [`Self::lower_checked_type`] is
    /// essential: an applied nominal child carries its canonical
    /// specialization term there, while its compact `TypeID` records only the
    /// resulting semantic identity.
    fn lower_type_value(
        &mut self,
        id: TypeID,
        environment: &NormalizationEnvironment,
    ) -> GenericLIRCompileTimeTermID {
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
                        passing_mode: lower_parameter_passing_mode(parameter.passing_mode()),
                        type_: self.lower_checked_type(parameter.checked_type(), environment),
                    })
                    .collect();
                let result_type = self.lower_checked_type(function_type.result_type(), environment);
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
            TypeData::Tuple(tuple_type) => {
                // Tuple identity is recursive structure rather than a nominal
                // declaration. Rehoming every child type preserves rigid
                // binders while the generic-LIR interner gives equal ordered
                // shapes one program-owned term identity.
                //
                let tuple_type = self
                    .program
                    .types()
                    .tuple_type(tuple_type)
                    .expect("tuple-type data belongs to the checked program");
                let elements = tuple_type
                    .elements()
                    .iter()
                    .map(|element| self.lower_checked_type(*element, environment))
                    .collect();
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::TupleType { elements },
                )
            }
            TypeData::Array(array) => {
                // Array is recursive compile-time structure, not a nominal
                // declaration or an N-field expansion. The count remains an
                // exact Int term so rigid value parameters survive until
                // specialization, while T crosses exactly once.
                let array = self
                    .program
                    .types()
                    .array_type(array)
                    .expect("Array type data belongs to the checked program");
                let count_type = self.lower_checked_type(self.program.types().int(), environment);
                let count = self.lower_normal(array.count(), count_type, environment);
                let element = self.lower_checked_type(array.element(), environment);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::ArrayType { count, element },
                )
            }
            TypeData::CoreByte => {
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::CoreScalarType(GenericLIRCoreScalar::Byte),
                    ),
                )
            }
            TypeData::CoreString => unreachable!(
                "generic-LIR readiness rejects Core.String until its storage model is implemented"
            ),
            TypeData::TargetPointer(pointer) => {
                let constructor = *self
                    .target_pointer_constructor_ids
                    .get(&pointer.constructor())
                    .expect("target pointer types retain authenticated generic-LIR metadata");
                let pointee =
                    GenericLIRType::new(self.lower_type_value(pointer.pointee(), environment));
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::TargetPointerType {
                        constructor,
                        pointee,
                    },
                )
            }
            TypeData::RigidParameterType(reference) => {
                let reference = self.lower_binder_reference(reference);
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(descriptor, GenericLIRCompileTimeTermKind::Binder(reference))
            }
            TypeData::Struct(application) => {
                if !self
                    .program
                    .declarations()
                    .substitution_environment(application.declaration().substitutions())
                    .is_some_and(lace_sema::SubstitutionEnvironment::is_empty)
                {
                    let checked = self
                        .program
                        .types()
                        .struct_type_for_declaration(
                            application.structure(),
                            application.declaration(),
                        )
                        .expect(
                            "an applied nominal semantic type retains its canonical checked term",
                        );
                    return self.lower_checked_type(checked, environment).term();
                }
                let structure = self.ensure_struct(application.structure());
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
            TypeData::Enum(enumeration) => {
                let enumeration = self.ensure_enum(enumeration.enum_id());
                let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
                    self.builtin_term(GenericLIRBuiltinType::Type),
                ));
                self.intern_term(
                    descriptor,
                    GenericLIRCompileTimeTermKind::Concrete(
                        GenericLIRConcreteValue::NominalEnumType(enumeration),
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
            TypeData::ForeignByteRegion(kind) => {
                panic!("foreign byte-region capability {kind:?} cannot become GenericLIRType",)
            }
        }
    }

    /// Interns one nonempty structural tuple introduced solely by LIR lowering.
    ///
    /// Hidden `inout` outcomes do not belong to the source type graph. Building
    /// them directly in generic LIR keeps the state-threading mechanism private
    /// while reusing the ordinary tuple representation in every later phase.
    ///
    fn intern_structural_tuple_type(&mut self, elements: Vec<GenericLIRType>) -> GenericLIRType {
        assert!(
            !elements.is_empty(),
            "a structural tuple type contains at least one logical element"
        );
        let descriptor = GenericLIRCompileTimeTermType::Known(GenericLIRType::new(
            self.builtin_term(GenericLIRBuiltinType::Type),
        ));
        GenericLIRType::new(self.intern_term(
            descriptor,
            GenericLIRCompileTimeTermKind::TupleType { elements },
        ))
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
        self.lower_closed_checked_type(checked).term()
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
        environment: &NormalizationEnvironment,
    ) -> GenericLIRCompileTimeTermID {
        if let CompileTimeNormalForm::Concrete(value) = normal {
            if let Some(type_id) = value.as_type_value() {
                return self.lower_type_value(type_id, environment);
            }
        }
        if let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration,
            arguments,
        }) = normal
        {
            let is_array = self
                .program
                .core()
                .array_constructor()
                .is_some_and(|constructor| constructor.declaration() == *declaration);
            if is_array {
                let [count, element] = arguments.as_ref() else {
                    panic!("authenticated Core.Array retains exactly N and T")
                };
                let count_type = self.lower_checked_type(self.program.types().int(), environment);
                let element_classifier =
                    self.lower_checked_type(self.program.types().type_classifier(), environment);
                let count = self.lower_normal(count, count_type, environment);
                let element = self.lower_normal(element, element_classifier, environment);
                return self.intern_term(
                    GenericLIRCompileTimeTermType::Known(expected_type),
                    GenericLIRCompileTimeTermKind::ArrayType {
                        count,
                        element: GenericLIRType::new(element),
                    },
                );
            }
        }
        let kind = match normal {
            CompileTimeNormalForm::Concrete(value) => GenericLIRCompileTimeTermKind::Concrete(
                self.lower_concrete(*value, expected_type, environment),
            ),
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
                    .map(|argument| self.lower_normal(argument, expected_type, environment))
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
        environment: &NormalizationEnvironment,
    ) -> GenericLIRConcreteValue {
        assert!(
            value.as_type_value().is_none(),
            "concrete type values use the type lowering path"
        );
        if let Some((logical_type, bit_width, value)) = value.as_signed_integer() {
            let logical_type =
                GenericLIRType::new(self.lower_type_value(logical_type, environment));
            assert_eq!(
                logical_type, expected_type,
                "a normalized signed integer retains its exact logical checked type",
            );
            return GenericLIRConcreteValue::SignedInteger {
                type_: logical_type,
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
            lowered.push(self.lower_normal(argument, expected, &normalization));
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

    /// Rehomes one already-selected direct callable without conflating providers.
    ///
    /// Ordinary functions retain a substitution-bearing template reference.
    /// Foreign functions and compiler operations instead resolve the dedicated
    /// metadata identities reserved from their complete checked inventories;
    /// neither is forced through ordinary executable-declaration reachability.
    /// Kernel intrinsics keep their closed compiler identity.
    fn lower_callable(&mut self, reference: DeclRef) -> GenericLIRCallableReference {
        let kind = self.content(reference.content()).kind().clone();
        match kind {
            DeclContentKind::Function(_) => {
                self.ensure_reference(reference);
                GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
                    self.ensure_function(reference.content()),
                    self.ensure_environment(reference.substitutions()),
                ))
            }
            DeclContentKind::ForeignFunction(foreign) => {
                GenericLIRCallableReference::ForeignFunction(
                    self.lower_foreign_function_identity(reference, foreign.foreign_function()),
                )
            }
            DeclContentKind::CompilerOperation(operation) => {
                GenericLIRCallableReference::CompilerOperation(
                    self.lower_compiler_operation_identity(reference, operation.operation()),
                )
            }
            DeclContentKind::KernelIntrinsic(intrinsic) => {
                self.ensure_reference(reference);
                GenericLIRCallableReference::KernelIntrinsic(lower_kernel(intrinsic.intrinsic()))
            }
            _ => panic!("checked executable selection denotes an invocable callable"),
        }
    }

    /// Resolves one selected foreign occurrence to its reserved closed identity.
    ///
    /// A use may inherit substitutions from its generic caller, but foreign
    /// declarations currently own no binders. Their checked declaration and
    /// linkage record therefore define identity independently of the use-site
    /// environment.
    fn lower_foreign_function_identity(
        &self,
        reference: DeclRef,
        foreign: ForeignFunctionID,
    ) -> GenericLIRForeignFunctionDeclarationID {
        let checked = self
            .program
            .foreign_function(foreign)
            .expect("foreign content resolves through its checked declaration store");
        assert_eq!(
            checked.declaration().content(),
            reference.content(),
            "a selected foreign callable retains the declaration stored with its linkage contract",
        );
        *self
            .foreign_function_declaration_ids
            .get(&foreign)
            .expect("every checked foreign callable has a reserved generic-LIR identity")
    }

    /// Resolves one selected compiler operation to its authenticated inventory ID.
    ///
    /// Compiler operations have closed logical signatures and no caller-owned
    /// substitutions. The semantic declaration equality check prevents a
    /// selected occurrence from being paired with unrelated target metadata.
    fn lower_compiler_operation_identity(
        &self,
        reference: DeclRef,
        operation: CompilerOperationID,
    ) -> GenericLIRCompilerOperationDeclarationID {
        assert_eq!(
            operation.declaration().content(),
            reference.content(),
            "a selected compiler operation retains its authenticated declaration",
        );
        *self
            .compiler_operation_declaration_ids
            .get(&operation)
            .expect("every authenticated compiler callable has a reserved generic-LIR identity")
    }

    /// Preserves a selected witness-table entry at its declaration boundary.
    ///
    /// Generic protocol requirements are satisfied by generic declaration
    /// wrappers, not by functions that can already be invoked. Foreign and
    /// compiler-provided callables instead retain the same closed inventory identities as
    /// direct calls. Runtime calls never take this path: their semantic callee
    /// is already the executable inner declaration selected under a complete
    /// substitution environment.
    fn lower_requirement_implementation(
        &mut self,
        reference: DeclRef,
    ) -> GenericLIRRequirementImplementationReference {
        match self.content(reference.content()).kind().clone() {
            DeclContentKind::Function(_) => {
                self.ensure_reference(reference);
                GenericLIRRequirementImplementationReference::Function(
                    GenericLIRFunctionReference::new(
                        self.ensure_function(reference.content()),
                        self.ensure_environment(reference.substitutions()),
                    ),
                )
            }
            DeclContentKind::Generic(_) => {
                self.ensure_reference(reference);
                GenericLIRRequirementImplementationReference::Generic(
                    GenericLIRGenericReference::new(
                        self.ensure_generic(reference.content()),
                        self.ensure_environment(reference.substitutions()),
                    ),
                )
            }
            DeclContentKind::ForeignFunction(foreign) => {
                GenericLIRRequirementImplementationReference::ForeignFunction(
                    self.lower_foreign_function_identity(reference, foreign.foreign_function()),
                )
            }
            DeclContentKind::CompilerOperation(operation) => {
                GenericLIRRequirementImplementationReference::CompilerOperation(
                    self.lower_compiler_operation_identity(reference, operation.operation()),
                )
            }
            DeclContentKind::KernelIntrinsic(intrinsic) => {
                self.ensure_reference(reference);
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
                HIRStatement::Match(matched) => {
                    self.discover_expression(matched.scrutinee());
                    for arm in matched.arms() {
                        self.discover_block(arm.body());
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
            HIRExpression::StringLiteral(_)
            | HIRExpression::StringCodeUnitCount(_)
            | HIRExpression::StringCodeUnit(_) => {
                unreachable!("generic-LIR readiness rejects String HIR before executable discovery")
            }
            HIRExpression::PlaceRead(read) => self.discover_place(read.place()),
            HIRExpression::ParameterReference(reference) => {
                self.ensure_reference(reference.declaration());
            }
            HIRExpression::Call(call) => {
                self.lower_callable(call.callee());
                for argument in call.arguments() {
                    match argument {
                        HIRCallArgument::Value(expression) => self.discover_expression(expression),
                        HIRCallArgument::Inout(argument) => self.discover_place(argument.place()),
                        HIRCallArgument::ForeignByteRegion(argument) => {
                            match argument.source() {
                                lace_sema::HIRForeignByteRegionSource::ReadOnlyArray(source) => {
                                    self.discover_expression(source);
                                }
                                lace_sema::HIRForeignByteRegionSource::MutableArray(source) => {
                                    self.discover_place(source.place());
                                }
                            }
                            self.discover_expression(argument.start());
                            self.discover_expression(argument.count());
                        }
                    }
                }
            }
            HIRExpression::StructConstruction(construction) => {
                self.ensure_struct(construction.constructor().owner());
                for initializer in construction.initializers() {
                    self.lower_struct_field(initializer.field());
                    self.discover_expression(initializer.value());
                }
            }
            HIRExpression::EnumCaseConstruction(construction) => {
                self.lower_enum_case(construction.case());
                for initializer in construction.initializers() {
                    self.lower_enum_payload_slot(initializer.slot());
                    self.discover_expression(initializer.value());
                }
            }
            HIRExpression::Match(matched) => {
                self.discover_expression(matched.scrutinee());
                for arm in matched.arms() {
                    self.discover_expression(arm.expression());
                }
            }
            HIRExpression::StoredFieldProjection(projection) => {
                self.lower_struct_field(projection.field());
                self.discover_expression(projection.base());
            }
            HIRExpression::TupleElementProjection(projection) => {
                self.discover_expression(projection.base());
            }
            HIRExpression::Tuple(tuple) => {
                for element in tuple.elements() {
                    self.discover_expression(element);
                }
            }
            HIRExpression::Array(array) => {
                for element in array.elements() {
                    self.discover_expression(element);
                }
            }
            HIRExpression::RepeatedArray(array) => {
                self.discover_expression(array.element());
            }
            HIRExpression::ArrayCount(count) => match count.base() {
                HIRArrayCountBase::Value(base) => self.discover_expression(base),
                HIRArrayCountBase::Place(place) => self.discover_place(place),
            },
            HIRExpression::ArrayIndex(index) => {
                self.discover_expression(index.base());
                self.discover_expression(index.index());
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

    /// Discovers nominal identities retained by a checked, rooted place path.
    fn discover_place(&mut self, place: &HIRPlace) {
        if let HIRPlace::Projected(place) = place {
            for projection in place.projections() {
                match projection {
                    HIRPlaceProjection::StoredField(field) => {
                        self.lower_struct_field(field.field());
                    }
                    HIRPlaceProjection::TupleElement(_) => {}
                    HIRPlaceProjection::ArrayElement(selection) => {
                        // The projection owns the index expression's sole
                        // evaluation site. Discovering it with the place keeps
                        // calls and nominal types reachable before CFG lowering
                        // consumes the selection recipe.
                        self.discover_expression(selection.index());
                    }
                }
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

/// Rehomes compiler-operation identity without retaining semantic declaration IDs.
fn lower_compiler_operation(operation: CompilerOperation) -> GenericLIRCompilerOperationKind {
    match operation {
        CompilerOperation::Target(target) => {
            GenericLIRCompilerOperationKind::Target(match target {
                lace_sema::TargetOperation::CEqual => GenericLIRTargetOperationKind::CEqual,
            })
        }
        CompilerOperation::ScalarBoundary(operation) => {
            GenericLIRCompilerOperationKind::ScalarBoundary(lower_scalar_boundary(operation))
        }
        CompilerOperation::String(_) => unreachable!(
            "String compiler operations remain checked-HIR-only until String storage lowering"
        ),
    }
}

fn lower_scalar_boundary(operation: ScalarBoundaryOperation) -> GenericLIRScalarBoundaryOperation {
    match operation {
        ScalarBoundaryOperation::CoreInt32FromByte => {
            GenericLIRScalarBoundaryOperation::CoreInt32FromByte
        }
        ScalarBoundaryOperation::CoreByteFromInt32 => {
            GenericLIRScalarBoundaryOperation::CoreByteFromInt32
        }
        ScalarBoundaryOperation::CIntFromLaceInt => {
            GenericLIRScalarBoundaryOperation::CIntFromLaceInt
        }
        ScalarBoundaryOperation::CLaceIntFromCInt => {
            GenericLIRScalarBoundaryOperation::CLaceIntFromCInt
        }
        ScalarBoundaryOperation::CSizeFromLaceInt => {
            GenericLIRScalarBoundaryOperation::CSizeFromLaceInt
        }
        ScalarBoundaryOperation::CLaceIntFromCSize => {
            GenericLIRScalarBoundaryOperation::CLaceIntFromCSize
        }
        ScalarBoundaryOperation::POSIXSSizeFromLaceInt => {
            GenericLIRScalarBoundaryOperation::POSIXSSizeFromLaceInt
        }
        ScalarBoundaryOperation::POSIXLaceIntFromSSize => {
            GenericLIRScalarBoundaryOperation::POSIXLaceIntFromSSize
        }
    }
}

/// Copies one semantic ABI value shape without retaining semantic ownership.
fn lower_foreign_abi_value_type(type_: ForeignABIValueType) -> LIRForeignABIValueType {
    match type_ {
        ForeignABIValueType::Integer(layout) => LIRForeignABIValueType::Integer(layout),
        ForeignABIValueType::Pointer(layout) => LIRForeignABIValueType::Pointer(layout),
    }
}

fn lower_foreign_abi_parameter_projection(
    projection: ForeignABIParameterProjection,
) -> LIRForeignABIParameterProjection {
    match projection {
        ForeignABIParameterProjection::Direct => LIRForeignABIParameterProjection::Direct,
        ForeignABIParameterProjection::ByteRegionAddress => {
            LIRForeignABIParameterProjection::ByteRegionAddress
        }
        ForeignABIParameterProjection::ByteRegionCount => {
            LIRForeignABIParameterProjection::ByteRegionCount
        }
    }
}

/// Copies the independently checked ABI result, including `Unit` erasure.
fn lower_foreign_abi_result(result: ForeignABIResult) -> LIRForeignABIResult {
    match result {
        ForeignABIResult::Void => LIRForeignABIResult::Void,
        ForeignABIResult::Direct(type_) => {
            LIRForeignABIResult::Direct(lower_foreign_abi_value_type(type_))
        }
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
        KernelIntrinsic::CheckedDivideInt32 => GenericLIRKernelIntrinsic::CheckedDivideInt32,
        KernelIntrinsic::CheckedRemainderInt32 => GenericLIRKernelIntrinsic::CheckedRemainderInt32,
        KernelIntrinsic::SignedLessThanInt32 => GenericLIRKernelIntrinsic::SignedLessThanInt32,
        KernelIntrinsic::SignedLessThanInt => GenericLIRKernelIntrinsic::SignedLessThanInt,
    }
}

fn complete<T>(arena: Vec<Option<T>>, name: &str) -> Vec<T> {
    arena
        .into_iter()
        .map(|item| item.unwrap_or_else(|| panic!("every preindexed {name} is populated")))
        .collect()
}
