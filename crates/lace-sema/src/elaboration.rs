//! Contextual completion of source expressions into checked HIR.
//!
//! Expression syntax does not always contain enough information to select one
//! semantic meaning. Integer and string literals depend on an expected type
//! when one is available and otherwise use language-defined defaults;
//! overloaded calls depend on the applicability of their candidate signatures.
//! This module makes both contextual completion and the inference island's
//! ownership boundary explicit:
//!
//! ```text
//! syntax
//!   -> declaration-associated tree (symbolic infix expressions only)
//!   -> prechecked (already checked or contextually deferred)
//!   -> checked-expression draft owned by one inference root
//!        -> solve root -> zonk with solved capability -> checked HIR
//!        -> unsolved root -> close with diagnostic -> no HIR
//! ```
//!
//! A [`PrecheckedExpression`] may already contain durable checked HIR, while a
//! deferred case cannot do so until coercion supplies an expected type or
//! synthesis selects an unambiguous type. Both paths still produce a private
//! [`CheckedExpressionDraft`] tied to the active root. Only that root's solved
//! capability can release the draft into an enclosing statement. If a required
//! question remains unsolved, closing the failed root discards the draft and
//! reports the source problem instead. Later lowering stages therefore see
//! neither partially checked syntax nor solver-owned identities.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::{BytePosition, Span};
use lace_syntax::{ExpressionSyntax, InfixOperatorSequenceExpressionSyntax};
use lace_target::{LaceIntegerLayout, TargetDescription};

use super::{
    callable_instantiation::PreparedCheckedType,
    implicit_conversions::{
        DirectImplicitConversionFailure, DirectImplicitConversionIndeterminacy,
        DirectImplicitConversionResolution, KnownImplicitConversionPath,
        PreparedDirectImplicitConversion,
    },
    integer_literals::{decode_signed_integer_literal_value, IntegerLiteralMagnitudeError},
    operator_association::{associate_infix_operator_sequence, AssociatedInfixExpression},
    overload::{
        DeferredCall, DeferredOverloadSet, InfixOperatorCallSource, OperatorCallEnvironment,
        PreparedCallFailure,
    },
    solver::{
        ActiveInferenceRoot, CandidateTypeConvertibility, GroundCandidateInferenceWorld,
        InferenceDraftOwner, InferenceTerm, RelationEnforcement, SolvedInferenceRoot, SolverError,
        TypeConvertibilityEvidence,
    },
    string_literals::{self, DecodedStringLiteral},
    BuiltinType, CheckedTypeTerm, CompileTimeNormalForm, DeclRef, DirectCallSyntax,
    FunctionBodyEnvironment, HIRBooleanLiteralExpression, HIRCallAuthorization,
    HIRCoercionExpression, HIRErrorExpression, HIRExpression, HIRIntegerLiteralExpression,
    HIRPlace, HIRPlaceReadExpression, HIRUnitExpression, ProviderVisibilityContext,
    SemanticChecker, TargetIntegerLiteralContract, TypeConvertibilityClassification,
    TypeConvertibilityWitness, UserDefinedTypeConversionWitness,
};

/// Exact integer range selected by contextual semantic meaning.
///
/// The context is chosen from authenticated type identity before a decoded
/// mathematical value is admitted to HIR. Ordinary Lace `Int` deliberately
/// carries optional target evidence here: a malformed source spelling still
/// owns the first diagnostic even on a target whose Lace layout is unavailable.
#[derive(Clone, Copy)]
enum IntegerLiteralRangeContext {
    CoreByte,
    Int32,
    Int { layout: Option<LaceIntegerLayout> },
    Target(TargetIntegerLiteralContract),
}

impl IntegerLiteralRangeContext {
    /// Explains why the source magnitude cannot enter the compiler carrier.
    ///
    /// Current `Core.Byte`, `Int32`, Lace `Int`, and target-carrier widths fit
    /// inside `i128`, so an overflow is also outside their contextual ranges.
    /// A future wider carrier instead receives an honest compiler-capability
    /// diagnostic.
    fn carrier_overflow_failure(
        self,
        target: TargetDescription,
        is_negative: bool,
    ) -> IntegerLiteralFailure {
        match self {
            Self::CoreByte => IntegerLiteralFailure::outside_core_byte_range(),
            Self::Int32 => IntegerLiteralFailure::outside_int32_range(),
            Self::Int {
                layout: Some(layout),
            } => IntegerLiteralFailure::outside_int_range(target, layout),
            Self::Target(contract) => {
                IntegerLiteralFailure::outside_target_range(target, contract, is_negative)
            }
            Self::Int { layout: None } => IntegerLiteralFailure::compiler_carrier_overflow(),
        }
    }

    /// Applies the selected contextual range to one decoded mathematical value.
    fn admit(
        self,
        target: TargetDescription,
        value: i128,
        is_negative: bool,
    ) -> Result<i128, IntegerLiteralFailure> {
        match self {
            Self::CoreByte if (0..=255).contains(&value) => Ok(value),
            Self::CoreByte => Err(IntegerLiteralFailure::outside_core_byte_range()),
            Self::Int32 => i32::try_from(value)
                .map(i128::from)
                .map_err(|_| IntegerLiteralFailure::outside_int32_range()),
            Self::Int {
                layout: Some(layout),
            } if layout.contains_i128(value) => Ok(value),
            Self::Int {
                layout: Some(layout),
            } => Err(IntegerLiteralFailure::outside_int_range(target, layout)),
            Self::Int { layout: None } => Err(IntegerLiteralFailure::missing_int_layout()),
            Self::Target(contract) if contract.layout().contains_i128(value) => Ok(value),
            Self::Target(contract) => Err(IntegerLiteralFailure::outside_target_range(
                target,
                contract,
                is_negative,
            )),
        }
    }
}

/// Reader-facing failure produced before integer HIR publication.
///
/// Keeping messages and notes in one representation prevents source decoding
/// and range admission from drifting into subtly different diagnostics for the
/// same contextual contract.
struct IntegerLiteralFailure {
    message: String,
    label: String,
    note: Option<String>,
}

impl IntegerLiteralFailure {
    fn invalid_spelling() -> Self {
        Self {
            message: "invalid integer literal spelling".to_owned(),
            label: "this literal does not follow Lace's radix and separator rules".to_owned(),
            note: None,
        }
    }

    fn compiler_carrier_overflow() -> Self {
        Self {
            message: "integer literal exceeds the compiler's current mathematical carrier"
                .to_owned(),
            label: "this integer cannot yet be represented for range checking".to_owned(),
            note: None,
        }
    }

    fn missing_int_layout() -> Self {
        Self {
            message: "the selected target has no audited Lace `Int` layout".to_owned(),
            label: "this default `Int` literal cannot be checked for the selected target"
                .to_owned(),
            note: None,
        }
    }

    fn outside_int32_range() -> Self {
        Self {
            message: "integer literal is outside the `Int32` range".to_owned(),
            label: "this literal cannot be represented as `Int32`".to_owned(),
            note: None,
        }
    }

    fn outside_core_byte_range() -> Self {
        Self {
            message: "integer literal is outside the `Core.Byte` range".to_owned(),
            label: "this literal cannot be represented as `Core.Byte`".to_owned(),
            note: Some("Core.Byte contains exactly the integer values 0 through 255".to_owned()),
        }
    }

    fn outside_int_range(target: TargetDescription, layout: LaceIntegerLayout) -> Self {
        Self {
            message: "integer literal is outside the `Int` range".to_owned(),
            label: "this literal cannot be represented as `Int`".to_owned(),
            note: Some(format!(
                "the selected target `{}` gives Lace `Int` a signed {}-bit layout",
                target.configuration(),
                layout.bit_width(),
            )),
        }
    }

    fn outside_target_range(
        target: TargetDescription,
        contract: TargetIntegerLiteralContract,
        is_negative: bool,
    ) -> Self {
        let qualified_name = contract.carrier().qualified_name();
        let maximum = if is_negative {
            None
        } else {
            contract.maximum_non_negative_magnitude()
        };
        let note = maximum
            .map(|maximum| {
                format!(
                    "on target `{}`, non-negative `{qualified_name}` literal magnitudes may not exceed {maximum}",
                    target.configuration(),
                )
            })
            .unwrap_or_else(|| {
                format!(
                    "the selected `{qualified_name}` carrier has a {}-bit ABI layout on target `{}`",
                    contract.layout().bit_width(),
                    target.configuration(),
                )
            });
        Self {
            message: format!("integer literal is outside the `{qualified_name}` range"),
            label: format!("this literal cannot be represented as `{qualified_name}`"),
            note: Some(note),
        }
    }

    /// Forms the sole structured diagnostic for this failed source literal.
    fn into_diagnostic(self, span: Span) -> Diagnostic {
        let diagnostic =
            Diagnostic::new(Severity::Error, self.message, Label::new(span, self.label));
        if let Some(note) = self.note {
            diagnostic.with_note(note)
        } else {
            diagnostic
        }
    }
}

/// Checked expression meaning retained until its inference island is solved.
///
/// The enclosed HIR is already free of solver handles, but it is not released
/// to a statement, body, or semantic fact until [`Self::zonk`] validates the
/// solved-root capability. This small draft boundary prevents future
/// solver-dependent expression cases from adding an early HIR escape hatch.
pub(super) enum CheckedExpressionDraft {
    Durable {
        owner: InferenceDraftOwner,
        expression: HIRExpression,
    },
    /// An Array whose nested or empty-literal type questions need root closure.
    UnresolvedArray {
        owner: InferenceDraftOwner,
        span: Span,
        element_type_question: Option<InferenceTerm>,
    },
    /// A structural tuple whose child inference questions need root closure.
    ///
    /// This state is deliberately no more specific than the owning source
    /// extent. The solver remains the authority for the individual unresolved
    /// questions; the draft merely prevents partially checked tuple HIR from
    /// escaping before that authority reports them.
    UnresolvedTuple {
        owner: InferenceDraftOwner,
        span: Span,
    },
    /// A match whose independently synthesized arm still needs context.
    UnresolvedMatch {
        owner: InferenceDraftOwner,
        span: Span,
    },
}

impl CheckedExpressionDraft {
    pub(super) fn durable(owner: InferenceDraftOwner, expression: HIRExpression) -> Self {
        Self::Durable { owner, expression }
    }

    /// Returns durable source meaning that semantic policy may inspect before solving.
    ///
    /// This operation borrows the complete checked expression meaning without
    /// releasing the enclosed HIR from its inference island. A contextual
    /// expression whose type remains an inference question returns `None`; root
    /// closure continues to own the resulting missing-context diagnostic.
    pub(super) fn known_expression(&self) -> Option<&HIRExpression> {
        match self {
            Self::Durable { expression, .. } => Some(expression),
            Self::UnresolvedArray { .. }
            | Self::UnresolvedTuple { .. }
            | Self::UnresolvedMatch { .. } => None,
        }
    }

    /// Embeds one checked child in a larger draft without crossing an island.
    pub(super) fn into_subexpression(
        self,
        checker: &SemanticChecker<'_>,
        active: &ActiveInferenceRoot,
    ) -> HIRExpression {
        let Self::Durable { owner, expression } = self else {
            unreachable!("an expected argument type completes every supported expression draft")
        };
        checker
            .solver
            .validate_open_draft_owner(active, owner)
            .expect("a nested expression draft belongs to the surrounding statement root");
        expression
    }

    /// Releases durable HIR only while the owning solved root remains alive.
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRExpression, SolverError> {
        let (owner, expression) = match self {
            Self::Durable { owner, expression } => (owner, expression),
            Self::UnresolvedArray {
                owner,
                span,
                element_type_question,
            } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                let _ = (span, element_type_question);
                return Err(SolverError::UnsolvedElaborationDraft);
            }
            Self::UnresolvedTuple { owner, span } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                let _ = span;
                return Err(SolverError::UnsolvedElaborationDraft);
            }
            Self::UnresolvedMatch { owner, span } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                let _ = span;
                return Err(SolverError::UnsolvedElaborationDraft);
            }
        };
        checker.solver.validate_draft_owner(solved, owner)?;
        Ok(expression)
    }
}

/// The result of bottom-up expression checking before context is imposed.
///
/// Checked HIR embeds directly in this representation.  The reverse direction
/// is intentionally impossible: a [`DeferredExpression`] must pass through
/// [`SemanticChecker::coerce_expression`] or
/// [`SemanticChecker::synthesize_expression`] before it can enter HIR.
pub(super) enum PrecheckedExpression {
    /// A term whose declaration meaning and semantic type are already known.
    Checked(HIRExpression),
    /// A typed storage designation awaiting a place- or value-required consumer.
    ///
    /// Candidate probing may inspect the stored type, but only a selected
    /// value consumer materializes the explicit place read in checked HIR.
    Place(HIRPlace),
    /// A term that still needs an expected or default type.
    Deferred(DeferredExpression),
}

/// Candidate-independent source evidence prepared once for a call argument.
///
/// This deliberately contains only canonical type identity or a source-owned
/// synthesis outcome. Preparing it may intern a structural type, but it never
/// creates HIR, emits a diagnostic, or touches solver state, so every
/// candidate fork observes the same immutable fact.
#[derive(Clone, Copy)]
pub(super) enum ContextFreeSynthesis {
    /// The expression already determines one canonical source type.
    Known(ContextFreeSourceType),
    /// The expression needs an expected type before it can determine meaning.
    NoEvidence,
    /// Independent synthesis found a source error owned outside every candidate.
    Rejected(ContextFreeSynthesisRejection),
    /// Earlier checking already diagnosed an error in this expression.
    Poisoned,
}

/// One canonical source type together with the strength of its evidence.
#[derive(Clone, Copy)]
pub(super) struct ContextFreeSourceType {
    checked_type: CheckedTypeTerm,
    provenance: ContextFreeSourceTypeProvenance,
}

/// Whether context-free source identity depends on a language default.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ContextFreeSourceTypeProvenance {
    /// Every leaf already had an independently known type.
    NonDefault,
    /// At least one leaf acquired its type from a context-free default.
    DefaultDerived,
}

impl ContextFreeSourceType {
    /// Records a source type whose complete structure is independently typed.
    pub(super) const fn nondefault(checked_type: CheckedTypeTerm) -> Self {
        Self {
            checked_type,
            provenance: ContextFreeSourceTypeProvenance::NonDefault,
        }
    }

    /// Records a source type containing at least one default-selected leaf.
    pub(super) const fn default_derived(checked_type: CheckedTypeTerm) -> Self {
        Self {
            checked_type,
            provenance: ContextFreeSourceTypeProvenance::DefaultDerived,
        }
    }

    /// Returns the canonical type synthesized for the complete expression.
    pub(super) const fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }

    /// Returns the weakest evidence that contributed to the complete type.
    pub(super) const fn provenance(self) -> ContextFreeSourceTypeProvenance {
        self.provenance
    }
}

impl ContextFreeSynthesis {
    /// Returns the canonical value type available to candidate coercion.
    pub(super) fn source_type(self) -> Option<CheckedTypeTerm> {
        match self {
            Self::Known(source) => Some(source.checked_type()),
            Self::NoEvidence | Self::Rejected(_) | Self::Poisoned => None,
        }
    }

    /// Returns the typed evidence used by staged generic inference.
    pub(super) fn known_source(self) -> Option<ContextFreeSourceType> {
        match self {
            Self::Known(source) => Some(source),
            Self::NoEvidence | Self::Rejected(_) | Self::Poisoned => None,
        }
    }
}

/// A context-free structural failure that retains ownership of its diagnostic.
#[derive(Clone, Copy)]
pub(super) enum ContextFreeSynthesisRejection {
    /// One structural child denotes a type rather than a runtime data value.
    NonDataElement {
        /// Human-readable name of the structural value being formed.
        collection: &'static str,
        /// Source extent of the child that cannot inhabit the value.
        span: Span,
        /// Canonical non-data type synthesized for that child.
        checked_type: CheckedTypeTerm,
    },
    /// Independently synthesized Array elements have unequal canonical types.
    HeterogeneousArray {
        /// Source extent establishing the first candidate element type.
        first_span: Span,
        /// Canonical type synthesized for the first element.
        first_type: CheckedTypeTerm,
        /// Source extent of the first element with a different type.
        different_span: Span,
        /// Canonical type synthesized for the different element.
        different_type: CheckedTypeTerm,
        /// Zero-based source ordinal of the different element.
        different_ordinal: usize,
    },
    /// One repeated-Array element type lacks value-copy semantics.
    NonCopyableRepeatedArrayElement {
        /// Source extent of the sole evaluated element.
        span: Span,
        /// Canonical type whose copyability could not be proved.
        checked_type: CheckedTypeTerm,
    },
}

impl PrecheckedExpression {
    /// Returns the source span carried by any elaboration state.
    pub(super) fn span(&self) -> Span {
        match self {
            Self::Checked(expression) => expression.span(),
            Self::Place(place) => place.span(),
            Self::Deferred(expression) => expression.span(),
        }
    }

    /// Returns the known type supplied to a value consumer before conversion.
    ///
    /// A place contributes its stored type. Deferred syntax returns `None`
    /// here because this accessor never chooses a language default;
    /// [`SemanticChecker::prepare_context_free_synthesis`] separately derives
    /// candidate-independent default evidence for integer and String literals.
    pub(super) fn value_source_type(&self) -> Option<CheckedTypeTerm> {
        match self {
            Self::Checked(expression) => Some(expression.checked_type()),
            Self::Place(place) => Some(place.stored_type()),
            Self::Deferred(_) => None,
        }
    }

    /// Reports poisoned durable meaning without forcing a place read.
    pub(super) fn contains_error(&self) -> bool {
        match self {
            Self::Checked(expression) => expression.contains_error(),
            Self::Place(place) => place.stored_type().contains_error(),
            Self::Deferred(_) => false,
        }
    }
}

/// Source meaning that cannot yet be represented as checked HIR.
///
/// Some cases require an expected type, while integer and String literals may
/// instead select their language defaults during synthesis. Invalid source
/// emits its owning diagnostic during prechecking and becomes a checked HIR
/// error value, so error recovery never masquerades as another elaboration
/// state.
pub(super) enum DeferredExpression {
    /// An ordered array literal awaiting contextual or inferred element typing.
    Array {
        span: Span,
        elements: Vec<PrecheckedExpression>,
        element_type_question: Option<InferenceTerm>,
    },
    /// One evaluated element awaiting contextual typing before repeated copies.
    RepeatedArray {
        span: Span,
        element: Box<PrecheckedExpression>,
        count: CompileTimeNormalForm,
    },
    /// An integer literal waiting for a contextual integer type or defaulting
    /// to Lace's platform integer type during synthesis.
    Integer {
        span: Span,
        magnitude_text: String,
        is_negative: bool,
    },
    /// A decoded string literal waiting for the authenticated `Core.String` type.
    String {
        span: Span,
        decoded: DecodedStringLiteral,
    },
    /// A same-named declaration set waiting for contextual selection.
    OverloadSet(DeferredOverloadSet),
    /// A call whose declaration depends on its prechecked arguments.
    Call(Box<DeferredCall>),
    /// A structural tuple retaining contextual meaning for every child.
    ///
    /// Delaying the complete product, rather than eagerly defaulting each
    /// element, lets an expected tuple type flow to literals and overloads one
    /// ordinal at a time while preserving the written evaluation order.
    Tuple {
        span: Span,
        elements: Vec<PrecheckedExpression>,
    },
    /// An exhaustive enum choice retaining contextual meaning for every result arm.
    Match(Box<crate::enum_matching::DeferredMatchExpression>),
}

impl DeferredExpression {
    /// Returns the source span of the deferred syntax.
    fn span(&self) -> Span {
        match self {
            Self::Array { span, .. }
            | Self::RepeatedArray { span, .. }
            | Self::Integer { span, .. }
            | Self::String { span, .. }
            | Self::Tuple { span, .. } => *span,
            Self::OverloadSet(overloads) => overloads.span(),
            Self::Call(call) => call.span(),
            Self::Match(expression) => expression.span(),
        }
    }
}

/// A diagnostic-free plan for adapting one prechecked argument.
///
/// The plan retains exactly the semantic evidence needed to materialize HIR
/// after overload selection. It contains no solver-local identity, so rejected
/// candidates can be dropped and the winner can cross back into its parent root
/// without asking lowering to repeat convertibility classification.
pub(super) enum PreparedCoercion {
    /// Adapt an already-checked operand using durable convertibility evidence.
    Checked(TypeConvertibilityWitness),
    /// Apply one exact language-defined conversion after committing its proof.
    UserDefined(PreparedDirectImplicitConversion),
    /// Materialize a contextual integer literal directly at this type.
    ///
    /// Target evidence is captured while applicability is prepared. The
    /// committed plan therefore does not rediscover privileged carrier
    /// identity or ABI layout after overload selection.
    IntegerLiteral {
        checked_type: CheckedTypeTerm,
        target_contract: Option<TargetIntegerLiteralContract>,
    },
    /// Materialize the already-decoded source as the exact permanent String type.
    StringLiteral { checked_type: CheckedTypeTerm },
    /// Contextually checks every structural product element by ordinal.
    ///
    /// The expected tuple type is retained so applying a selected overload
    /// cannot accidentally rebuild a different structural identity from
    /// element defaults.
    Tuple {
        checked_type: PreparedMaterializationType,
        elements: Vec<PreparedCoercion>,
    },
    /// Contextually checks every fixed-array initializer against one element type.
    Array {
        checked_type: PreparedMaterializationType,
        elements: Vec<PreparedCoercion>,
    },
    /// Contextually checks the sole element of one repeated Array.
    RepeatedArray {
        checked_type: PreparedMaterializationType,
        element: Box<PreparedCoercion>,
    },
    /// Materialize context-free structural meaning, then adapt the whole value.
    ///
    /// Keeping the final conversion separate makes both ranking and witness
    /// publication agree with an ordinary checked source value.
    SynthesizedThenConverted {
        materialization: Box<PreparedCoercion>,
        conversion: Box<PreparedCoercion>,
    },
    /// Contextually checks every value-producing match arm against one type.
    Match {
        checked_type: CheckedTypeTerm,
        arms: Vec<PreparedCoercion>,
    },
    /// Materialize one recursively selected call tree after its outer winner.
    ///
    /// The inner transaction has already been composed into the enclosing
    /// candidate world. This payload therefore retains semantic meaning only:
    /// no nested solver authority can escape into HIR materialization.
    Call(Box<super::overload::PreparedCallPlan>),
}

/// How a structural coercion obtains the canonical type written into HIR.
///
/// Ordinary contextual checking already owns a durable endpoint and retains it
/// directly. A fully explicit generic specialization can instead expose a
/// ground Array or tuple whose `TypeID` does not exist until that candidate
/// wins. Such a plan names the selected parameter endpoint rather than
/// publishing speculative type identity; call materialization supplies the
/// exact committed signature before any child HIR is formed.
pub(super) enum PreparedMaterializationType {
    /// A structural type that was canonical before candidate selection.
    Canonical(CheckedTypeTerm),
    /// The exact endpoint from the selected callable signature.
    SelectedEndpoint,
}

impl PreparedMaterializationType {
    /// Resolves one plan target at the selected-candidate materialization seam.
    fn resolve(self, selected_endpoint: Option<CheckedTypeTerm>) -> CheckedTypeTerm {
        match self {
            Self::Canonical(checked_type) => checked_type,
            Self::SelectedEndpoint => selected_endpoint
                .expect("a selected-endpoint plan is applied only at a committed call boundary"),
        }
    }
}

/// Applicability of one prechecked argument to a required parameter type.
pub(super) enum CoercionPreparation {
    Ready(PreparedCoercion),
    AmbiguousUserConversion {
        implementations: Box<[DeclRef]>,
    },
    MissingDirectUserConversion(KnownImplicitConversionPath),
    RecursiveUserConversion {
        provider: Option<DeclRef>,
    },
    /// A literal cardinality cannot yet be compared with a rigid Array count.
    ///
    /// This is not a refutation: selecting another overload while this one may
    /// still apply would make meaning depend on a checker capability gap.
    SymbolicArrayCount {
        span: Span,
        actual: usize,
    },
    /// Candidate checking needs a destination identity that selection has not
    /// yet published, and no structural literal rule can decide the relation.
    UnsupportedPreparedEndpoint {
        span: Span,
        detail: &'static str,
    },
    /// A nested call was definitively rejected inside this candidate world.
    NestedCallRefutation(Box<PreparedCallFailure>),
    /// A nested call remains ambiguous or otherwise indeterminate.
    NestedCallIndeterminacy(Box<PreparedCallFailure>),
    Refuted,
    Indeterminate,
    Poisoned,
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Prepares one diagnostic-free, context-free value type for call probing.
    ///
    /// Deferred calls, overload sets, matches, and empty arrays still require
    /// context. Integer and String literals use their language defaults, while
    /// structural literals recurse without letting one child contextualize a
    /// peer.
    pub(super) fn prepare_context_free_synthesis(
        &mut self,
        expression: &PrecheckedExpression,
    ) -> ContextFreeSynthesis {
        match expression {
            PrecheckedExpression::Checked(expression) => {
                if expression.contains_error() {
                    ContextFreeSynthesis::Poisoned
                } else {
                    ContextFreeSynthesis::Known(ContextFreeSourceType::nondefault(
                        expression.checked_type(),
                    ))
                }
            }
            PrecheckedExpression::Place(place) => {
                if place.stored_type().contains_error() {
                    ContextFreeSynthesis::Poisoned
                } else {
                    ContextFreeSynthesis::Known(ContextFreeSourceType::nondefault(
                        place.stored_type(),
                    ))
                }
            }
            PrecheckedExpression::Deferred(DeferredExpression::Integer { .. }) => {
                ContextFreeSynthesis::Known(ContextFreeSourceType::default_derived(
                    self.types.int(),
                ))
            }
            PrecheckedExpression::Deferred(DeferredExpression::String { .. }) => self
                .types
                .core_string()
                .map_or(ContextFreeSynthesis::NoEvidence, |string| {
                    ContextFreeSynthesis::Known(ContextFreeSourceType::default_derived(string))
                }),
            PrecheckedExpression::Deferred(DeferredExpression::Array { elements, .. }) => {
                self.prepare_context_free_array_synthesis(elements)
            }
            PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                element,
                count,
                ..
            }) => self.prepare_context_free_repeated_array_synthesis(element, count),
            PrecheckedExpression::Deferred(DeferredExpression::Tuple { elements, .. }) => {
                let mut element_types = Vec::with_capacity(elements.len());
                let mut provenance = ContextFreeSourceTypeProvenance::NonDefault;
                for element in elements {
                    match self.prepare_context_free_synthesis(element) {
                        ContextFreeSynthesis::Known(source) => {
                            let checked_type = source.checked_type();
                            if !self.types.is_data_type(checked_type) {
                                return ContextFreeSynthesis::Rejected(
                                    ContextFreeSynthesisRejection::NonDataElement {
                                        collection: "tuple values",
                                        span: element.span(),
                                        checked_type,
                                    },
                                );
                            }
                            if source.provenance()
                                == ContextFreeSourceTypeProvenance::DefaultDerived
                            {
                                provenance = ContextFreeSourceTypeProvenance::DefaultDerived;
                            }
                            element_types.push(checked_type);
                        }
                        outcome => return outcome,
                    }
                }
                let checked_type = self
                    .types
                    .intern_tuple_type(element_types)
                    .expect("preflight tuple children share one semantic type store");
                ContextFreeSynthesis::Known(match provenance {
                    ContextFreeSourceTypeProvenance::NonDefault => {
                        ContextFreeSourceType::nondefault(checked_type)
                    }
                    ContextFreeSourceTypeProvenance::DefaultDerived => {
                        ContextFreeSourceType::default_derived(checked_type)
                    }
                })
            }
            PrecheckedExpression::Deferred(
                DeferredExpression::OverloadSet(_)
                | DeferredExpression::Call(_)
                | DeferredExpression::Match(_),
            ) => ContextFreeSynthesis::NoEvidence,
        }
    }

    /// Emits the first source-owned preflight rejection after candidate failure.
    pub(super) fn diagnose_context_free_synthesis_rejection(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        syntheses: &[ContextFreeSynthesis],
    ) -> bool {
        let Some(rejection) = syntheses.iter().find_map(|synthesis| match synthesis {
            ContextFreeSynthesis::Rejected(rejection) => Some(*rejection),
            ContextFreeSynthesis::Known(_)
            | ContextFreeSynthesis::NoEvidence
            | ContextFreeSynthesis::Poisoned => None,
        }) else {
            return false;
        };

        let diagnostic = match rejection {
            ContextFreeSynthesisRejection::NonDataElement {
                collection,
                span,
                checked_type,
            } => {
                let name = format_diagnostic_display(&self.types.display(checked_type));
                Diagnostic::new(
                    Severity::Error,
                    format!("{collection} require data-valued elements"),
                    Label::new(span, format!("this element denotes non-data type `{name}`")),
                )
            }
            ContextFreeSynthesisRejection::HeterogeneousArray {
                first_span,
                first_type,
                different_span,
                different_type,
                different_ordinal,
            } => {
                let first_name = format_diagnostic_display(&self.types.display(first_type));
                let different_name = format_diagnostic_display(&self.types.display(different_type));
                Diagnostic::new(
                    Severity::Error,
                    "cannot infer one element type for this array literal",
                    Label::new(
                        different_span,
                        format!(
                            "element {} synthesizes as `{different_name}`, not `{first_name}`",
                            different_ordinal + 1
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    first_span,
                    format!("the first element independently synthesizes as `{first_name}`"),
                ))
                .with_note(
                    "add an Array type annotation to select one element type and its contextual conversions",
                )
            }
            ContextFreeSynthesisRejection::NonCopyableRepeatedArrayElement {
                span,
                checked_type,
            } => {
                let name = format_diagnostic_display(&self.types.display(checked_type));
                Diagnostic::new(
                    Severity::Error,
                    "repeated Array elements must be copyable",
                    Label::new(
                        span,
                        format!("a value of `{name}` cannot be copied by this operation"),
                    ),
                )
                .with_note(
                    "write the elements individually when their type does not provide copy semantics",
                )
            }
        };
        self.emit_inference_diagnostic(inference_root, diagnostic);
        true
    }

    /// Creates the checked source meaning shared by written and synthesized Unit values.
    ///
    /// Callers decide whether to synthesize the result without context or send
    /// it through ordinary coercion. Keeping construction before that fork
    /// prevents bare return from acquiring a separate conversion rule.
    pub(super) fn checked_unit_expression(&self, span: Span) -> HIRExpression {
        HIRExpression::Unit(HIRUnitExpression {
            span,
            checked_type: self.types.unit(),
        })
    }

    /// Wraps canonical Unit meaning for an ordinary elaboration path.
    pub(super) fn prechecked_unit_expression(&self, span: Span) -> PrecheckedExpression {
        PrecheckedExpression::Checked(self.checked_unit_expression(span))
    }

    /// Completes one expression against an expected type.
    ///
    /// This definition is deliberately the literal composition promised by
    /// the elaboration contract.  Callers must not create a parallel path that
    /// adapts expression types without passing through coercion.
    pub(super) fn fully_check_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        expected_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> CheckedExpressionDraft {
        let expression = self.precheck_expression(inference_root, expression, environment);

        self.coerce_expression(
            inference_root,
            expression,
            expected_type,
            self.provider_visibility_context(environment.body_scope),
        )
    }

    /// Completes one expression while retaining consumer-side type evidence.
    ///
    /// The ordinary coercion rules and primary expression diagnostic remain
    /// unchanged. When conversion is refuted, the additional label explains
    /// the declaration that imposed the expected type. Struct construction
    /// uses this seam for exact stored-field annotation provenance without
    /// duplicating contextual elaboration or conversion policy.
    ///
    pub(super) fn fully_check_expression_with_secondary_label(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        expected_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        secondary_label: Label,
    ) -> CheckedExpressionDraft {
        let expression = self.precheck_expression(inference_root, expression, environment);

        self.coerce_expression_with_secondary_label(
            inference_root,
            expression,
            expected_type,
            self.provider_visibility_context(environment.body_scope),
            secondary_label,
        )
    }

    /// Performs context-independent work and preserves contextual syntax.
    pub(super) fn precheck_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        match expression {
            ExpressionSyntax::Parenthesized(parenthesized) => {
                self.precheck_expression(inference_root, parenthesized.expression(), environment)
            }
            ExpressionSyntax::Tuple(expression) if expression.elements().is_empty() => {
                self.prechecked_unit_expression(expression.span())
            }
            ExpressionSyntax::Tuple(expression) => {
                self.precheck_tuple_expression(inference_root, expression, environment)
            }
            ExpressionSyntax::ArrayLiteral(expression) => {
                self.precheck_array_literal(inference_root, expression, environment)
            }
            ExpressionSyntax::RepeatedArray(expression) => {
                self.precheck_repeated_array(inference_root, expression, environment)
            }
            ExpressionSyntax::IntegerLiteral(expression) => {
                PrecheckedExpression::Deferred(DeferredExpression::Integer {
                    span: expression.span(),
                    magnitude_text: expression.token().text().to_owned(),
                    is_negative: false,
                })
            }
            ExpressionSyntax::PrefixOperator(expression) => {
                let ExpressionSyntax::IntegerLiteral(literal) = expression.operand() else {
                    unreachable!("the parser admits prefix minus only before an integer literal")
                };
                PrecheckedExpression::Deferred(DeferredExpression::Integer {
                    span: expression.span(),
                    magnitude_text: literal.token().text().to_owned(),
                    is_negative: true,
                })
            }
            ExpressionSyntax::BooleanLiteral(expression) => {
                // Boolean literals have one source type, unlike contextual
                // integer literals. Publishing that checked fact here lets
                // ordinary coercion classify every expected-type relationship.
                PrecheckedExpression::Checked(HIRExpression::BooleanLiteral(
                    HIRBooleanLiteralExpression {
                        span: expression.span(),
                        value: expression.value(),
                        checked_type: self.types.bool_type(),
                    },
                ))
            }
            ExpressionSyntax::StringLiteral(expression) => {
                let span = expression.span();
                match string_literals::decode_string_literal(expression.token().text()) {
                    Ok(decoded) => {
                        PrecheckedExpression::Deferred(DeferredExpression::String { span, decoded })
                    }
                    Err(error) => {
                        let offending = string_literal_subspan(
                            span,
                            error.relative_start(),
                            error.relative_end(),
                        );
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                error.message(),
                                Label::new(
                                    offending,
                                    "this source cannot denote a plain string literal",
                                ),
                            ),
                        );
                        PrecheckedExpression::Checked(HIRExpression::Error(
                            HIRErrorExpression::new(span, self.types.error()),
                        ))
                    }
                }
            }
            ExpressionSyntax::Identifier(expression) => {
                self.precheck_identifier_expression(inference_root, expression, environment)
            }
            ExpressionSyntax::Call(expression) => self.precheck_call_expression(
                inference_root,
                DirectCallSyntax::new(
                    expression,
                    expression.span(),
                    HIRCallAuthorization::Unmarked,
                ),
                environment,
            ),
            ExpressionSyntax::SubscriptAccess(expression) => {
                self.precheck_array_index_access(inference_root, expression, environment)
            }
            ExpressionSyntax::UnsafeCall(expression) => self.precheck_call_expression(
                inference_root,
                DirectCallSyntax::new(
                    expression.call(),
                    expression.span(),
                    HIRCallAuthorization::ExplicitUnsafe {
                        marker_span: expression.unsafe_token().span(),
                    },
                ),
                environment,
            ),
            ExpressionSyntax::Match(expression) => {
                self.precheck_match_expression(inference_root, expression, environment)
            }
            ExpressionSyntax::MemberAccess(expression) if expression.member_is_positional() => {
                self.precheck_tuple_element_projection(inference_root, expression, environment)
            }
            ExpressionSyntax::MemberAccess(expression) => {
                if let Some(case) =
                    self.precheck_bare_enum_case_access(inference_root, expression, environment)
                {
                    return case;
                }
                self.precheck_named_member_projection(inference_root, expression, environment)
            }
            ExpressionSyntax::FunctionType(expression) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "function-type expressions are only accepted in type positions",
                        Label::new(
                            expression.span(),
                            "this expression denotes a type, not a runtime function value",
                        ),
                    ),
                );
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
            ExpressionSyntax::ArrayType(expression) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "array-type expressions are only accepted in type positions",
                        Label::new(
                            expression.span(),
                            "this expression denotes a type, not a runtime array value",
                        ),
                    ),
                );
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
            ExpressionSyntax::GenericApplication(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "this postfix expression form is not implemented yet",
                        Label::new(
                            expression.span(),
                            "the parser preserves this expression, but semantic checking is not available yet",
                        ),
                    ),
                );
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
            ExpressionSyntax::Some(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "`some` interface expressions are not checked yet",
                        Label::new(
                            expression.span(),
                            "the parser preserves this constrained opaque type, but interface elaboration is not available yet",
                        ),
                    ),
                );
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
            ExpressionSyntax::Any(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "`any` interface expressions are not checked yet",
                        Label::new(
                            expression.span(),
                            "the parser preserves this existential interface type, but interface-value elaboration is not available yet",
                        ),
                    ),
                );
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )))
            }
            ExpressionSyntax::TypeAscription(ascription) => {
                let destination_type = self.resolve_body_type_expression(
                    inference_root,
                    ascription.type_expression(),
                    environment,
                );
                let operand =
                    self.precheck_expression(inference_root, ascription.operand(), environment);
                let checked = self.coerce_expression(
                    inference_root,
                    operand,
                    destination_type,
                    self.provider_visibility_context(environment.body_scope),
                );
                let checked = checked.into_subexpression(self, inference_root);
                PrecheckedExpression::Checked(
                    self.record_explicit_ascription_span(checked, ascription.span()),
                )
            }
            ExpressionSyntax::InfixOperatorSequence(sequence) => {
                self.precheck_infix_operator_sequence(inference_root, sequence, environment)
            }
        }
    }

    /// Associates one complete flat sequence before any operand is prechecked.
    ///
    /// Metadata sealing precedes every semantic root. If sealing failed, its
    /// declaration diagnostics already explain the invalid program, so the use
    /// site becomes poisoned without manufacturing an unknown-operator or
    /// overload cascade. A sealed store instead produces either a complete
    /// identity-bearing tree or focused association diagnostics.
    pub(super) fn precheck_infix_operator_sequence(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        sequence: &InfixOperatorSequenceExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let visibility = self.provider_visibility_context(environment.body_scope);
        let Some(metadata) = self.operator_metadata.as_ref() else {
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                sequence.span(),
                self.types.error(),
            )));
        };
        let association = associate_infix_operator_sequence(metadata, visibility, sequence);
        match association {
            Ok(associated) => self.precheck_associated_infix_expression(
                inference_root,
                &associated,
                visibility,
                environment,
            ),
            Err(failure) => {
                for diagnostic in failure.into_diagnostics() {
                    self.emit_inference_diagnostic(inference_root, diagnostic);
                }
                PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                    sequence.span(),
                    self.types.error(),
                )))
            }
        }
    }

    /// Recursively turns a fixed association tree into ordinary positional calls.
    ///
    /// Every application consumes the exact identity and occurrence retained
    /// by association. Operand prechecking happens only after the tree exists,
    /// so overload applicability and expected types cannot choose an alternate
    /// grouping. Parenthesized operands recurse through ordinary expression
    /// prechecking and therefore retain their independently associated interior.
    fn precheck_associated_infix_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        associated: &AssociatedInfixExpression<'_>,
        visibility: ProviderVisibilityContext,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let Some(application) = associated.application() else {
            return self.precheck_expression(
                inference_root,
                associated
                    .operand_syntax()
                    .expect("every non-application association node is a source operand"),
                environment,
            );
        };
        let left = self.precheck_associated_infix_expression(
            inference_root,
            application.left(),
            visibility,
            environment,
        );
        let right = self.precheck_associated_infix_expression(
            inference_root,
            application.right(),
            visibility,
            environment,
        );

        self.precheck_infix_operator_call(
            inference_root,
            InfixOperatorCallSource::new(
                application.span(),
                application.operator(),
                application.operator_spelling(),
                application.operator_span(),
            ),
            vec![left, right],
            OperatorCallEnvironment::new(visibility, environment.generic_requirements),
        )
    }

    /// Completes a prechecked expression using a required destination type.
    ///
    /// Already-checked operands classify identity and representation-preserving
    /// true subtyping into explicit witnesses. Deferred integer literals follow
    /// the distinct materialization path for the two compiler-known targets.
    /// Later conversion witnesses extend this single bottleneck rather than
    /// adding adaptation to callers.
    pub(super) fn coerce_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> CheckedExpressionDraft {
        self.coerce_expression_with_diagnostic_evidence(
            inference_root,
            expression,
            expected_type,
            visibility,
            None,
        )
    }

    /// Applies ordinary coercion with one consumer declaration as evidence.
    ///
    fn coerce_expression_with_secondary_label(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
        secondary_label: Label,
    ) -> CheckedExpressionDraft {
        self.coerce_expression_with_diagnostic_evidence(
            inference_root,
            expression,
            expected_type,
            visibility,
            Some(secondary_label),
        )
    }

    /// Implements the one coercion transaction used by every contextual site.
    ///
    /// Consumer evidence affects diagnostics only; it cannot influence
    /// inference, convertibility, witness selection, or checked HIR.
    ///
    fn coerce_expression_with_diagnostic_evidence(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
        secondary_label: Option<Label>,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("coercion occurs inside the active inference root");
        if expected_type.contains_error() {
            self.recover_deferred_expression_questions(inference_root, &expression);
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(
                    expression.span(),
                    self.types.error(),
                )),
            );
        }
        let expression = match expression {
            PrecheckedExpression::Deferred(DeferredExpression::Call(call)) => {
                return CheckedExpressionDraft::durable(
                    owner,
                    self.resolve_deferred_call(inference_root, *call, Some(expected_type)),
                );
            }
            PrecheckedExpression::Deferred(DeferredExpression::Array {
                span,
                elements,
                element_type_question,
            }) => {
                return self.coerce_array_expression(
                    inference_root,
                    span,
                    elements,
                    element_type_question,
                    expected_type,
                    visibility,
                );
            }
            PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                span,
                element,
                count,
            }) => {
                return self.coerce_repeated_array_expression(
                    inference_root,
                    span,
                    *element,
                    count,
                    expected_type,
                    visibility,
                );
            }
            PrecheckedExpression::Deferred(DeferredExpression::Tuple { span, elements }) => {
                return self.coerce_tuple_expression(
                    inference_root,
                    span,
                    elements,
                    expected_type,
                    visibility,
                );
            }
            PrecheckedExpression::Deferred(DeferredExpression::Match(expression)) => {
                return self.coerce_match_expression(
                    inference_root,
                    *expression,
                    expected_type,
                    visibility,
                );
            }
            expression => expression,
        };

        let preparation = self
            .prepare_coercion_with(&expression, expected_type, |source, destination| {
                let enforcement = self.solver.enforce_checked_type_convertibility(
                    &self.types,
                    source,
                    destination,
                )?;
                Ok(match enforcement {
                    RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(witness)) => {
                        CandidateTypeConvertibility::Proven(witness)
                    }
                    RelationEnforcement::Proven(TypeConvertibilityEvidence::Reflexive) => {
                        unreachable!("checked ground coercion produces durable evidence")
                    }
                    RelationEnforcement::Deferred(_) => {
                        unreachable!("checked ground coercion cannot defer an obligation")
                    }
                    RelationEnforcement::Refuted => CandidateTypeConvertibility::Refuted,
                    RelationEnforcement::Indeterminate => {
                        CandidateTypeConvertibility::Indeterminate
                    }
                    RelationEnforcement::Poisoned => CandidateTypeConvertibility::Poisoned,
                })
            })
            .expect("checked coercion endpoints belong to this semantic program");
        let preparation = self.prepare_user_defined_fallback(
            Some(inference_root),
            visibility,
            &expression,
            expected_type,
            preparation,
        );

        match preparation {
            CoercionPreparation::Ready(plan) => {
                self.apply_prepared_coercion(inference_root, expression, plan)
            }
            CoercionPreparation::AmbiguousUserConversion { implementations } => self
                .diagnose_ambiguous_user_conversion(
                    inference_root,
                    expression,
                    expected_type,
                    &implementations,
                ),
            CoercionPreparation::MissingDirectUserConversion(path) => self
                .diagnose_missing_direct_user_conversion(
                    inference_root,
                    expression,
                    expected_type,
                    &path,
                ),
            CoercionPreparation::RecursiveUserConversion { provider } => self
                .diagnose_recursive_user_conversion(
                    inference_root,
                    expression,
                    expected_type,
                    provider,
                ),
            CoercionPreparation::SymbolicArrayCount { .. }
            | CoercionPreparation::UnsupportedPreparedEndpoint { .. }
            | CoercionPreparation::NestedCallRefutation(_)
            | CoercionPreparation::NestedCallIndeterminacy(_) => {
                unreachable!("ordinary coercion starts from a canonical expected type")
            }
            CoercionPreparation::Poisoned => CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(expression.span(), expected_type)),
            ),
            CoercionPreparation::Refuted | CoercionPreparation::Indeterminate => self
                .diagnose_failed_coercion(
                    inference_root,
                    expression,
                    expected_type,
                    secondary_label,
                ),
        }
    }

    /// Retains syntax that explicitly denotes a coercion in the checked HIR.
    ///
    /// Checked coercions already have the needed semantic witness, so only
    /// their source extent changes. Contextual literal materialization has no
    /// wrapper of its own; an identity witness supplies one without changing
    /// the resulting value or type. Error recovery likewise keeps its poisoned
    /// type while covering the complete ascription for downstream consumers.
    fn record_explicit_ascription_span(
        &self,
        expression: HIRExpression,
        span: Span,
    ) -> HIRExpression {
        match expression {
            HIRExpression::Coercion(coercion) => {
                HIRExpression::Coercion(Box::new((*coercion).with_explicit_span(span)))
            }
            HIRExpression::Error(expression) => {
                HIRExpression::Error(HIRErrorExpression::new(span, expression.checked_type()))
            }
            expression => {
                let checked_type = expression.checked_type();
                let TypeConvertibilityClassification::Convertible(witness) = self
                    .types
                    .classify_type_convertibility(checked_type, checked_type)
                    .expect("an ascription result belongs to the active semantic program")
                else {
                    unreachable!("every valid checked type is identical to itself")
                };
                HIRExpression::Coercion(Box::new(HIRCoercionExpression::new_with_span(
                    span, expression, witness,
                )))
            }
        }
    }

    /// Discharges inference questions hidden beneath an invalid context.
    ///
    /// An error expected type withholds the evidence needed to select a
    /// deferred call. Resolving that call would manufacture ambiguity or
    /// no-match cascades, but simply dropping it could leave existential
    /// questions introduced while prechecking its arguments unsolved. Recovery
    /// therefore walks only deferred structure and poisons those owned
    /// questions without performing overload selection.
    pub(super) fn recover_deferred_expression_questions(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &PrecheckedExpression,
    ) {
        match expression {
            PrecheckedExpression::Deferred(DeferredExpression::Array {
                elements,
                element_type_question,
                ..
            }) => {
                self.recover_array_questions(inference_root, elements, *element_type_question);
            }
            PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                element, ..
            }) => {
                self.recover_deferred_expression_questions(inference_root, element);
            }
            PrecheckedExpression::Deferred(DeferredExpression::Call(call)) => {
                self.recover_deferred_argument_questions(inference_root, call.arguments());
            }
            PrecheckedExpression::Deferred(DeferredExpression::Tuple { elements, .. }) => {
                self.recover_deferred_argument_questions(inference_root, elements);
            }
            PrecheckedExpression::Deferred(DeferredExpression::Match(expression)) => {
                for arm in expression.arms() {
                    self.recover_deferred_expression_questions(inference_root, arm.expression());
                }
            }
            PrecheckedExpression::Checked(_)
            | PrecheckedExpression::Place(_)
            | PrecheckedExpression::Deferred(DeferredExpression::Integer { .. })
            | PrecheckedExpression::Deferred(DeferredExpression::String { .. })
            | PrecheckedExpression::Deferred(DeferredExpression::OverloadSet(_)) => {}
        }
    }

    /// Discharges questions owned by arguments of an unselected deferred call.
    ///
    /// Overload policy uses this operation after it has decided that no
    /// candidate will commit. The policy sees only prechecked arguments; solver
    /// occurrences and the mechanics of poisoning remain encapsulated here.
    pub(super) fn recover_deferred_argument_questions(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        arguments: &[PrecheckedExpression],
    ) {
        for argument in arguments {
            self.recover_deferred_expression_questions(inference_root, argument);
        }
    }

    /// Tests one candidate argument without diagnostics or parent mutation.
    ///
    /// A source specialization can be semantically ground before all of its
    /// substituted structural types have durable identity. This entry point
    /// accepts that prepared endpoint directly: existing endpoints use the
    /// ordinary coercion engine, while pending Arrays and tuples are probed by
    /// shape and retain selected-endpoint materialization plans.
    pub(super) fn prepare_candidate_coercion_for_expected(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &mut GroundCandidateInferenceWorld,
        expression: &PrecheckedExpression,
        context_free_source: Option<CheckedTypeTerm>,
        expected_type: &PreparedCheckedType,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, SolverError> {
        if let Some(existing) = expected_type.find_existing(&self.types) {
            if let PrecheckedExpression::Deferred(DeferredExpression::Call(call)) = expression {
                return self.prepare_nested_call_coercion(
                    inference_root,
                    candidate,
                    call,
                    existing,
                );
            }
            return self.prepare_candidate_coercion(
                inference_root,
                candidate,
                expression,
                context_free_source,
                existing,
                visibility,
            );
        }

        match (expression, expected_type) {
            (
                PrecheckedExpression::Deferred(DeferredExpression::Array { elements, .. }),
                PreparedCheckedType::Array(expected),
            ) => self.prepare_candidate_array_coercion_for_expected(
                inference_root,
                candidate,
                expression.span(),
                elements,
                expected,
                visibility,
            ),
            (
                PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                    element,
                    count,
                    ..
                }),
                PreparedCheckedType::Array(expected),
            ) => self.prepare_candidate_repeated_array_coercion_for_expected(
                inference_root,
                candidate,
                element,
                count,
                expected,
                visibility,
            ),
            (
                PrecheckedExpression::Deferred(DeferredExpression::Tuple { elements, .. }),
                PreparedCheckedType::Tuple(expected_elements),
            ) => {
                if elements.len() != expected_elements.len() {
                    return Ok(CoercionPreparation::Refuted);
                }
                let mut plans = Vec::with_capacity(elements.len());
                for (element, expected_element) in elements.iter().zip(expected_elements) {
                    match self.prepare_candidate_coercion_for_expected(
                        inference_root,
                        candidate,
                        element,
                        None,
                        expected_element,
                        visibility,
                    )? {
                        CoercionPreparation::Ready(plan) => plans.push(plan),
                        failure => return Ok(failure),
                    }
                }
                Ok(CoercionPreparation::Ready(PreparedCoercion::Tuple {
                    checked_type: PreparedMaterializationType::SelectedEndpoint,
                    elements: plans,
                }))
            }
            // A checked source, match expression, or unlike literal may need
            // convertibility evidence whose destination `TypeID` does not yet
            // exist. Keeping that candidate indeterminate is conservative:
            // refuting it could incorrectly select a competing overload.
            (_, PreparedCheckedType::Function { .. }) => {
                Ok(CoercionPreparation::UnsupportedPreparedEndpoint {
                    span: expression.span(),
                    detail: "conversion to a fresh specialized function type is not yet supported",
                })
            }
            (_, PreparedCheckedType::AppliedNominal(_)) => {
                Ok(CoercionPreparation::UnsupportedPreparedEndpoint {
                    span: expression.span(),
                    detail:
                        "conversion to a fresh specialized nominal type is not yet supported here",
                })
            }
            (_, PreparedCheckedType::Array(_)) => {
                Ok(CoercionPreparation::UnsupportedPreparedEndpoint {
                    span: expression.span(),
                    detail:
                        "only an Array literal can use this fresh specialized Array context directly",
                })
            }
            (_, PreparedCheckedType::Tuple(_)) => {
                Ok(CoercionPreparation::UnsupportedPreparedEndpoint {
                    span: expression.span(),
                    detail:
                        "only a tuple literal can use this fresh specialized tuple context directly",
                })
            }
            (_, PreparedCheckedType::Existing { .. }) => {
                unreachable!("an existing prepared type resolves before structural dispatch")
            }
        }
    }

    /// Tests one candidate argument against an already canonical endpoint.
    pub(super) fn prepare_candidate_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &mut GroundCandidateInferenceWorld,
        expression: &PrecheckedExpression,
        context_free_source: Option<CheckedTypeTerm>,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, SolverError> {
        if let PrecheckedExpression::Deferred(DeferredExpression::Array { elements, .. }) =
            expression
        {
            return self.prepare_candidate_array_coercion(
                inference_root,
                candidate,
                elements,
                context_free_source,
                expected_type,
                visibility,
            );
        }
        if matches!(
            expression,
            PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray { .. })
        ) {
            return self.prepare_candidate_repeated_array_coercion(
                inference_root,
                candidate,
                expression,
                context_free_source,
                expected_type,
                visibility,
            );
        }
        if let PrecheckedExpression::Deferred(DeferredExpression::Tuple { elements, .. }) =
            expression
        {
            let (materialized_type, tuple, conversion) =
                if let Some(tuple) = self.types.tuple_type_data(expected_type) {
                    (expected_type, tuple, None)
                } else {
                    let Some(source_type) = context_free_source else {
                        return Ok(CoercionPreparation::Refuted);
                    };
                    let Some(tuple) = self.types.tuple_type_data(source_type) else {
                        return Ok(CoercionPreparation::Refuted);
                    };
                    let conversion = self.prepare_candidate_context_free_source_coercion(
                        inference_root,
                        candidate,
                        source_type,
                        expected_type,
                        visibility,
                    )?;
                    let CoercionPreparation::Ready(conversion) = conversion else {
                        return Ok(conversion);
                    };
                    (source_type, tuple, Some(conversion))
                };
            if tuple.elements().len() != elements.len() {
                return Ok(CoercionPreparation::Refuted);
            };
            let expected_elements = tuple.elements().to_vec();
            let mut plans = Vec::with_capacity(elements.len());
            for (element, expected_element) in elements.iter().zip(expected_elements) {
                match self.prepare_candidate_coercion(
                    inference_root,
                    candidate,
                    element,
                    None,
                    expected_element,
                    visibility,
                )? {
                    CoercionPreparation::Ready(plan) => plans.push(plan),
                    failure => return Ok(failure),
                }
            }
            let materialization = PreparedCoercion::Tuple {
                checked_type: PreparedMaterializationType::Canonical(materialized_type),
                elements: plans,
            };
            let conversion = if let Some(conversion) = conversion {
                Some(conversion)
            } else if context_free_source == Some(expected_type) {
                let conversion = self.prepare_candidate_context_free_source_coercion(
                    inference_root,
                    candidate,
                    expected_type,
                    expected_type,
                    visibility,
                )?;
                let CoercionPreparation::Ready(conversion) = conversion else {
                    return Ok(conversion);
                };
                Some(conversion)
            } else {
                None
            };
            return Ok(CoercionPreparation::Ready(match conversion {
                Some(conversion) => PreparedCoercion::SynthesizedThenConverted {
                    materialization: Box::new(materialization),
                    conversion: Box::new(conversion),
                },
                None => materialization,
            }));
        }
        if let PrecheckedExpression::Deferred(DeferredExpression::Match(expression)) = expression {
            let mut plans = Vec::with_capacity(expression.arms().len());
            for arm in expression.arms() {
                match self.prepare_candidate_coercion(
                    inference_root,
                    candidate,
                    arm.expression(),
                    None,
                    expected_type,
                    visibility,
                )? {
                    CoercionPreparation::Ready(plan) => plans.push(plan),
                    failure => return Ok(failure),
                }
            }
            return Ok(CoercionPreparation::Ready(PreparedCoercion::Match {
                checked_type: expected_type,
                arms: plans,
            }));
        }
        let preparation =
            self.prepare_coercion_with(expression, expected_type, |source, destination| {
                candidate.prepare_checked_type_convertibility(&self.types, source, destination)
            })?;
        Ok(self.prepare_user_defined_fallback(
            Some(inference_root),
            visibility,
            expression,
            expected_type,
            preparation,
        ))
    }

    /// Prepares a ground type-to-type coercion inside one candidate world.
    ///
    /// Result compatibility has no source expression to precheck, but it uses
    /// the same four-way applicability contract and produces the same durable
    /// witness plan as a checked argument.
    pub(super) fn prepare_candidate_checked_type_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &GroundCandidateInferenceWorld,
        source_type: CheckedTypeTerm,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, SolverError> {
        let preparation = match candidate.prepare_checked_type_convertibility(
            &self.types,
            source_type,
            expected_type,
        )? {
            CandidateTypeConvertibility::Proven(witness) => {
                CoercionPreparation::Ready(PreparedCoercion::Checked(witness))
            }
            CandidateTypeConvertibility::Refuted => CoercionPreparation::Refuted,
            CandidateTypeConvertibility::Indeterminate => CoercionPreparation::Indeterminate,
            CandidateTypeConvertibility::Poisoned => CoercionPreparation::Poisoned,
        };
        Ok(self.prepare_user_defined_checked_type_fallback(
            Some(inference_root),
            visibility,
            source_type,
            expected_type,
            preparation,
        ))
    }

    /// Prepares the final conversion of a completely synthesized source value.
    ///
    /// The general candidate solver may conservatively classify a compound
    /// checked source as indeterminate because it does not import structural
    /// normal forms. Context-free preflight has already established a
    /// canonical ground source here, so exact direct-conversion resolution is
    /// authoritative: a missing edge refutes this candidate instead of
    /// contaminating the entire overload set with solver indeterminacy.
    pub(super) fn prepare_candidate_context_free_source_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: &GroundCandidateInferenceWorld,
        source_type: CheckedTypeTerm,
        expected_type: CheckedTypeTerm,
        visibility: ProviderVisibilityContext,
    ) -> Result<CoercionPreparation, SolverError> {
        match candidate.prepare_checked_type_convertibility(
            &self.types,
            source_type,
            expected_type,
        )? {
            CandidateTypeConvertibility::Proven(witness) => Ok(CoercionPreparation::Ready(
                PreparedCoercion::Checked(witness),
            )),
            CandidateTypeConvertibility::Refuted => Ok(self
                .prepare_user_defined_checked_type_fallback(
                    Some(inference_root),
                    visibility,
                    source_type,
                    expected_type,
                    CoercionPreparation::Refuted,
                )),
            CandidateTypeConvertibility::Indeterminate => Ok(self
                .prepare_user_defined_checked_types(
                    Some(inference_root),
                    visibility,
                    source_type,
                    expected_type,
                )),
            CandidateTypeConvertibility::Poisoned => Ok(CoercionPreparation::Poisoned),
        }
    }

    /// Extends a non-proven built-in relation with one exact prelude query.
    fn prepare_user_defined_fallback(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        visibility: ProviderVisibilityContext,
        expression: &PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        preparation: CoercionPreparation,
    ) -> CoercionPreparation {
        let Some(source_type) = expression.value_source_type() else {
            return preparation;
        };

        self.prepare_user_defined_checked_type_fallback(
            parent_root,
            visibility,
            source_type,
            expected_type,
            preparation,
        )
    }

    /// Extends one non-proven checked-type relation with an exact prelude query.
    ///
    /// A checked compound type can be semantically closed even when the
    /// general solver conservatively classifies its non-identity relation as
    /// indeterminate. Direct conformance resolution has the stronger
    /// canonical-normal-form matcher needed to decide that case, so both
    /// expression coercion and overload-result comparison must admit the same
    /// exact declared conversion. If no declaration applies, the original
    /// indeterminacy remains authoritative rather than becoming a refutation.
    fn prepare_user_defined_checked_type_fallback(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        visibility: ProviderVisibilityContext,
        source_type: CheckedTypeTerm,
        expected_type: CheckedTypeTerm,
        preparation: CoercionPreparation,
    ) -> CoercionPreparation {
        let preserve_indeterminate = matches!(&preparation, CoercionPreparation::Indeterminate);
        let should_probe = matches!(
            &preparation,
            CoercionPreparation::Refuted | CoercionPreparation::Indeterminate
        );
        if !should_probe {
            return preparation;
        }

        let fallback = self.prepare_user_defined_checked_types(
            parent_root,
            visibility,
            source_type,
            expected_type,
        );
        if preserve_indeterminate && matches!(fallback, CoercionPreparation::Refuted) {
            preparation
        } else {
            fallback
        }
    }

    /// Probes only `Source: ImplicitlyConvertibleTo<Destination>`.
    ///
    /// Normalization and conformance preparation are allocation-free with
    /// respect to durable propositions and witnesses. The returned unique plan
    /// can therefore cross an overload-candidate boundary safely.
    fn prepare_user_defined_checked_types(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        visibility: ProviderVisibilityContext,
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
    ) -> CoercionPreparation {
        match self.prepare_direct_implicit_conversion(
            parent_root,
            visibility,
            source_type,
            destination_type,
        ) {
            DirectImplicitConversionResolution::Unique(prepared) => {
                CoercionPreparation::Ready(PreparedCoercion::UserDefined(prepared))
            }
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::MissingDirectEdge {
                    known_path: Some(path),
                },
            ) => CoercionPreparation::MissingDirectUserConversion(path),
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::MissingDirectEdge { known_path: None },
            ) => CoercionPreparation::Refuted,
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Ambiguous { providers },
            ) => CoercionPreparation::AmbiguousUserConversion {
                implementations: providers,
            },
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::RecursiveProvider { provider },
            ) => CoercionPreparation::RecursiveUserConversion {
                provider: Some(provider),
            },
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Recursive(search),
            ) => {
                debug_assert!(search.goals().len() >= 2);
                CoercionPreparation::RecursiveUserConversion { provider: None }
            }
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Quarantined { providers },
            ) => {
                debug_assert!(!providers.is_empty());
                CoercionPreparation::Poisoned
            }
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Poisoned,
            ) => CoercionPreparation::Poisoned,
            DirectImplicitConversionResolution::Failure(
                DirectImplicitConversionFailure::Indeterminate(reason),
            ) => {
                match reason {
                    DirectImplicitConversionIndeterminacy::UnsupportedCapability(capability) => {
                        let _ = capability;
                    }
                    DirectImplicitConversionIndeterminacy::Candidate { provider } => {
                        let _ = provider;
                    }
                }
                CoercionPreparation::Indeterminate
            }
        }
    }

    fn prepare_coercion_with(
        &self,
        expression: &PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        classify_checked: impl FnOnce(
            CheckedTypeTerm,
            CheckedTypeTerm,
        ) -> Result<CandidateTypeConvertibility, SolverError>,
    ) -> Result<CoercionPreparation, SolverError> {
        Ok(match expression {
            PrecheckedExpression::Checked(expression)
                if matches!(expression, HIRExpression::Error(_))
                    || expression.checked_type().contains_error() =>
            {
                CoercionPreparation::Poisoned
            }
            PrecheckedExpression::Checked(expression) => {
                match classify_checked(expression.checked_type(), expected_type)? {
                    CandidateTypeConvertibility::Proven(witness) => {
                        CoercionPreparation::Ready(PreparedCoercion::Checked(witness))
                    }
                    CandidateTypeConvertibility::Refuted => CoercionPreparation::Refuted,
                    CandidateTypeConvertibility::Indeterminate => {
                        CoercionPreparation::Indeterminate
                    }
                    CandidateTypeConvertibility::Poisoned => CoercionPreparation::Poisoned,
                }
            }
            PrecheckedExpression::Place(place) => {
                match classify_checked(place.stored_type(), expected_type)? {
                    CandidateTypeConvertibility::Proven(witness) => {
                        CoercionPreparation::Ready(PreparedCoercion::Checked(witness))
                    }
                    CandidateTypeConvertibility::Refuted => CoercionPreparation::Refuted,
                    CandidateTypeConvertibility::Indeterminate => {
                        CoercionPreparation::Indeterminate
                    }
                    CandidateTypeConvertibility::Poisoned => CoercionPreparation::Poisoned,
                }
            }
            PrecheckedExpression::Deferred(DeferredExpression::Integer { .. }) => {
                let target_contract = self
                    .target_facilities
                    .integer_literal_contract(expected_type, self.target_description);
                if self.types.is_builtin(expected_type, BuiltinType::Int)
                    || self.types.is_builtin(expected_type, BuiltinType::Int32)
                    || self.types.core_byte() == Some(expected_type)
                    || target_contract.is_some()
                {
                    CoercionPreparation::Ready(PreparedCoercion::IntegerLiteral {
                        checked_type: expected_type,
                        target_contract,
                    })
                } else {
                    CoercionPreparation::Refuted
                }
            }
            PrecheckedExpression::Deferred(DeferredExpression::String { .. }) => {
                if self.types.core_string() == Some(expected_type) {
                    CoercionPreparation::Ready(PreparedCoercion::StringLiteral {
                        checked_type: expected_type,
                    })
                } else {
                    CoercionPreparation::Refuted
                }
            }
            PrecheckedExpression::Deferred(DeferredExpression::Array { .. })
            | PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray { .. })
            | PrecheckedExpression::Deferred(DeferredExpression::OverloadSet(_))
            | PrecheckedExpression::Deferred(DeferredExpression::Call(_))
            | PrecheckedExpression::Deferred(DeferredExpression::Tuple { .. })
            | PrecheckedExpression::Deferred(DeferredExpression::Match(_)) => {
                CoercionPreparation::Indeterminate
            }
        })
    }

    /// Materializes an applicability plan only after its candidate is selected.
    pub(super) fn apply_prepared_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        plan: PreparedCoercion,
    ) -> CheckedExpressionDraft {
        self.apply_prepared_coercion_at_endpoint(inference_root, expression, plan, None)
    }

    /// Applies one plan with the exact endpoint of a selected call parameter.
    ///
    /// Most plans retain canonical destinations and ignore this argument. A
    /// structural literal checked against a fresh explicit specialization
    /// cannot own a `TypeID` during candidate probing, so its plan instead
    /// consumes this already-committed endpoint and recursively projects child
    /// endpoints from it.
    pub(super) fn apply_prepared_coercion_at_endpoint(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        plan: PreparedCoercion,
        selected_endpoint: Option<CheckedTypeTerm>,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("prepared coercion belongs to the selected root");
        // Candidate probing leaves a local as a place. Only the committed
        // candidate reaches this point, so this is the precise boundary at
        // which a value-required argument performs its place read.
        let expression = match expression {
            PrecheckedExpression::Place(place) => PrecheckedExpression::Checked(
                HIRExpression::PlaceRead(Box::new(HIRPlaceReadExpression::new(place))),
            ),
            expression => expression,
        };
        let expression = match (expression, plan) {
            (
                expression,
                PreparedCoercion::SynthesizedThenConverted {
                    materialization,
                    conversion,
                },
            ) => {
                let materialized = self
                    .apply_prepared_coercion_at_endpoint(
                        inference_root,
                        expression,
                        *materialization,
                        selected_endpoint,
                    )
                    .into_subexpression(self, inference_root);
                match *conversion {
                    PreparedCoercion::Checked(TypeConvertibilityWitness::Identity(_)) => {
                        materialized
                    }
                    conversion => self
                        .apply_prepared_coercion(
                            inference_root,
                            PrecheckedExpression::Checked(materialized),
                            conversion,
                        )
                        .into_subexpression(self, inference_root),
                }
            }
            (PrecheckedExpression::Checked(expression), PreparedCoercion::Checked(witness)) => {
                apply_type_convertibility_witness(expression, witness)
            }
            (
                PrecheckedExpression::Checked(expression),
                PreparedCoercion::UserDefined(prepared),
            ) => {
                let source_type = prepared.source_type();
                let destination_type = prepared.destination_type();
                assert_eq!(expression.checked_type(), source_type);
                let conformance =
                    self.commit_prepared_ground_conformance(*prepared.into_conformance());
                let role = self
                    .compiler_prelude_roles
                    .expect("a prepared user conversion retains validated prelude roles")
                    .implicit_conversion();
                let conformance_data = self
                    .protocols
                    .witness(conformance)
                    .expect("a committed conversion witness immediately resolves");
                let mut matching = conformance_data
                    .requirement_implementations()
                    .iter()
                    .copied()
                    .filter(|mapping| {
                        mapping.requirement().content() == role.conversion_requirement().content()
                    });
                let requirement = matching
                    .next()
                    .expect("the validated conversion conformance implements its role requirement");
                assert!(
                    matching.next().is_none(),
                    "one conformance cannot implement the conversion requirement twice"
                );
                let witness = UserDefinedTypeConversionWitness::new(
                    source_type,
                    destination_type,
                    conformance,
                    requirement,
                );
                apply_type_convertibility_witness(
                    expression,
                    TypeConvertibilityWitness::UserDefined(Box::new(witness)),
                )
            }
            (
                PrecheckedExpression::Deferred(DeferredExpression::Integer {
                    span,
                    magnitude_text,
                    is_negative,
                }),
                PreparedCoercion::IntegerLiteral {
                    checked_type,
                    target_contract,
                },
            ) => self.materialize_integer_literal(
                inference_root,
                span,
                magnitude_text,
                is_negative,
                checked_type,
                target_contract,
            ),
            (
                PrecheckedExpression::Deferred(DeferredExpression::String { span, decoded }),
                PreparedCoercion::StringLiteral { checked_type },
            ) => string_literals::materialize_string_literal(span, decoded, checked_type),
            (
                PrecheckedExpression::Deferred(DeferredExpression::Array {
                    span,
                    elements,
                    element_type_question,
                }),
                PreparedCoercion::Array {
                    checked_type,
                    elements: plans,
                },
            ) => {
                let checked_type = checked_type.resolve(selected_endpoint);
                self.apply_prepared_array_coercion(
                    inference_root,
                    span,
                    elements,
                    element_type_question,
                    checked_type,
                    plans,
                )
            }
            (
                PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                    span,
                    element,
                    count,
                }),
                PreparedCoercion::RepeatedArray {
                    checked_type,
                    element: plan,
                },
            ) => {
                let checked_type = checked_type.resolve(selected_endpoint);
                let array = self
                    .types
                    .array_type_data(checked_type)
                    .expect("a selected repeated-Array plan resolves to an Array");
                assert_eq!(
                    array.count(),
                    &count,
                    "candidate preparation preserves the written repeated count",
                );
                if !self.validate_repeated_array_element(
                    inference_root,
                    element.span(),
                    array.element(),
                ) {
                    self.recover_deferred_expression_questions(inference_root, &element);
                    return CheckedExpressionDraft::durable(
                        owner,
                        HIRExpression::Error(HIRErrorExpression::new(span, checked_type)),
                    );
                }
                let checked_element = self
                    .apply_prepared_coercion_at_endpoint(
                        inference_root,
                        *element,
                        *plan,
                        Some(array.element()),
                    )
                    .into_subexpression(self, inference_root);
                self.publish_repeated_array_expression(span, checked_element, count, checked_type)
            }
            (
                PrecheckedExpression::Deferred(DeferredExpression::Tuple { span, elements }),
                PreparedCoercion::Tuple {
                    checked_type,
                    elements: plans,
                },
            ) => {
                let checked_type = checked_type.resolve(selected_endpoint);
                assert_eq!(
                    elements.len(),
                    plans.len(),
                    "a selected contextual tuple plan covers every written element",
                );
                let tuple_elements = self
                    .types
                    .tuple_type_data(checked_type)
                    .expect("a prepared tuple plan resolves to an authenticated tuple")
                    .elements()
                    .to_vec();
                let checked_elements = elements
                    .into_iter()
                    .zip(plans)
                    .zip(tuple_elements)
                    .map(|((element, plan), endpoint)| {
                        self.apply_prepared_coercion_at_endpoint(
                            inference_root,
                            element,
                            plan,
                            Some(endpoint),
                        )
                        .into_subexpression(self, inference_root)
                    })
                    .collect::<Vec<_>>();
                HIRExpression::Tuple(Box::new(super::HIRTupleExpression::new(
                    &self.types,
                    span,
                    checked_elements,
                    checked_type,
                )))
            }
            (
                PrecheckedExpression::Deferred(DeferredExpression::Match(expression)),
                PreparedCoercion::Match {
                    checked_type,
                    arms: plans,
                },
            ) => {
                let (span, scrutinee, source_arms, decision) = expression.into_parts();
                assert_eq!(
                    source_arms.len(),
                    plans.len(),
                    "a prepared match coercion retains one plan per source arm"
                );
                let arms = source_arms
                    .into_iter()
                    .zip(plans)
                    .enumerate()
                    .map(|(index, (arm, plan))| {
                        let (arm_span, pattern, source) = arm.into_parts();
                        let expression = self
                            .apply_prepared_coercion(inference_root, source, plan)
                            .into_subexpression(self, inference_root);
                        crate::HIRMatchExpressionArm::new(
                            crate::HIRMatchArmIndex::new(index),
                            arm_span,
                            pattern,
                            expression,
                        )
                    })
                    .collect();
                HIRExpression::Match(Box::new(crate::HIRMatchExpression::new(
                    span,
                    scrutinee,
                    arms,
                    decision,
                    checked_type,
                )))
            }
            (
                PrecheckedExpression::Deferred(DeferredExpression::Call(call)),
                PreparedCoercion::Call(selected),
            ) => self.materialize_prepared_nested_call(inference_root, *call, *selected),
            _ => unreachable!("a prepared coercion is applied to the expression that produced it"),
        };
        CheckedExpressionDraft::durable(owner, expression)
    }

    fn diagnose_ambiguous_user_conversion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        implementations: &[DeclRef],
    ) -> CheckedExpressionDraft {
        let span = expression.span();
        let source_type = expression
            .value_source_type()
            .expect("only a ground value source can have ambiguous conversion evidence");
        let source_display = format_diagnostic_display(&self.types.display(source_type));
        let destination_display = format_diagnostic_display(&self.types.display(expected_type));
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "implicit conversion from `{source_display}` to `{destination_display}` is ambiguous"
            ),
            Label::new(
                span,
                format!(
                    "more than one visible conformance proves `{source_display}: ImplicitlyConvertibleTo<{destination_display}>`"
                ),
            ),
        );
        for implementation in implementations {
            let binding = self
                .declarations
                .content(implementation.content())
                .map(|content| content.binding());
            if let Some(implementation_span) =
                binding.and_then(|binding| self.declarations.diagnostic_span_for_binding(binding))
            {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    implementation_span,
                    "this conformance supplies the same direct conversion",
                ));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("ambiguous coercion recovery belongs to the active root");
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
        )
    }

    /// Explains why a visible transitive route cannot satisfy one coercion.
    fn diagnose_missing_direct_user_conversion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        path: &KnownImplicitConversionPath,
    ) -> CheckedExpressionDraft {
        let span = expression.span();
        self.emit_missing_direct_user_conversion_diagnostic(
            inference_root,
            span,
            path.source_type(),
            path.destination_type(),
            path,
        );
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("missing direct conversion recovery belongs to the active root");
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
        )
    }

    /// Emits the terminal diagnostic for an inadmissible transitive route.
    pub(super) fn emit_missing_direct_user_conversion_diagnostic(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        source_type: CheckedTypeTerm,
        destination_type: CheckedTypeTerm,
        path: &KnownImplicitConversionPath,
    ) {
        let source_display = format_diagnostic_display(&self.types.display(source_type));
        let destination_display = format_diagnostic_display(&self.types.display(destination_type));
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "implicit conversion from `{source_display}` to `{destination_display}` requires a direct declaration"
            ),
            Label::new(
                span,
                "visible transitive conversion paths are not admissible evidence",
            ),
        );
        for edge in path.edges() {
            let binding = self
                .declarations
                .content(edge.provider().content())
                .map(|content| content.binding());
            if let Some(provider_span) =
                binding.and_then(|binding| self.declarations.declaration_span_for_binding(binding))
            {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    provider_span,
                    "this declaration contributes one edge to the known path",
                ));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Rejects a conversion requirement that attempts to prove itself.
    fn diagnose_recursive_user_conversion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        provider: Option<DeclRef>,
    ) -> CheckedExpressionDraft {
        let span = expression.span();
        self.emit_recursive_user_conversion_diagnostic(inference_root, span, provider);
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("recursive conversion recovery belongs to the active root");
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
        )
    }

    /// Emits the terminal diagnostic for a re-entrant direct conversion proof.
    pub(super) fn emit_recursive_user_conversion_diagnostic(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        provider: Option<DeclRef>,
    ) {
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            "implicit conversion implementation depends on itself",
            Label::new(
                span,
                "this conversion implementation would need its own unfinished evidence",
            ),
        );
        if let Some(provider) = provider {
            let binding = self
                .declarations
                .content(provider.content())
                .map(|content| content.binding());
            if let Some(provider_span) =
                binding.and_then(|binding| self.declarations.declaration_span_for_binding(binding))
            {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    provider_span,
                    "this conformance is the recursively selected conversion provider",
                ));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    pub(super) fn diagnose_failed_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
        expected_type: CheckedTypeTerm,
        secondary_label: Option<Label>,
    ) -> CheckedExpressionDraft {
        let span = expression.span();
        let (message, label) = match &expression {
            PrecheckedExpression::Checked(expression) => (
                format!(
                    "expected `{}`, found `{}`",
                    format_diagnostic_display(&self.types.display(expected_type)),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ),
                "expression has the wrong type",
            ),
            PrecheckedExpression::Place(place) => (
                format!(
                    "expected `{}`, found `{}`",
                    format_diagnostic_display(&self.types.display(expected_type)),
                    format_diagnostic_display(&self.types.display(place.stored_type()))
                ),
                "expression has the wrong type",
            ),
            PrecheckedExpression::Deferred(DeferredExpression::Integer { .. }) => (
                format!(
                    "expected `{}`, found integer literal",
                    format_diagnostic_display(&self.types.display(expected_type))
                ),
                "expression has the wrong type",
            ),
            PrecheckedExpression::Deferred(DeferredExpression::String { .. }) => (
                format!(
                    "expected `{}`, found string literal",
                    format_diagnostic_display(&self.types.display(expected_type))
                ),
                "expression has the wrong type",
            ),
            PrecheckedExpression::Deferred(DeferredExpression::Array {
                elements,
                element_type_question,
                ..
            }) => {
                let is_empty = elements.is_empty();
                self.recover_array_questions(
                    inference_root,
                    elements,
                    *element_type_question,
                );
                (
                    format!(
                        "cannot check {} array literal against `{}`",
                        if is_empty { "an empty" } else { "this" },
                        format_diagnostic_display(&self.types.display(expected_type))
                    ),
                    "the destination is not a fixed Array with a matching count",
                )
            }
            PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                element,
                ..
            }) => {
                self.recover_deferred_expression_questions(inference_root, element);
                (
                    format!(
                        "cannot check this repeated Array against `{}`",
                        format_diagnostic_display(&self.types.display(expected_type))
                    ),
                    "the destination is not a fixed Array with the same count",
                )
            }
            PrecheckedExpression::Deferred(DeferredExpression::OverloadSet(_)) => (
                "function values are not implemented yet".to_owned(),
                "this name denotes overloaded function declarations, but only direct calls can use it yet",
            ),
            PrecheckedExpression::Deferred(DeferredExpression::Call(_)) => {
                unreachable!("deferred calls are resolved before coercion failure policy")
            }
            PrecheckedExpression::Deferred(DeferredExpression::Tuple { .. }) => (
                format!(
                    "expected `{}`, found tuple value",
                    format_diagnostic_display(&self.types.display(expected_type))
                ),
                "this tuple does not have the required structural shape",
            ),
            PrecheckedExpression::Deferred(DeferredExpression::Match(_)) => {
                unreachable!("deferred matches are resolved before coercion failure policy")
            }
        };
        let mut diagnostic = Diagnostic::new(Severity::Error, message, Label::new(span, label));
        if let Some(secondary_label) = secondary_label {
            diagnostic = diagnostic.with_secondary_label(secondary_label);
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("coercion recovery belongs to the selected root");
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Error(HIRErrorExpression::new(span, expected_type)),
        )
    }

    /// Completes a prechecked expression without an expected type.
    ///
    /// Checked values pass through unchanged, while a readable place becomes
    /// an explicit HIR read. Contextual terms use their language defaults when
    /// the bootstrap type vocabulary can express them; otherwise synthesis
    /// diagnoses the capability boundary and produces checked error recovery.
    pub(super) fn synthesize_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: PrecheckedExpression,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("synthesis occurs inside the active inference root");
        match expression {
            PrecheckedExpression::Checked(expression) => {
                CheckedExpressionDraft::durable(owner, expression)
            }
            PrecheckedExpression::Place(place) => CheckedExpressionDraft::durable(
                owner,
                HIRExpression::PlaceRead(Box::new(HIRPlaceReadExpression::new(place))),
            ),
            PrecheckedExpression::Deferred(DeferredExpression::Array {
                span,
                elements,
                element_type_question,
            }) => self.synthesize_array_expression(
                inference_root,
                span,
                elements,
                element_type_question,
            ),
            PrecheckedExpression::Deferred(DeferredExpression::RepeatedArray {
                span,
                element,
                count,
            }) => self.synthesize_repeated_array_expression(inference_root, span, *element, count),
            PrecheckedExpression::Deferred(DeferredExpression::Integer {
                span,
                magnitude_text,
                is_negative,
            }) => CheckedExpressionDraft::durable(
                owner,
                self.materialize_integer_literal(
                    inference_root,
                    span,
                    magnitude_text,
                    is_negative,
                    self.types.int(),
                    None,
                ),
            ),
            PrecheckedExpression::Deferred(DeferredExpression::String { span, decoded }) => {
                if let Some(string) = self.types.core_string() {
                    CheckedExpressionDraft::durable(
                        owner,
                        string_literals::materialize_string_literal(span, decoded, string),
                    )
                } else {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "cannot synthesize a string literal without `Core.String`",
                            Label::new(
                                span,
                                "activate the authenticated Core component for String values",
                            ),
                        ),
                    );
                    CheckedExpressionDraft::durable(
                        owner,
                        HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
                    )
                }
            }
            PrecheckedExpression::Deferred(DeferredExpression::OverloadSet(overloads)) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "function values are not implemented yet",
                        Label::new(
                            overloads.span(),
                            "this name denotes overloaded function declarations, but only direct calls can use it yet",
                        ),
                    ),
                );
                CheckedExpressionDraft::durable(
                    owner,
                    HIRExpression::Error(HIRErrorExpression::new(
                        overloads.span(),
                        self.types.error(),
                    )),
                )
            }
            PrecheckedExpression::Deferred(DeferredExpression::Call(call)) => {
                let call = self.resolve_deferred_call(inference_root, *call, None);
                CheckedExpressionDraft::durable(owner, call)
            }
            PrecheckedExpression::Deferred(DeferredExpression::Tuple { span, elements }) => {
                self.synthesize_tuple_expression(inference_root, span, elements)
            }
            PrecheckedExpression::Deferred(DeferredExpression::Match(expression)) => {
                self.synthesize_match_expression(inference_root, *expression)
            }
        }
    }

    /// Completes one source integer through four explicit semantic phases.
    ///
    /// First authenticated type identity selects the contextual range. Source
    /// decoding then produces a signed mathematical value without publishing
    /// HIR. Range admission validates that value against the selected Lace or
    /// foreign contract. Only a successful value reaches HIR publication;
    /// either earlier failure emits one diagnostic and publishes a typed error
    /// expression so downstream stages cannot observe unchecked integer data.
    ///
    fn materialize_integer_literal(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        magnitude_text: String,
        is_negative: bool,
        checked_type: CheckedTypeTerm,
        target_contract: Option<TargetIntegerLiteralContract>,
    ) -> HIRExpression {
        // Phase 1: select range authority from already-authenticated meaning.
        let range_context = if let Some(contract) = target_contract {
            IntegerLiteralRangeContext::Target(contract)
        } else if self.types.core_byte() == Some(checked_type) {
            IntegerLiteralRangeContext::CoreByte
        } else if self.types.is_builtin(checked_type, BuiltinType::Int32) {
            IntegerLiteralRangeContext::Int32
        } else {
            assert!(
                self.types.is_builtin(checked_type, BuiltinType::Int),
                "contextual integer materialization receives authenticated integer meaning",
            );
            IntegerLiteralRangeContext::Int {
                layout: self
                    .target_description
                    .lace_data_layout()
                    .map(|layout| layout.int()),
            }
        };

        // Phases 2 and 3: decode source, then admit it to the contextual range.
        let decoded =
            decode_signed_integer_literal_value(&magnitude_text, is_negative).map_err(|error| {
                match error {
                    IntegerLiteralMagnitudeError::InvalidSpelling => {
                        IntegerLiteralFailure::invalid_spelling()
                    }
                    IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier => {
                        range_context.carrier_overflow_failure(self.target_description, is_negative)
                    }
                }
            });
        let value = decoded
            .and_then(|value| range_context.admit(self.target_description, value, is_negative));
        let value = match value {
            Ok(value) => value,
            Err(failure) => {
                self.emit_inference_diagnostic(inference_root, failure.into_diagnostic(span));
                return HIRExpression::Error(HIRErrorExpression::new(span, checked_type));
            }
        };

        // Phase 4: only a decoded and range-proven value enters checked HIR.
        let text = if is_negative {
            format!("-{magnitude_text}")
        } else {
            magnitude_text
        };
        HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
            span,
            text,
            value,
            checked_type,
        })
    }
}

/// Records selected evidence around the checked operand it proves convertible.
///
/// Witness application is pure: ownership and relation classification have
/// already happened, and checked HIR construction verifies the remaining
/// source-type agreement.
fn apply_type_convertibility_witness(
    expression: HIRExpression,
    witness: TypeConvertibilityWitness,
) -> HIRExpression {
    HIRExpression::Coercion(Box::new(HIRCoercionExpression::new(expression, witness)))
}

/// Maps one decoder-relative byte range back into its literal source.
///
/// The decoder deliberately has no dependency on source ownership. Elaboration
/// is the first layer that owns an absolute token span, so it seals the
/// relative provenance into a diagnostic coordinate here.
fn string_literal_subspan(literal: Span, relative_start: usize, relative_end: usize) -> Span {
    Span::new(
        literal.source_id(),
        BytePosition::new(literal.start().offset() + relative_start),
        BytePosition::new(literal.start().offset() + relative_end),
    )
    .expect("decoder ranges preserve increasing byte positions")
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};

    use super::*;
    use crate::{
        CheckedProgram, HIRDeclaration, HIRStatement, TypeConvertibilityClassification,
        UniverseLevel,
    };

    fn test_span(text: &str) -> Span {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("elaboration-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");

        source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the test text should form one valid span")
    }

    fn checked_test_program(text: &str) -> CheckedProgram {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the elaboration fixture");
        let source_id = sources.add_source("elaboration-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the test text should form one valid span");
        let lexed =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let module =
            lace_syntax::parse_module_chunk(&lexed, TokenRange::new(0, lexed.tokens().len()))
                .expect("test source should parse");

        crate::check_module(crate::KernelSyntaxInput::new(kernel.module()), &module)
            .expect("test source should check")
    }

    fn begin_test_root(checker: &mut SemanticChecker<'_>) -> ActiveInferenceRoot {
        checker
            .solver
            .begin_inference_root(
                &checker.types,
                None,
                crate::solver::InferenceRootBoundary::Synthetic,
            )
            .expect("the test expression begins a synthetic root")
    }

    fn finish_test_expression(
        checker: &mut SemanticChecker<'_>,
        mut root: ActiveInferenceRoot,
        draft: CheckedExpressionDraft,
    ) -> HIRExpression {
        let mut solved = checker
            .solver
            .solve_inference_root(&checker.types, &mut root)
            .expect("the test expression root solves");
        let expression = draft
            .zonk(checker, &solved)
            .expect("the test draft zonks to durable HIR");
        let diagnostics = checker
            .solver
            .finish_inference_root(&mut solved)
            .expect("the test expression root finishes");
        checker.route_inference_diagnostics(diagnostics);
        expression
    }

    #[test]
    fn integer_synthesis_uses_the_documented_default_type() {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for integer synthesis");
        let mut checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        let span = test_span("42");
        let expression = PrecheckedExpression::Deferred(DeferredExpression::Integer {
            span,
            magnitude_text: "42".to_owned(),
            is_negative: false,
        });
        let root = begin_test_root(&mut checker);
        let draft = checker.synthesize_expression(&root, expression);
        let expression = finish_test_expression(&mut checker, root, draft);

        let HIRExpression::IntegerLiteral(expression) = expression else {
            panic!("integer synthesis should produce checked literal HIR");
        };

        assert_eq!(expression.span(), span);
        assert_eq!(expression.text(), "42");
        assert_eq!(expression.checked_type(), checker.types.int());
        assert!(checker.diagnostics.is_empty());
    }

    #[test]
    fn synthesis_passes_an_already_checked_expression_through_unchanged() {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for checked-expression synthesis");
        let mut checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        let checked = HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
            span: test_span("7"),
            text: "7".to_owned(),
            value: 7,
            checked_type: checker.types.int(),
        });

        let root = begin_test_root(&mut checker);
        let draft =
            checker.synthesize_expression(&root, PrecheckedExpression::Checked(checked.clone()));
        let synthesized = finish_test_expression(&mut checker, root, draft);

        assert_eq!(synthesized, checked);
        assert!(checker.diagnostics.is_empty());
    }

    #[test]
    fn coercing_error_typed_hir_changes_only_its_recovery_type() {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for coercion recovery");
        let mut checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        let span = test_span("missing");
        let poisoned = HIRExpression::Error(HIRErrorExpression::new(span, checker.types.error()));
        let expected_type = checker.types.int32();
        let visibility = checker.provider_visibility_context(checker.declarations.module_scope());
        let root = begin_test_root(&mut checker);
        let draft = checker.coerce_expression(
            &root,
            PrecheckedExpression::Checked(poisoned),
            expected_type,
            visibility,
        );
        let recovered = finish_test_expression(&mut checker, root, draft);

        let HIRExpression::Error(recovered) = recovered else {
            panic!("poisoned HIR should remain checked error recovery");
        };

        assert_eq!(recovered.span(), span);
        assert_eq!(recovered.checked_type(), expected_type);
        assert!(
            checker.diagnostics.is_empty(),
            "coercion must not duplicate the diagnostic that created poison"
        );
    }

    #[test]
    fn checked_true_subtype_coercion_records_its_witness_and_derived_endpoints() {
        let checked = checked_test_program("func selected_type<T>() -> Type { return T }\n");
        let [HIRDeclaration::Generic(generic)] = checked.primary_hir_module().declarations() else {
            panic!("test source should produce one generic declaration");
        };
        let HIRDeclaration::Function(function) = generic.inner_declaration() else {
            panic!("the generic should wrap one function");
        };
        let [HIRStatement::Return(return_statement)] = function.body().statements() else {
            panic!("the test function should contain one return statement");
        };
        let HIRExpression::Coercion(identity_coercion) = return_statement.expression() else {
            panic!("the source return should retain its identity coercion");
        };
        let HIRExpression::ParameterReference(_) = identity_coercion.operand() else {
            panic!("the valid Type-valued operand should be a generic parameter reference");
        };
        let checked_operand = identity_coercion.operand().clone();
        let span = checked_operand.span();
        let source_type = checked.types().type_classifier();
        assert_eq!(checked_operand.checked_type(), source_type);
        let destination_type = checked.types().universe(UniverseLevel::new(1));
        let TypeConvertibilityClassification::Convertible(witness) = checked
            .types()
            .classify_type_convertibility(source_type, destination_type)
            .expect("both test types belong to the checked program")
        else {
            panic!("Type should be convertible to Universe(1)");
        };

        let HIRExpression::Coercion(coercion) =
            apply_type_convertibility_witness(checked_operand, witness)
        else {
            panic!("a true subtype should produce explicit coercion HIR");
        };
        let TypeConvertibilityWitness::TrueSubtype(witness) = coercion.witness() else {
            panic!("Type-to-Universe(1) coercion should retain true-subtype evidence");
        };

        assert_eq!(witness.subtype(), source_type);
        assert_eq!(witness.supertype(), destination_type);
        assert_eq!(coercion.operand().checked_type(), source_type);
        assert_eq!(coercion.span(), span);
        assert_eq!(coercion.checked_type(), destination_type);
    }

    #[test]
    #[should_panic(expected = "coercion witness source type must match the checked operand type")]
    fn applying_a_witness_to_a_different_operand_type_violates_the_hir_invariant() {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for the coercion invariant fixture");
        let checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        let int32 = checker.types.int32();
        let TypeConvertibilityClassification::Convertible(witness) = checker
            .types
            .classify_type_convertibility(int32, int32)
            .expect("the test types belong to one semantic program")
        else {
            panic!("a type should be convertible to itself");
        };
        let mismatched_operand = HIRExpression::IntegerLiteral(HIRIntegerLiteralExpression {
            span: test_span("7"),
            text: "7".to_owned(),
            value: 7,
            checked_type: checker.types.int(),
        });

        let _ = apply_type_convertibility_witness(mismatched_operand, witness);
    }
}
