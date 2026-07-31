//! Transactional selection of a direct call from a same-named declaration set.
//!
//! An overloaded call has two kinds of state that must not be confused. Its
//! source meaning—callee spelling, candidates, written labels, and prechecked
//! expressions—is durable enough to defer. A pure preflight first maps that
//! evidence to each callable signature. Declarations with incompatible labels
//! or arity never receive candidate-local inference state, and their mismatch
//! explanations disappear once any callable signature matches.
//!
//! Matching declarations partition by the exact authorization written at the
//! call: unmarked calls admit safe candidates, while marked calls admit unsafe
//! candidates. The admitted class receives isolated child worlds first. Only
//! when every admitted candidate is definitively refuted does the opposite
//! class receive child worlds, and a fully viable member of that class justifies
//! a missing- or redundant-marker diagnostic. No opposite-class transaction is
//! committed merely to explain that diagnostic.
//!
//! Within the admitted class, only a selected child's delta may reach the
//! enclosing statement root. The selector ranks a vector of argument
//! conversions and, when known, a result conversion.
//! Conversion quality is deliberately only a partial order: a candidate wins
//! when it is no worse at every site and strictly better at least one site, and
//! selection requires that candidate to dominate every viable alternative.
//! Labels contribute no ranking quality. Each candidate retains diagnostic-free
//! coercion plans rather than checked HIR. Once comparison finds a unique
//! universal dominator, its transaction commits and those exact plans
//! materialize the call in canonical parameter order. Rejections remain
//! structured data used by one call-site diagnostic; they are never emitted as
//! speculative standalone errors.
//!
//! An explicit generic clause follows the same ownership rule. Most source
//! terms cross into candidate-independent compile-time meaning once. A source
//! integer deliberately remains a signed mathematical value until each
//! candidate's normalized telescope slot selects `Int` or `Int32`; candidate
//! order therefore cannot preselect its identity or range. Each candidate only
//! prepares a sealed specialization plan in its child world. The selected plan
//! is consumed to intern one environment and demand one specialized callable
//! fact; every other plan disappears without rollback.
//!
//! Substitution may make a callable endpoint ground without giving a newly
//! composed Array or tuple durable type identity. Candidate checking therefore
//! probes structural literals against the immutable prepared endpoint tree,
//! not only the `TypeStore`. Its coercion plan records that the winner's exact
//! endpoint will supply HIR identity after specialization commits. Pending
//! shapes outside that structural contract remain selection-blocking rather
//! than being misclassified as refutations, and retain a focused capability
//! reason for the terminal diagnostic.
//!
//! An omitted generic clause creates candidate-local existentials for the
//! declaration's telescope. Checked argument types and an expected result type
//! constrain those variables without contributing provisional ranking evidence.
//! A viable candidate must close and solve every local before its ground
//! specialization is prepared and classified by the ordinary conversion path.
//! Unsolved or contradictory locals reject only that candidate; selecting it is
//! the sole operation that commits both solver effects and specialization state.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;

use super::{
    argument_matching::{
        match_arguments, ArgumentMatch, ArgumentMatchFailure, ArgumentNotation, MatchableParameter,
        ParameterProvision, UnexpectedLabelContext, ValidatedWrittenArguments, WrittenArgument,
    },
    callable_instantiation::{
        CallableSpecializationInstantiationError, PreparedCallableSignature,
        PreparedCallableSpecialization,
    },
    compile_time::CompileTimeNormalizer,
    conformance_resolution::{
        PreparedGroundConformanceResolution, PreparedGroundConformanceWitness,
        StructuralProtocolProposition,
    },
    elaboration::{
        CoercionPreparation, ContextFreeSourceTypeProvenance, ContextFreeSynthesis,
        PrecheckedExpression, PreparedCoercion,
    },
    implicit_conversions::KnownImplicitConversionPath,
    solver::{
        ActiveInferenceRoot, CandidateConstraintOutcome, CandidateImportedTypeValue,
        CandidateInferenceClosure, CandidateInferenceTerm, CandidateInferenceTransaction,
        CandidateInferenceWorld, CandidateLocalInferenceClosure, CandidateTypeImportFailure,
        GroundCandidateInferenceWorld, InferenceOrigin, SolutionPreference,
    },
    specialization::{
        GenericSpecializationError, PreparedGenericArgumentPrefix, SourceSpecializationArgument,
        SpecializationArgument,
    },
    ActiveInoutArgument, CallableEffects, CallableParameterSignature, CallableSignature,
    CheckedTypeTerm, ConformanceEvidence, ConformanceResolutionError, DeclContent, DeclContentKind,
    DeclOrigin, DeclRef, GenericConformanceRequirement, GenericSignature, HIRCallArgument,
    HIRCallAuthorization, HIRCallExpression, HIRCallSite, HIRErrorExpression, HIRExpression,
    OperatorCallableRole, OperatorDeclarationID, ParameterPassingMode, ProtocolConstructorID,
    ProviderVisibilityContext, SemanticChecker, SynthesizedDeclRole, TypeConvertibilityWitness,
};

/// A reader-facing callable inventory preserved until contextual selection.
///
/// Ordinary calls populate the inventory from validated nearest-scope lookup;
/// operator calls populate it from exact metadata identity across providers.
/// Both retain one diagnostic spelling and source anchor, but candidate
/// selection consumes only stable declaration references.
pub(super) struct DeferredOverloadSet {
    name: String,
    span: Span,
    candidates: Box<[DeclRef]>,
}

impl DeferredOverloadSet {
    /// Creates one immutable candidate inventory at a source use.
    pub(super) fn new(
        name: impl Into<String>,
        span: Span,
        candidates: impl Into<Box<[DeclRef]>>,
    ) -> Self {
        Self {
            name: name.into(),
            span,
            candidates: candidates.into(),
        }
    }

    /// Returns the source spelling used in overload diagnostics.
    pub(super) fn name(&self) -> &str {
        &self.name
    }

    /// Returns the written callee or operator anchor.
    pub(super) fn span(&self) -> Span {
        self.span
    }

    fn candidates(&self) -> &[DeclRef] {
        &self.candidates
    }
}

/// Source notation that produced one deferred call.
///
/// Named syntax enforces its candidate-independent written labels. The operator
/// alternative instead lets left and right positions implicitly satisfy the two
/// callable slots, so labels add neither viability nor ranking evidence.
///
#[derive(Clone, Copy)]
enum DeferredCallSite {
    Named,
    InfixOperator(OperatorDeclarationID),
}

impl DeferredCallSite {
    /// Selects the label policy contributed by this source notation.
    ///
    fn argument_notation(self) -> ArgumentNotation {
        match self {
            Self::Named => ArgumentNotation::ExplicitLabels,
            Self::InfixOperator(_) => ArgumentNotation::ImplicitPositional,
        }
    }

    /// Converts deferred notation into public HIR provenance after selection.
    ///
    fn materialize(self, callee: &DeferredOverloadSet) -> HIRCallSite {
        match self {
            Self::Named => HIRCallSite::Named {
                spelling: callee.name.clone(),
                callee_span: callee.span,
            },
            Self::InfixOperator(declaration) => HIRCallSite::InfixOperator {
                declaration,
                spelling: callee.name.clone(),
                operator_span: callee.span,
            },
        }
    }
}

/// Complete source identity of one already-associated infix occurrence.
#[derive(Clone, Copy)]
pub(super) struct InfixOperatorCallSource<'source> {
    application_span: Span,
    operator: OperatorDeclarationID,
    spelling: &'source str,
    operator_span: Span,
}

impl<'source> InfixOperatorCallSource<'source> {
    /// Captures an associated application's complete semantic and source identity.
    pub(super) fn new(
        application_span: Span,
        operator: OperatorDeclarationID,
        spelling: &'source str,
        operator_span: Span,
    ) -> Self {
        Self {
            application_span,
            operator,
            spelling,
            operator_span,
        }
    }
}

/// Checked lexical/module-provider context shared by one operator use.
///
/// The visibility value authenticates both the exact lexical scope and its
/// owning module's provider closure. Generic requirements add the abstract
/// evidence available at that same use site; neither component is
/// candidate-specific.
#[derive(Clone, Copy)]
pub(super) struct OperatorCallEnvironment<'context> {
    visibility: ProviderVisibilityContext,
    available_requirements: &'context [GenericConformanceRequirement],
}

impl<'context> OperatorCallEnvironment<'context> {
    /// Captures checked provider visibility and abstract evidence at a call.
    pub(super) fn new(
        visibility: ProviderVisibilityContext,
        available_requirements: &'context [GenericConformanceRequirement],
    ) -> Self {
        Self {
            visibility,
            available_requirements,
        }
    }
}

/// Candidate-independent evidence and expression state for one argument list.
///
/// Construction proves that the two sequences remain aligned in source
/// evaluation order. The private representation prevents later call paths from
/// retaining labels without expressions, or expressions without the exact
/// label and span evidence used during candidate matching.
///
pub(super) struct PrecheckedCallArguments {
    written: ValidatedWrittenArguments,
    expressions: Box<[PrecheckedExpression]>,
}

impl PrecheckedCallArguments {
    /// Joins validated source evidence to its prechecked expressions.
    ///
    pub(super) fn new(
        written: ValidatedWrittenArguments,
        expressions: impl Into<Box<[PrecheckedExpression]>>,
    ) -> Self {
        let expressions = expressions.into();
        assert_eq!(
            expressions.len(),
            written.arguments().len(),
            "prechecked expressions must parallel validated written arguments",
        );
        Self {
            written,
            expressions,
        }
    }

    /// Synthesizes unlabeled evidence for notation that supplies positions.
    ///
    fn implicit_positional(expressions: impl Into<Box<[PrecheckedExpression]>>) -> Self {
        let expressions = expressions.into();
        let written = ValidatedWrittenArguments::try_new(
            expressions
                .iter()
                .map(|argument| WrittenArgument::new(argument.span(), None))
                .collect::<Vec<_>>(),
        )
        .expect("implicit positional notation cannot contain duplicate labels");
        Self::new(written, expressions)
    }

    /// Returns expression state in source evaluation order.
    ///
    fn expressions(&self) -> &[PrecheckedExpression] {
        &self.expressions
    }

    /// Returns validated label and source-span evidence in the same order.
    ///
    fn written(&self) -> &ValidatedWrittenArguments {
        &self.written
    }

    /// Consumes both aligned sequences after candidate selection.
    ///
    fn into_parts(self) -> (ValidatedWrittenArguments, Box<[PrecheckedExpression]>) {
        (self.written, self.expressions)
    }
}

/// A direct call preserved until contextual candidate selection can finish.
///
/// The inventory, source notation, exact authorization, generic clause,
/// argument boundary, and lexical conformance environment together contain
/// every durable input. Solver worlds and coercion plans are intentionally
/// absent until resolution.
///
pub(super) struct DeferredCall {
    span: Span,
    callee: DeferredOverloadSet,
    call_site: DeferredCallSite,
    authorization: HIRCallAuthorization,
    explicit_generic_arguments: Option<DeferredExplicitGenericArguments>,
    arguments: PrecheckedCallArguments,
    visibility: ProviderVisibilityContext,
    available_requirements: Box<[GenericConformanceRequirement]>,
}

/// Source identity retained when a deferred call becomes checked HIR.
///
/// Candidate preparation owns inferred types, conversions, and solver state;
/// these fields instead describe the one call occurrence shared by every
/// candidate. Passing them as one record keeps materialization coupled to that
/// source occurrence without growing an argument list as syntax gains evidence.
struct SelectedCallSource {
    span: Span,
    callee: DeferredOverloadSet,
    call_site: DeferredCallSite,
    authorization: HIRCallAuthorization,
}

impl DeferredCall {
    /// Preserves one named call for contextual candidate selection.
    ///
    /// `authorization` retains whether source marked this exact call and, when
    /// marked, the token span used by HIR and diagnostics. Construction does not
    /// decide which effect class the marker admits; resolution applies that
    /// policy after candidate-independent argument matching.
    ///
    pub(super) fn new(
        span: Span,
        callee: DeferredOverloadSet,
        authorization: HIRCallAuthorization,
        explicit_generic_arguments: Option<DeferredExplicitGenericArguments>,
        arguments: PrecheckedCallArguments,
        visibility: ProviderVisibilityContext,
        available_requirements: impl Into<Box<[GenericConformanceRequirement]>>,
    ) -> Self {
        Self {
            span,
            callee,
            call_site: DeferredCallSite::Named,
            authorization,
            explicit_generic_arguments,
            arguments,
            visibility,
            available_requirements: available_requirements.into(),
        }
    }

    /// Creates a two-operand call whose labels are implicit in operator position.
    ///
    /// The initial unsafe expression wraps named call syntax rather than infix
    /// notation, so an internally deferred operator occurrence is unmarked.
    ///
    pub(super) fn infix_operator(
        span: Span,
        operator: OperatorDeclarationID,
        callee: DeferredOverloadSet,
        arguments: impl Into<Box<[PrecheckedExpression]>>,
        visibility: ProviderVisibilityContext,
        available_requirements: impl Into<Box<[GenericConformanceRequirement]>>,
    ) -> Self {
        Self {
            span,
            callee,
            call_site: DeferredCallSite::InfixOperator(operator),
            authorization: HIRCallAuthorization::Unmarked,
            explicit_generic_arguments: None,
            arguments: PrecheckedCallArguments::implicit_positional(arguments),
            visibility,
            available_requirements: available_requirements.into(),
        }
    }

    /// Returns the complete source span of the call expression.
    ///
    pub(super) fn span(&self) -> Span {
        self.span
    }

    /// Returns prechecked expressions in written evaluation order.
    ///
    pub(super) fn arguments(&self) -> &[PrecheckedExpression] {
        self.arguments.expressions()
    }
}

/// Candidate-independent meaning of one explicit `<...>` clause.
///
/// Source expressions cross the compile-time boundary once, before candidate
/// checking. Arguments with candidate-independent meaning retain their
/// semantic terms, while an integer literal retains its signed mathematical
/// value until a candidate's normalized telescope slot supplies `Int` or
/// `Int32`. Spans remain attached so an aggregate no-match diagnostic can point
/// back to the exact argument that rejected a particular candidate without
/// re-emitting syntax diagnostics.
pub(super) struct DeferredExplicitGenericArguments {
    application_span: Span,
    argument_clause_span: Span,
    arguments: Box<[SourceSpecializationArgument]>,
    argument_spans: Box<[Span]>,
    identifier_names: Box<[Option<String>]>,
}

impl DeferredExplicitGenericArguments {
    pub(super) fn new(
        application_span: Span,
        argument_clause_span: Span,
        arguments: impl Into<Box<[SourceSpecializationArgument]>>,
        argument_spans: impl Into<Box<[Span]>>,
        identifier_names: impl Into<Box<[Option<String>]>>,
    ) -> Self {
        let arguments = arguments.into();
        let argument_spans = argument_spans.into();
        let identifier_names = identifier_names.into();
        assert_eq!(
            arguments.len(),
            argument_spans.len(),
            "each explicit generic argument retains its own source span",
        );
        assert_eq!(
            arguments.len(),
            identifier_names.len(),
            "each explicit generic argument retains its diagnostic source shape",
        );

        Self {
            application_span,
            argument_clause_span,
            arguments,
            argument_spans,
            identifier_names,
        }
    }

    fn arguments(&self) -> &[SourceSpecializationArgument] {
        &self.arguments
    }

    fn application_span(&self) -> Span {
        self.application_span
    }

    fn argument_span(&self, index: usize) -> Option<Span> {
        self.argument_spans.get(index).copied()
    }

    fn argument_clause_span(&self) -> Span {
        self.argument_clause_span
    }

    fn identifier_name(&self, index: usize) -> Option<&str> {
        self.identifier_names.get(index)?.as_deref()
    }
}

/// Immutable declaration knowledge demanded before speculative work begins.
enum CandidateShape {
    Ordinary {
        declaration: DeclRef,
        signature: CallableSignature,
    },
    Generic {
        declaration: DeclRef,
        generic_signature: GenericSignature,
        callable_signature: CallableSignature,
    },
    NonCallable {
        declaration: DeclRef,
    },
    Poisoned {
        declaration: DeclRef,
    },
}

impl CandidateShape {
    fn declaration(&self) -> DeclRef {
        match self {
            Self::Ordinary { declaration, .. }
            | Self::Generic { declaration, .. }
            | Self::NonCallable { declaration }
            | Self::Poisoned { declaration } => *declaration,
        }
    }

    /// Returns the canonical effects that gate this callable candidate.
    ///
    /// Structural and poisoned shapes never reach call-boundary matching, so
    /// they deliberately have no effects classification here.
    fn callable_effects(&self) -> Option<CallableEffects> {
        match self {
            Self::Ordinary { signature, .. } => Some(signature.effects()),
            Self::Generic {
                callable_signature, ..
            } => Some(callable_signature.effects()),
            Self::NonCallable { .. } | Self::Poisoned { .. } => None,
        }
    }
}

/// A callable declaration paired with its complete source-to-parameter map.
///
/// Construction occurs only in the pure call-boundary preflight. Candidate
/// inference therefore cannot begin without the ordinals that all later type
/// constraints, coercions, and HIR materialization must share.
///
struct MatchedCandidateShape {
    shape: CandidateShape,
    argument_match: ArgumentMatch,
}

/// One callable signature rejected before candidate-local semantic work.
///
struct CandidateArgumentMismatch {
    declaration: DeclRef,
    parameter_count: usize,
    failure: Box<ArgumentMatchFailure>,
}

enum CandidateDisposition {
    Viable(Box<PreparedCandidate>),
    Refuted(Box<CandidateRejection>),
    Indeterminate,
    ExplainedIndeterminate(Box<CandidateIndeterminacy>),
    Poisoned,
}

/// Aggregate result of preparing one effects class in isolated solver worlds.
///
/// Keeping this bookkeeping explicit lets resolution inspect authorized
/// candidates before it spends any inference state on the opposite class. A
/// viable opposite-class candidate can therefore justify one authorization
/// diagnostic without any of its speculative state reaching the caller.
#[derive(Default)]
struct PreparedCandidateSet {
    viable: Vec<PreparedCandidate>,
    rejected: Vec<CandidateRejection>,
    has_indeterminate: bool,
    has_unexplained_indeterminate: bool,
    indeterminacies: Vec<CandidateIndeterminacy>,
    poisoned: bool,
}

impl PreparedCandidateSet {
    /// Records one candidate-local result without publishing its transaction.
    fn push(&mut self, disposition: CandidateDisposition) {
        match disposition {
            CandidateDisposition::Viable(candidate) => self.viable.push(*candidate),
            CandidateDisposition::Refuted(rejection) => self.rejected.push(*rejection),
            CandidateDisposition::Indeterminate => {
                self.has_indeterminate = true;
                self.has_unexplained_indeterminate = true;
            }
            CandidateDisposition::ExplainedIndeterminate(indeterminacy) => {
                self.has_indeterminate = true;
                self.indeterminacies.push(*indeterminacy);
            }
            CandidateDisposition::Poisoned => self.poisoned = true,
        }
    }

    /// Returns one deeper cause only when every blocking uncertainty agrees.
    ///
    /// An unexplained candidate or a distinct receipt means this call boundary
    /// remains the narrowest honest explanation. Equality compares structured
    /// source and rejection evidence; iteration order never chooses a winner.
    fn unanimous_nested_indeterminacy(&self) -> Option<PreparedCallFailure> {
        if self.has_unexplained_indeterminate || self.indeterminacies.is_empty() {
            return None;
        }
        let mut receipts = self.indeterminacies.iter().map(|indeterminacy| {
            let CandidateIndeterminacyReason::NestedCall(receipt) = &indeterminacy.reason else {
                return None;
            };
            Some(receipt.as_ref())
        });
        let first = receipts.next().flatten()?;
        receipts
            .all(|receipt| receipt.is_some_and(|receipt| receipt == first))
            .then(|| first.clone())
    }
}

/// Returns one deeper cause only when every definitive rejection agrees.
fn unanimous_nested_refutation(rejections: &[CandidateRejection]) -> Option<PreparedCallFailure> {
    let mut receipts = rejections.iter().map(|rejection| {
        let CandidateRejectionReason::NestedCall(receipt) = &rejection.reason else {
            return None;
        };
        Some(receipt.as_ref())
    });
    let first = receipts.next().flatten()?;
    receipts
        .all(|receipt| receipt.is_some_and(|receipt| receipt == first))
        .then(|| first.clone())
}

/// Tests whether written authorization admits one declaration's effect class.
///
/// Authorization is an exact source contract: an unmarked call may select only
/// safe declarations, while an explicit marker may select only unsafe ones.
/// The opposite class remains available for a later diagnostic probe, but it
/// never participates in ranking against the admitted class.
pub(super) fn authorization_admits_effects(
    authorization: &HIRCallAuthorization,
    effects: CallableEffects,
) -> bool {
    match authorization {
        HIRCallAuthorization::Unmarked => !effects.requires_unsafe_authorization(),
        HIRCallAuthorization::ExplicitUnsafe { .. } => effects.requires_unsafe_authorization(),
    }
}

/// One source-visible position whose conversion can distinguish candidates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ConversionSite {
    Argument(usize),
    Result,
}

impl ConversionSite {
    fn description(self) -> String {
        match self {
            Self::Argument(ordinal) => format!("argument {}", ordinal + 1),
            Self::Result => "result".to_owned(),
        }
    }
}

/// The kind of evidence used to satisfy one conversion site.
///
/// This is intentionally a partial order. Identity is better than proper true
/// subtyping. Contextual materialization describes a different direction of
/// elaboration and therefore does not compare with relation evidence. Deferred
/// evidence cannot justify any ordering, including against another deferred
/// site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ConversionQuality {
    Identity,
    ProperTrueSubtype,
    UserDefined,
    /// Identity at a nested call boundary selected through literal defaults.
    DefaultIdentity,
    /// True-subtype adaptation at a nested call boundary selected through defaults.
    DefaultProperTrueSubtype,
    /// User conversion at a nested call boundary selected through defaults.
    DefaultUserDefined,
    /// Contextual materialization at the expression's language default.
    ///
    /// The primary argument stage treats this exactly like any other
    /// contextual materialization. Retaining the distinction lets the final
    /// default stage choose a context-free meaning only after argument and
    /// result evidence have tied.
    DefaultMaterialization,
    ContextualMaterialization,
    /// Positive evidence whose final ground witness is not yet known.
    ///
    /// The ground candidate API classifies this state before comparison, but
    /// keeping it in the ranking algebra makes its conservative treatment
    /// explicit: unknown evidence cannot establish equality or preference.
    #[allow(
        dead_code,
        reason = "ground candidates do not retain deferred evidence"
    )]
    Deferred,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CriterionOrdering {
    Better,
    Equal,
    Worse,
    Unordered,
}

impl ConversionQuality {
    fn from_prepared_coercion(coercion: &PreparedCoercion) -> Self {
        match coercion {
            PreparedCoercion::Checked(TypeConvertibilityWitness::Identity(_)) => Self::Identity,
            PreparedCoercion::Checked(TypeConvertibilityWitness::TrueSubtype(_)) => {
                Self::ProperTrueSubtype
            }
            PreparedCoercion::Checked(TypeConvertibilityWitness::UserDefined(_))
            | PreparedCoercion::UserDefined(_) => Self::UserDefined,
            PreparedCoercion::SynthesizedThenConverted { conversion, .. } => {
                Self::from_prepared_coercion(conversion)
            }
            PreparedCoercion::Call(call) => {
                let boundary = call
                    .result_plan
                    .as_ref()
                    .map_or(Self::Identity, Self::from_prepared_coercion);
                if call.evidence.uses_language_default() {
                    boundary.with_language_default()
                } else {
                    boundary
                }
            }
            PreparedCoercion::IntegerLiteral { .. }
            | PreparedCoercion::StringLiteral { .. }
            | PreparedCoercion::Tuple { .. }
            | PreparedCoercion::Array { .. }
            | PreparedCoercion::RepeatedArray { .. }
            | PreparedCoercion::Match { .. } => Self::ContextualMaterialization,
        }
    }

    /// Marks relation evidence whose nested callee was selected by defaults.
    fn with_language_default(self) -> Self {
        match self {
            Self::Identity => Self::DefaultIdentity,
            Self::ProperTrueSubtype => Self::DefaultProperTrueSubtype,
            Self::UserDefined => Self::DefaultUserDefined,
            already_default @ (Self::DefaultIdentity
            | Self::DefaultProperTrueSubtype
            | Self::DefaultUserDefined
            | Self::DefaultMaterialization) => already_default,
            Self::ContextualMaterialization | Self::Deferred => self,
        }
    }

    /// Returns the relation tier independently of final default provenance.
    fn without_language_default(self) -> Self {
        match self {
            Self::DefaultIdentity => Self::Identity,
            Self::DefaultProperTrueSubtype => Self::ProperTrueSubtype,
            Self::DefaultUserDefined => Self::UserDefined,
            quality => quality,
        }
    }

    fn uses_language_default(self) -> bool {
        matches!(
            self,
            Self::DefaultIdentity
                | Self::DefaultProperTrueSubtype
                | Self::DefaultUserDefined
                | Self::DefaultMaterialization
        )
    }

    /// Classifies an argument while retaining a source-owned default choice.
    fn from_prepared_argument_coercion(
        coercion: &PreparedCoercion,
        context_free_source: Option<CheckedTypeTerm>,
    ) -> Self {
        match coercion {
            PreparedCoercion::IntegerLiteral { checked_type, .. }
                if context_free_source == Some(*checked_type) =>
            {
                Self::DefaultMaterialization
            }
            _ => Self::from_prepared_coercion(coercion),
        }
    }

    fn compare(self, other: Self) -> CriterionOrdering {
        use ConversionQuality::{
            ContextualMaterialization, DefaultIdentity, DefaultMaterialization,
            DefaultProperTrueSubtype, DefaultUserDefined, Deferred, Identity, ProperTrueSubtype,
            UserDefined,
        };

        let self_relation = self.without_language_default();
        let other_relation = other.without_language_default();
        match (self_relation, other_relation) {
            (Deferred, _) | (_, Deferred) => CriterionOrdering::Unordered,
            (Identity, ProperTrueSubtype) => CriterionOrdering::Better,
            (ProperTrueSubtype, Identity) => CriterionOrdering::Worse,
            (Identity | ProperTrueSubtype, UserDefined) => CriterionOrdering::Better,
            (UserDefined, Identity | ProperTrueSubtype) => CriterionOrdering::Worse,
            (Identity, Identity)
            | (ProperTrueSubtype, ProperTrueSubtype)
            | (UserDefined, UserDefined)
            | (DefaultMaterialization, DefaultMaterialization)
            | (ContextualMaterialization, ContextualMaterialization) => CriterionOrdering::Equal,
            (
                ContextualMaterialization | DefaultMaterialization,
                Identity | ProperTrueSubtype | UserDefined,
            )
            | (
                Identity | ProperTrueSubtype | UserDefined,
                ContextualMaterialization | DefaultMaterialization,
            ) => CriterionOrdering::Unordered,
            (DefaultMaterialization, ContextualMaterialization)
            | (ContextualMaterialization, DefaultMaterialization) => CriterionOrdering::Equal,
            (DefaultIdentity | DefaultProperTrueSubtype | DefaultUserDefined, _)
            | (_, DefaultIdentity | DefaultProperTrueSubtype | DefaultUserDefined) => {
                unreachable!("default provenance is stripped before relation comparison")
            }
        }
    }

    /// Compares only the weak language-default distinction.
    fn compare_default(self, other: Self) -> CriterionOrdering {
        if self
            .without_language_default()
            .compare(other.without_language_default())
            == CriterionOrdering::Equal
            && self.uses_language_default() != other.uses_language_default()
        {
            return if self.uses_language_default() {
                CriterionOrdering::Better
            } else {
                CriterionOrdering::Worse
            };
        }
        match (self, other) {
            (Self::DefaultMaterialization, Self::ContextualMaterialization) => {
                CriterionOrdering::Better
            }
            (Self::ContextualMaterialization, Self::DefaultMaterialization) => {
                CriterionOrdering::Worse
            }
            _ if self == other || self.compare(other) == CriterionOrdering::Equal => {
                CriterionOrdering::Equal
            }
            _ => CriterionOrdering::Unordered,
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Identity => "identity",
            Self::ProperTrueSubtype => "proper true-subtype conversion",
            Self::UserDefined => "user-defined conversion",
            Self::DefaultIdentity => "identity at a nested language default",
            Self::DefaultProperTrueSubtype => {
                "proper true-subtype conversion at a nested language default"
            }
            Self::DefaultUserDefined => "user-defined conversion at a nested language default",
            Self::DefaultMaterialization => "contextual materialization at the language default",
            Self::ContextualMaterialization => "contextual materialization",
            Self::Deferred => "deferred evidence",
        }
    }
}

/// A labeled conversion judgment retained for candidate comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ConversionCriterion {
    site: ConversionSite,
    quality: ConversionQuality,
}

impl ConversionCriterion {
    fn new(site: ConversionSite, quality: ConversionQuality) -> Self {
        Self { site, quality }
    }
}

/// The independent evidence criteria accumulated for one viable candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CandidateEvidence {
    criteria: Box<[ConversionCriterion]>,
}

impl CandidateEvidence {
    fn new(criteria: impl Into<Box<[ConversionCriterion]>>) -> Self {
        Self {
            criteria: criteria.into(),
        }
    }

    /// Reports whether weak literal defaults selected any argument subtree.
    fn uses_language_default(&self) -> bool {
        self.criteria.iter().any(|criterion| {
            matches!(criterion.site, ConversionSite::Argument(_))
                && criterion.quality.uses_language_default()
        })
    }

    /// Compares one stage's aligned criteria as a Pareto vector.
    fn compare_stage(
        &self,
        other: &Self,
        includes: impl Fn(ConversionSite) -> bool,
        compare: impl Fn(ConversionQuality, ConversionQuality) -> CriterionOrdering,
    ) -> CriterionOrdering {
        let mut left = self
            .criteria
            .iter()
            .filter(|criterion| includes(criterion.site));
        let mut right = other
            .criteria
            .iter()
            .filter(|criterion| includes(criterion.site));
        let mut found_better = false;
        let mut found_worse = false;
        loop {
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left.site == right.site => {
                    match compare(left.quality, right.quality) {
                        CriterionOrdering::Better => found_better = true,
                        CriterionOrdering::Equal => {}
                        CriterionOrdering::Worse => found_worse = true,
                        CriterionOrdering::Unordered => return CriterionOrdering::Unordered,
                    }
                }
                (None, None) => break,
                (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) => {
                    return CriterionOrdering::Unordered;
                }
            }
        }

        match (found_better, found_worse) {
            (true, false) => CriterionOrdering::Better,
            (false, true) => CriterionOrdering::Worse,
            (false, false) => CriterionOrdering::Equal,
            (true, true) => CriterionOrdering::Unordered,
        }
    }

    fn compare_arguments(&self, other: &Self) -> CriterionOrdering {
        self.compare_stage(
            other,
            |site| matches!(site, ConversionSite::Argument(_)),
            ConversionQuality::compare,
        )
    }

    fn compare_results(&self, other: &Self) -> CriterionOrdering {
        self.compare_stage(
            other,
            |site| site == ConversionSite::Result,
            ConversionQuality::compare,
        )
    }

    fn compare_argument_defaults(&self, other: &Self) -> CriterionOrdering {
        self.compare_stage(
            other,
            |site| matches!(site, ConversionSite::Argument(_)),
            ConversionQuality::compare_default,
        )
    }

    fn description(&self) -> String {
        if self.criteria.is_empty() {
            return "no conversion criteria".to_owned();
        }
        self.criteria
            .iter()
            .map(|criterion| {
                format!(
                    "{} uses {}",
                    criterion.site.description(),
                    criterion.quality.description()
                )
            })
            .collect::<Vec<_>>()
            .join("; ")
    }
}

/// Retains the candidates that no alternative strictly dominates at one stage.
fn undominated_candidate_indices(
    evidence: &[&CandidateEvidence],
    candidates: &[usize],
    compare: impl Fn(&CandidateEvidence, &CandidateEvidence) -> CriterionOrdering,
) -> Vec<usize> {
    candidates
        .iter()
        .copied()
        .filter(|candidate_index| {
            candidates.iter().copied().all(|other_index| {
                candidate_index == &other_index
                    || compare(evidence[other_index], evidence[*candidate_index])
                        != CriterionOrdering::Better
            })
        })
        .collect()
}

/// Selects by argument evidence, then result evidence, then language defaults.
///
/// A stage with one undominated candidate has found its winner. Multiple
/// candidates may proceed only when their evidence at that stage is genuinely
/// equal; incomparable vectors diagnose ambiguity rather than allowing a later
/// stage to erase the conflict.
fn preferred_candidate_index(evidence: &[&CandidateEvidence]) -> Option<usize> {
    let all = (0..evidence.len()).collect::<Vec<_>>();
    let argument_frontier =
        undominated_candidate_indices(evidence, &all, CandidateEvidence::compare_arguments);
    if let [winner] = argument_frontier.as_slice() {
        return Some(*winner);
    }
    if !all_candidate_pairs_are_equal(
        evidence,
        &argument_frontier,
        CandidateEvidence::compare_arguments,
    ) {
        return None;
    }

    let result_frontier = undominated_candidate_indices(
        evidence,
        &argument_frontier,
        CandidateEvidence::compare_results,
    );
    if let [winner] = result_frontier.as_slice() {
        return Some(*winner);
    }
    if !all_candidate_pairs_are_equal(
        evidence,
        &result_frontier,
        CandidateEvidence::compare_results,
    ) {
        return None;
    }

    let default_frontier = undominated_candidate_indices(
        evidence,
        &result_frontier,
        CandidateEvidence::compare_argument_defaults,
    );
    (default_frontier.len() == 1).then_some(default_frontier[0])
}

fn all_candidate_pairs_are_equal(
    evidence: &[&CandidateEvidence],
    candidates: &[usize],
    compare: impl Fn(&CandidateEvidence, &CandidateEvidence) -> CriterionOrdering,
) -> bool {
    candidates.iter().enumerate().all(|(left_ordinal, left)| {
        candidates[left_ordinal + 1..]
            .iter()
            .all(|right| compare(evidence[*left], evidence[*right]) == CriterionOrdering::Equal)
    })
}

/// Solver-free explanation retained when a speculative nested call cannot commit.
///
/// A candidate world may discover a precise failure before the enclosing call
/// knows whether that world matters. Emitting there would leak diagnostics from
/// rejected interpretations; discarding the evidence would leave the terminal
/// call with only a vague enclosing failure. This receipt therefore owns only
/// durable declaration identity, canonical types, source extents, and ordinary
/// diagnostic evidence. It deliberately owns no solver world, prepared
/// coercion, HIR, or buffered [`Diagnostic`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PreparedCallFailure {
    source: PreparedFailedCallSource,
    kind: PreparedCallFailureKind,
}

/// Source identity shared by every candidate interpretation of one failed call.
#[derive(Clone, Debug, Eq, PartialEq)]
struct PreparedFailedCallSource {
    name: String,
    callee_span: Span,
    call_span: Span,
}

/// The ordinary terminal category and evidence available at one call boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
enum PreparedCallFailureKind {
    /// More than one fully viable candidate survives every ranking stage.
    Ambiguous {
        candidates: Box<[PreparedAmbiguousCandidate]>,
    },
    /// At least one candidate cannot yet be proved viable or refuted.
    Indeterminate {
        has_unexplained: bool,
        reasons: Box<[CandidateIndeterminacy]>,
    },
    /// Every structurally admitted candidate has been definitively rejected.
    NoApplicable {
        expected_result: Option<CheckedTypeTerm>,
        rejections: Box<[CandidateRejection]>,
    },
}

/// Candidate facts needed to reproduce the ordinary ambiguity explanation.
#[derive(Clone, Debug, Eq, PartialEq)]
struct PreparedAmbiguousCandidate {
    declaration: DeclRef,
    evidence: CandidateEvidence,
}

impl PreparedCallFailure {
    /// Copies only the source identity shared by all candidate worlds.
    fn source(call: &DeferredCall) -> PreparedFailedCallSource {
        PreparedFailedCallSource {
            name: call.callee.name.clone(),
            callee_span: call.callee.span,
            call_span: call.span,
        }
    }

    /// Captures one ambiguity before its candidate transactions are discarded.
    fn ambiguous(call: &DeferredCall, candidates: &[PreparedCandidate]) -> Self {
        Self {
            source: Self::source(call),
            kind: PreparedCallFailureKind::Ambiguous {
                candidates: candidates
                    .iter()
                    .map(|candidate| PreparedAmbiguousCandidate {
                        declaration: candidate.source_declaration,
                        evidence: candidate.evidence.clone(),
                    })
                    .collect(),
            },
        }
    }

    /// Captures an indeterminate boundary after deeper causes fail to agree.
    fn indeterminate(call: &DeferredCall, prepared: &PreparedCandidateSet) -> Self {
        Self {
            source: Self::source(call),
            kind: PreparedCallFailureKind::Indeterminate {
                has_unexplained: prepared.has_unexplained_indeterminate,
                reasons: prepared.indeterminacies.clone().into_boxed_slice(),
            },
        }
    }

    /// Captures a definitive no-applicable result and its candidate evidence.
    fn no_applicable(
        call: &DeferredCall,
        expected_result: Option<CheckedTypeTerm>,
        rejections: Vec<CandidateRejection>,
    ) -> Self {
        Self {
            source: Self::source(call),
            kind: PreparedCallFailureKind::NoApplicable {
                expected_result,
                rejections: rejections.into_boxed_slice(),
            },
        }
    }
}

/// Solver-free meaning retained for one selected call candidate.
///
/// Nested selection commits its transaction into the enclosing speculative
/// world immediately, then stores this plan inside the outer coercion recipe.
/// Top-level selection stores the same representation after committing to the
/// statement root. Thus recursive materialization never needs a solver handle
/// and cannot accidentally reopen overload policy.
pub(super) struct PreparedCallPlan {
    source_declaration: DeclRef,
    callee: PreparedCallee,
    signature: PreparedCallableSignature,
    argument_match: ArgumentMatch,
    argument_plans: Box<[PreparedCallArgument]>,
    result_plan: Option<PreparedCoercion>,
    evidence: CandidateEvidence,
}

/// One viable candidate whose isolated effects and exact plans can be committed.
///
struct PreparedCandidate {
    plan: PreparedCallPlan,
    transaction: Box<CandidateInferenceTransaction>,
}

impl std::ops::Deref for PreparedCandidate {
    type Target = PreparedCallPlan;

    fn deref(&self) -> &Self::Target {
        &self.plan
    }
}

/// The immediate solver parent from which one overload candidate must fork.
///
/// Top-level calls isolate declarations under the active statement root.
/// Recursive calls instead fork beneath the outer candidate whose parameter
/// supplied their context, preventing that candidate-specific expectation from
/// becoming shared inference state.
#[derive(Clone, Copy)]
enum CandidateForkSource<'world> {
    Root(&'world ActiveInferenceRoot),
    Candidate(&'world GroundCandidateInferenceWorld),
}

/// The selected treatment of one source-order call argument.
///
/// Value arguments retain the exact coercion evidence prepared in the
/// candidate world. An `inout` argument deliberately has no coercion plan:
/// applicability already proved exact type identity, and materialization must
/// preserve the original writable place.
enum PreparedCallArgument {
    Value(Box<PreparedCoercion>),
    Inout,
}

enum PreparedCallee {
    Ordinary(DeclRef),
    Generic {
        specialization: Box<PreparedCallableSpecialization>,
        evidence: Box<[PreparedConformanceArgument]>,
    },
}

/// One implicit proof retained without making speculative state durable.
///
/// An enclosing generic requirement is already stable semantic knowledge and
/// can be copied directly. A concrete use-site proof remains a solver-free
/// recipe until overload ranking selects the candidate that requested it.
enum PreparedConformanceArgument {
    Abstract(super::GenericConformanceRequirementRef),
    Concrete(Box<PreparedGroundConformanceWitness>),
}

/// Candidate-independent call facts borrowed by each isolated preparation.
///
#[derive(Clone, Copy)]
struct CandidateCallContext<'call> {
    inference_root: &'call ActiveInferenceRoot,
    call_span: Span,
    explicit_generic_arguments: Option<&'call DeferredExplicitGenericArguments>,
    arguments: &'call [PrecheckedExpression],
    argument_syntheses: &'call [ContextFreeSynthesis],
    expected_result: Option<CheckedTypeTerm>,
    visibility: ProviderVisibilityContext,
    available_requirements: &'call [GenericConformanceRequirement],
}

/// Immutable semantic inputs for inferring one generic candidate suffix.
///
/// Grouping the inputs makes the boundary between candidate-local solver state
/// and durable declaration knowledge explicit. The mutable world travels as a
/// separate argument because this operation consumes it on every outcome.
struct InferredGenericCandidateContext<'call> {
    declaration: DeclRef,
    generic_signature: &'call GenericSignature,
    callable_signature: &'call CallableSignature,
    arguments: &'call [PrecheckedExpression],
    argument_syntheses: &'call [ContextFreeSynthesis],
    argument_match: &'call ArgumentMatch,
    expected_result: Option<CheckedTypeTerm>,
    prepared_written_prefix: Option<&'call PreparedGenericArgumentPrefix>,
    written_arguments: &'call [SourceSpecializationArgument],
}

/// One generic callable imported into its candidate-local inference world.
///
struct CandidateCallablePattern {
    parameter_types: Box<[Option<CandidateImportedTypeValue>]>,
    return_type: Option<CandidateImportedTypeValue>,
}

enum InferredGenericPreparation {
    Ready {
        world: Box<GroundCandidateInferenceWorld>,
        specialization: PreparedCallableSpecialization,
    },
    Refuted(CandidateRejectionReason),
    Indeterminate,
    Poisoned,
}

enum GenericConformancePreparation {
    Ready(Box<[PreparedConformanceArgument]>),
    Refuted(Box<CandidateRejectionReason>),
    Indeterminate,
    Poisoned,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CandidateRejection {
    declaration: DeclRef,
    reason: CandidateRejectionReason,
}

/// One candidate blocked by a known checker capability at a source site.
///
/// Unlike a rejection, this evidence prevents another candidate from winning:
/// future reasoning could still prove the blocked declaration applicable.
/// Retaining the reason lets the terminal diagnostic explain that distinction
/// instead of asking vaguely for more argument information.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CandidateIndeterminacy {
    declaration: DeclRef,
    reason: CandidateIndeterminacyReason,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum CandidateIndeterminacyReason {
    SymbolicArrayCount {
        ordinal: usize,
        argument_span: Span,
        actual: usize,
    },
    GenericSpecializationCapability {
        application_span: Span,
        error: Box<GenericSpecializationError>,
    },
    PreparedArgumentEndpoint {
        ordinal: usize,
        argument_span: Span,
        detail: &'static str,
    },
    PreparedResultEndpoint {
        call_span: Span,
    },
    NestedCall(Box<PreparedCallFailure>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct AmbiguousUserConversionRejection {
    site: ConversionSite,
    span: Span,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
    implementations: Box<[DeclRef]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct MissingDirectUserConversionRejection {
    site: ConversionSite,
    span: Span,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
    path: KnownImplicitConversionPath,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RecursiveUserConversionRejection {
    site: ConversionSite,
    span: Span,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
    provider: Option<DeclRef>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum CandidateRejectionReason {
    Argument {
        ordinal: usize,
        expected: super::CheckedTypeTerm,
        source: String,
    },
    PreparedArgument {
        ordinal: usize,
        source: String,
    },
    InoutRequiresWritablePlace {
        ordinal: usize,
        argument_span: Span,
        read_only: bool,
    },
    InoutTypeMismatch {
        ordinal: usize,
        argument_span: Span,
        actual: super::CheckedTypeTerm,
        expected: super::CheckedTypeTerm,
    },
    Result {
        actual: super::CheckedTypeTerm,
        expected: super::CheckedTypeTerm,
    },
    AmbiguousUserConversion(Box<AmbiguousUserConversionRejection>),
    MissingDirectUserConversion(Box<MissingDirectUserConversionRejection>),
    RecursiveUserConversion(Box<RecursiveUserConversionRejection>),
    ExplicitGenericArgumentsOnNonGeneric {
        application_span: Span,
    },
    GenericSpecialization {
        error: Box<GenericSpecializationError>,
        argument_span: Option<Span>,
    },
    CouldNotInferGenericArguments {
        parameters: Box<[DeclRef]>,
    },
    GenericInferenceCapability {
        detail: &'static str,
    },
    ContradictoryRequirements,
    MissingConformance {
        constructor: ProtocolConstructorID,
    },
    AmbiguousConformance {
        constructor: ProtocolConstructorID,
    },
    NestedCall(Box<PreparedCallFailure>),
    NonCallable,
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Prechecks one associated infix application as an ordinary positional call.
    ///
    /// The sealed metadata inventory supplies exact declarations rather than a
    /// spelling-based lookup. Bodyless interface requirements describe
    /// contracts, not executable candidates, while top-level and
    /// implementation-member functions enter the same ordinary overload
    /// selector. A unique non-generic outer function uses the existing direct
    /// path only when one operand is itself a deferred call; contextual checking
    /// then lets that child consume the outer parameter type. Leaf applications
    /// remain transactional so even one inapplicable operator implementation
    /// receives the ordinary no-applicable-overload diagnostic.
    pub(super) fn precheck_infix_operator_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: InfixOperatorCallSource<'_>,
        arguments: Vec<PrecheckedExpression>,
        environment: OperatorCallEnvironment<'_>,
    ) -> PrecheckedExpression {
        let candidates = self
            .operator_metadata
            .as_ref()
            .expect("operator-call checking requires sealed metadata")
            .callables(environment.visibility.module_closure(), source.operator)
            .expect("association supplies a same-program operator identity")
            .iter()
            .filter(|callable| callable.role() != OperatorCallableRole::InterfaceRequirement)
            .map(|callable| callable.exposed_declaration())
            .collect::<Vec<_>>();
        let Some(candidates) = self.validated_operator_candidates(inference_root, candidates)
        else {
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                source.application_span,
                self.types.error(),
            )));
        };

        let must_contextualize_nested_call = arguments.iter().any(|argument| {
            matches!(
                argument,
                PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Call(_))
            )
        });
        if must_contextualize_nested_call {
            let [declaration] = candidates.as_slice() else {
                return self.deferred_infix_operator_call(
                    source,
                    candidates,
                    arguments,
                    environment,
                );
            };
            if let CandidateShape::Ordinary {
                declaration,
                signature,
            } = self.overload_candidate_shape(inference_root, *declaration)
            {
                let written_arguments = ValidatedWrittenArguments::try_new(
                    arguments
                        .iter()
                        .map(|argument| WrittenArgument::new(argument.span(), None))
                        .collect::<Vec<_>>(),
                )
                .expect("implicit operator positions cannot duplicate written labels");
                let parameters = signature
                    .parameters()
                    .iter()
                    .enumerate()
                    .map(|(ordinal, parameter)| {
                        MatchableParameter::with_passing_mode(
                            ordinal,
                            parameter.external_label(),
                            parameter.passing_mode(),
                            ParameterProvision::Required,
                        )
                    })
                    .collect::<Vec<_>>();
                let argument_match = match_arguments(
                    &parameters,
                    &written_arguments,
                    ArgumentNotation::ImplicitPositional,
                )
                .expect("sealed infix functions have exactly two implicit operand slots");
                assert!(
                    argument_match.omitted_parameter_ordinals().is_empty(),
                    "the implemented operator subset has no defaulted parameters",
                );

                let mut positional_arguments = (0..signature.parameters().len())
                    .map(|_| None)
                    .collect::<Vec<Option<HIRExpression>>>();
                for (argument, parameter_ordinal) in arguments
                    .into_iter()
                    .zip(argument_match.parameter_ordinals())
                {
                    let parameter = &signature.parameters()[*parameter_ordinal];
                    let checked = self
                        .coerce_expression(
                            inference_root,
                            argument,
                            parameter.checked_type(),
                            environment.visibility,
                        )
                        .into_subexpression(self, inference_root);
                    assert!(
                        positional_arguments[*parameter_ordinal]
                            .replace(checked)
                            .is_none(),
                        "operator matching assigns each parameter ordinal at most once",
                    );
                }
                let arguments = positional_arguments
                    .into_iter()
                    .map(|argument| {
                        argument.expect("an all-required operator match supplies every parameter")
                    })
                    .collect::<Vec<_>>();
                if arguments.iter().any(HIRExpression::contains_error) {
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(source.application_span, self.types.error()),
                    ));
                }
                return PrecheckedExpression::Checked(HIRExpression::Call(Box::new(
                    HIRCallExpression {
                        span: source.application_span,
                        call_site: HIRCallSite::InfixOperator {
                            declaration: source.operator,
                            spelling: source.spelling.to_owned(),
                            operator_span: source.operator_span,
                        },
                        authorization: HIRCallAuthorization::Unmarked,
                        callee: declaration,
                        arguments: arguments.into_iter().map(HIRCallArgument::Value).collect(),
                        evidence_arguments: Vec::new(),
                        checked_type: signature.return_type(),
                    },
                )));
            }
        }

        self.deferred_infix_operator_call(source, candidates, arguments, environment)
    }

    /// Suppresses call-site cascades from invalid callable namespaces.
    ///
    /// Operator metadata intentionally combines functions from multiple
    /// provider and implementation scopes, unlike a nearest-scope name bucket.
    /// Each contributing namespace nevertheless owns ordinary redeclaration
    /// validation. An invalid group has already diagnosed its declarations and
    /// must not acquire a second ambiguity or no-applicable error at this use.
    fn validated_operator_candidates(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidates: Vec<DeclRef>,
    ) -> Option<Vec<DeclRef>> {
        let mut scopes = Vec::new();
        for declaration in &candidates {
            let binding = self
                .declarations
                .binding_for_reference(*declaration)
                .expect("sealed operator callables resolve to declarations");
            if !scopes.contains(&binding.containing_scope()) {
                scopes.push(binding.containing_scope());
            }
        }
        for scope in scopes {
            if self
                .active_redeclaration_validations
                .iter()
                .any(|active| active.scope == scope)
            {
                return None;
            }
            let validation = self.query_redeclaration_validation(Some(inference_root), scope);
            if candidates
                .iter()
                .any(|candidate| validation.is_duplicate(candidate.content()))
            {
                return None;
            }
        }

        Some(candidates)
    }

    /// Preserves an operator application for ordinary transactional selection.
    fn deferred_infix_operator_call(
        &self,
        source: InfixOperatorCallSource<'_>,
        candidates: Vec<DeclRef>,
        arguments: Vec<PrecheckedExpression>,
        environment: OperatorCallEnvironment<'_>,
    ) -> PrecheckedExpression {
        let callee = DeferredOverloadSet::new(source.spelling, source.operator_span, candidates);
        PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Call(Box::new(
            DeferredCall::infix_operator(
                source.application_span,
                source.operator,
                callee,
                arguments,
                environment.visibility,
                environment.available_requirements.to_vec(),
            ),
        )))
    }

    /// Resolves one deferred call through pure matching and transactional work.
    ///
    /// Synthesis supplies no result site. Coercion supplies the required result
    /// type before candidates are compared, so the selected candidate retains
    /// the exact result witness that justified its use.
    ///
    pub(super) fn resolve_deferred_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call: DeferredCall,
        expected_result: Option<super::CheckedTypeTerm>,
    ) -> HIRExpression {
        let DeferredCall {
            span,
            callee,
            call_site,
            authorization,
            explicit_generic_arguments,
            arguments,
            visibility,
            available_requirements,
        } = call;
        // Semantic queries are declaration-owned, not candidate-owned. Demand
        // every immutable callable shape, then match its label vector before
        // conversion preflight or a candidate solver fork. This partitions the
        // declaration inventory using source evidence alone: once any callable
        // matches, incompatible declarations have no part in later diagnostics
        // or ranking.
        //
        let shapes = callee
            .candidates()
            .iter()
            .map(|candidate| self.overload_candidate_shape(inference_root, *candidate))
            .collect::<Vec<_>>();
        let mut authorized_shapes = Vec::new();
        let mut opposite_effect_shapes = Vec::new();
        let mut argument_mismatches = Vec::new();
        let mut structural_rejections = Vec::new();
        let mut poisoned = false;
        for shape in shapes {
            match shape {
                CandidateShape::Ordinary { .. } | CandidateShape::Generic { .. } => {
                    match Self::match_callable_candidate_arguments(
                        shape,
                        arguments.written(),
                        call_site.argument_notation(),
                    ) {
                        Ok(matched) => {
                            let effects = matched
                                .shape
                                .callable_effects()
                                .expect("argument matching accepts only callable shapes");
                            if authorization_admits_effects(&authorization, effects) {
                                authorized_shapes.push(matched);
                            } else {
                                opposite_effect_shapes.push(matched);
                            }
                        }
                        Err(mismatch) => argument_mismatches.push(mismatch),
                    }
                }
                CandidateShape::NonCallable { declaration } => {
                    structural_rejections.push(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::NonCallable,
                    });
                }
                CandidateShape::Poisoned { .. } => poisoned = true,
            }
        }
        if poisoned {
            self.recover_deferred_argument_questions(inference_root, arguments.expressions());
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        if authorized_shapes.is_empty()
            && opposite_effect_shapes.is_empty()
            && !argument_mismatches.is_empty()
        {
            self.diagnose_candidate_argument_mismatches(
                inference_root,
                span,
                &callee,
                arguments.expressions().len(),
                &argument_mismatches,
            );
            self.recover_deferred_argument_questions(inference_root, arguments.expressions());
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        if authorized_shapes.is_empty() && opposite_effect_shapes.is_empty() {
            self.diagnose_no_applicable_overload(
                inference_root,
                span,
                &callee,
                expected_result,
                &structural_rejections,
            );
            self.recover_deferred_argument_questions(inference_root, arguments.expressions());
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        let matched_candidate_count = authorized_shapes.len() + opposite_effect_shapes.len();

        // Conversion applicability varies with each matched candidate's ground
        // endpoint types, but its visible provider inventory depends only on
        // this call's lexical scope and the compiler-known prelude constructor.
        // Demand that shared inventory before any candidate forks so each child
        // observes the same root revision.
        //
        if let Some(roles) = self.compiler_prelude_roles {
            let conversion_constructor = roles.implicit_conversion().constructor();
            self.demand_structural_conformance_facts(
                Some(inference_root),
                visibility,
                conversion_constructor,
            )
            .unwrap_or_else(|error| {
                panic!("an overload call formed an invalid implicit-conversion preflight: {error}")
            });
        }
        let argument_syntheses = arguments
            .expressions()
            .iter()
            .map(|argument| self.prepare_context_free_synthesis(argument))
            .collect::<Vec<_>>();
        let candidate_context = CandidateCallContext {
            inference_root,
            call_span: span,
            explicit_generic_arguments: explicit_generic_arguments.as_ref(),
            arguments: arguments.expressions(),
            argument_syntheses: &argument_syntheses,
            expected_result,
            visibility,
            available_requirements: &available_requirements,
        };
        // Effects are an admission gate rather than a ranking criterion. Probe
        // the source-authorized class first, and do not even create candidate
        // solver worlds for the opposite class while an authorized candidate
        // remains viable. This makes otherwise-identical safe and unsafe
        // overloads deterministic and prevents rejected authorization probes
        // from influencing ordinary selection.
        let mut prepared = PreparedCandidateSet::default();
        for matched in authorized_shapes {
            prepared.push(self.prepare_overload_candidate(
                CandidateForkSource::Root(inference_root),
                matched,
                candidate_context,
            ));
        }

        if prepared.poisoned {
            self.recover_deferred_argument_questions(inference_root, arguments.expressions());
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        if prepared.has_indeterminate {
            if let Some(failure) = prepared.unanimous_nested_indeterminacy() {
                self.emit_prepared_call_failure(inference_root, &failure);
            } else {
                self.diagnose_indeterminate_overload(inference_root, &callee, &prepared);
            }
            self.recover_deferred_argument_questions(inference_root, arguments.expressions());
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }

        // Only a definitively empty authorized set permits an opposite-effects
        // probe. The probe runs through the complete generic, argument, result,
        // and conversion pipeline. Consequently an authorization diagnostic is
        // emitted only when removing or adding the marker would make at least
        // one declaration genuinely applicable; bad labels and bad types keep
        // their ordinary diagnostics.
        if prepared.viable.is_empty() {
            let mut opposite = PreparedCandidateSet::default();
            for matched in opposite_effect_shapes {
                opposite.push(self.prepare_overload_candidate(
                    CandidateForkSource::Root(inference_root),
                    matched,
                    candidate_context,
                ));
            }
            if opposite.poisoned {
                self.recover_deferred_argument_questions(inference_root, arguments.expressions());
                return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
            }
            if opposite.has_indeterminate {
                if let Some(failure) = opposite.unanimous_nested_indeterminacy() {
                    self.emit_prepared_call_failure(inference_root, &failure);
                } else {
                    self.diagnose_indeterminate_overload(inference_root, &callee, &opposite);
                }
                self.recover_deferred_argument_questions(inference_root, arguments.expressions());
                return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
            }
            if !opposite.viable.is_empty() {
                self.diagnose_call_authorization_mismatch(
                    inference_root,
                    &callee,
                    &authorization,
                    &opposite.viable,
                );
                self.recover_deferred_argument_questions(inference_root, arguments.expressions());
                return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
            }
            prepared.rejected.extend(opposite.rejected);
        }

        let mut viable = prepared.viable;
        let rejected = prepared.rejected;

        let selected = match viable.len() {
            1 => viable
                .pop()
                .expect("one viable candidate remains after cardinality checking"),
            0 => {
                if self
                    .diagnose_context_free_synthesis_rejection(inference_root, &argument_syntheses)
                {
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                if let Some(failure) = unanimous_nested_refutation(&rejected) {
                    self.emit_prepared_call_failure(inference_root, &failure);
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                if let [CandidateRejection {
                    reason: reason @ CandidateRejectionReason::AmbiguousUserConversion(_),
                    ..
                }] = rejected.as_slice()
                {
                    self.diagnose_ambiguous_candidate_conversion(inference_root, reason);
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                if let [CandidateRejection {
                    reason: CandidateRejectionReason::MissingDirectUserConversion(rejection),
                    ..
                }] = rejected.as_slice()
                {
                    self.emit_missing_direct_user_conversion_diagnostic(
                        inference_root,
                        rejection.span,
                        rejection.source,
                        rejection.destination,
                        &rejection.path,
                    );
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                if let [CandidateRejection {
                    reason: CandidateRejectionReason::RecursiveUserConversion(rejection),
                    ..
                }] = rejected.as_slice()
                {
                    self.emit_recursive_user_conversion_diagnostic(
                        inference_root,
                        rejection.span,
                        rejection.provider,
                    );
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                if matched_candidate_count == 1 {
                    if let (
                        [CandidateRejection {
                            reason: CandidateRejectionReason::GenericSpecialization { error, .. },
                            ..
                        }],
                        Some(explicit),
                    ) = (rejected.as_slice(), explicit_generic_arguments.as_ref())
                    {
                        self.diagnose_unique_generic_specialization_error(
                            inference_root,
                            &callee,
                            explicit,
                            error,
                        );
                        self.recover_deferred_argument_questions(
                            inference_root,
                            arguments.expressions(),
                        );
                        return HIRExpression::Error(HIRErrorExpression::new(
                            span,
                            self.types.error(),
                        ));
                    }
                }
                if let [CandidateRejection {
                    reason: CandidateRejectionReason::CouldNotInferGenericArguments { parameters },
                    ..
                }] = rejected.as_slice()
                {
                    self.diagnose_uninferred_generic_call(
                        inference_root,
                        span,
                        &callee,
                        parameters,
                        arguments.expressions(),
                    );
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                self.diagnose_no_applicable_overload(
                    inference_root,
                    span,
                    &callee,
                    expected_result,
                    &rejected,
                );
                self.recover_deferred_argument_questions(inference_root, arguments.expressions());
                return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
            }
            _ => {
                let evidence = viable
                    .iter()
                    .map(|candidate| &candidate.evidence)
                    .collect::<Vec<_>>();
                let Some(selected_index) = preferred_candidate_index(&evidence) else {
                    self.diagnose_ambiguous_overload(inference_root, span, &callee, &viable);
                    self.recover_deferred_argument_questions(
                        inference_root,
                        arguments.expressions(),
                    );
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                };
                viable.swap_remove(selected_index)
            }
        };

        self.materialize_selected_candidate(
            inference_root,
            SelectedCallSource {
                span,
                callee,
                call_site,
                authorization,
            },
            arguments,
            selected,
        )
    }

    /// Prepares one nested call entirely beneath its enclosing candidate.
    ///
    /// The expected result is the enclosing parameter endpoint after any outer
    /// generic inference has become ground. Every nested declaration still
    /// receives its own child world. Selection composes exactly one of those
    /// transactions into `parent`; no diagnostic or HIR is published until the
    /// outermost candidate commits. A nested ambiguity remains indeterminate so
    /// it cannot make its enclosing interpretation spuriously preferable.
    pub(super) fn prepare_nested_call_coercion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        parent: &mut GroundCandidateInferenceWorld,
        call: &DeferredCall,
        expected_result: CheckedTypeTerm,
    ) -> Result<CoercionPreparation, super::solver::SolverError> {
        let mut authorized_shapes = Vec::new();
        let mut poisoned = false;
        for candidate in call.callee.candidates().iter().copied() {
            let shape = self.overload_candidate_shape(inference_root, candidate);
            match shape {
                CandidateShape::Ordinary { .. } | CandidateShape::Generic { .. } => {
                    if let Ok(matched) = Self::match_callable_candidate_arguments(
                        shape,
                        call.arguments.written(),
                        call.call_site.argument_notation(),
                    ) {
                        let effects = matched
                            .shape
                            .callable_effects()
                            .expect("argument matching accepts only callable shapes");
                        if authorization_admits_effects(&call.authorization, effects) {
                            authorized_shapes.push(matched);
                        }
                    }
                }
                CandidateShape::NonCallable { .. } => {}
                CandidateShape::Poisoned { .. } => poisoned = true,
            }
        }
        if poisoned {
            return Ok(CoercionPreparation::Poisoned);
        }
        if authorized_shapes.is_empty() {
            // An opposite-effect declaration is not an interpretation of the
            // call as written. Nested preparation remains diagnostic-free; if
            // every outer interpretation fails, a later terminal-diagnostic
            // policy must retain the enclosing failure because this path has
            // not collected the ordinary structural or authorization facts.
            return Ok(CoercionPreparation::Refuted);
        }

        if let Some(roles) = self.compiler_prelude_roles {
            self.demand_structural_conformance_facts(
                Some(inference_root),
                call.visibility,
                roles.implicit_conversion().constructor(),
            )
            .unwrap_or_else(|error| {
                panic!("a nested overload call formed an invalid conversion preflight: {error}")
            });
        }
        let argument_syntheses = call
            .arguments
            .expressions()
            .iter()
            .map(|argument| self.prepare_context_free_synthesis(argument))
            .collect::<Vec<_>>();
        let context = CandidateCallContext {
            inference_root,
            call_span: call.span,
            explicit_generic_arguments: call.explicit_generic_arguments.as_ref(),
            arguments: call.arguments.expressions(),
            argument_syntheses: &argument_syntheses,
            expected_result: Some(expected_result),
            visibility: call.visibility,
            available_requirements: &call.available_requirements,
        };
        let mut prepared = PreparedCandidateSet::default();
        for matched in authorized_shapes {
            prepared.push(self.prepare_overload_candidate(
                CandidateForkSource::Candidate(parent),
                matched,
                context,
            ));
        }
        if prepared.poisoned {
            return Ok(CoercionPreparation::Poisoned);
        }
        if prepared.has_indeterminate {
            let failure = prepared
                .unanimous_nested_indeterminacy()
                .unwrap_or_else(|| PreparedCallFailure::indeterminate(call, &prepared));
            return Ok(CoercionPreparation::NestedCallIndeterminacy(Box::new(
                failure,
            )));
        }

        let mut viable = prepared.viable;
        let mut selected = match viable.len() {
            0 => {
                let failure =
                    unanimous_nested_refutation(&prepared.rejected).unwrap_or_else(|| {
                        PreparedCallFailure::no_applicable(
                            call,
                            Some(expected_result),
                            prepared.rejected,
                        )
                    });
                return Ok(CoercionPreparation::NestedCallRefutation(Box::new(failure)));
            }
            1 => viable
                .pop()
                .expect("one nested candidate remains after cardinality checking"),
            _ => {
                let evidence = viable
                    .iter()
                    .map(|candidate| &candidate.evidence)
                    .collect::<Vec<_>>();
                let Some(selected_index) = preferred_candidate_index(&evidence) else {
                    return Ok(CoercionPreparation::NestedCallIndeterminacy(Box::new(
                        PreparedCallFailure::ambiguous(call, &viable),
                    )));
                };
                viable.swap_remove(selected_index)
            }
        };
        parent.commit_nested_candidate_world(&self.types, &mut selected.transaction)?;
        Ok(CoercionPreparation::Ready(PreparedCoercion::Call(
            Box::new(selected.plan),
        )))
    }

    /// Demands immutable declaration facts before any speculative work begins.
    ///
    fn overload_candidate_shape(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> CandidateShape {
        let content = self
            .declarations
            .content(declaration.content())
            .expect("lookup candidates resolve in the declaration index");
        match content.kind() {
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CompilerOperation(_) => {
                let signature = self.query_callable_signature(Some(inference_root), declaration);
                if signature.contains_error() {
                    CandidateShape::Poisoned { declaration }
                } else {
                    CandidateShape::Ordinary {
                        declaration,
                        signature,
                    }
                }
            }
            DeclContentKind::Generic(generic)
                if matches!(
                    self.declarations
                        .content(generic.inner_content())
                        .map(DeclContent::kind),
                    Some(DeclContentKind::Function(_))
                ) =>
            {
                let generic_signature =
                    self.query_generic_signature(Some(inference_root), declaration);
                let callable_signature = self.query_callable_signature(
                    Some(inference_root),
                    generic_signature.inner_declaration(),
                );
                if generic_signature.contains_error() || callable_signature.contains_error() {
                    CandidateShape::Poisoned { declaration }
                } else {
                    CandidateShape::Generic {
                        declaration,
                        generic_signature,
                        callable_signature,
                    }
                }
            }
            DeclContentKind::Alias(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::Enum(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::CoreScalarType(_)
            | DeclContentKind::CoreStringType(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::ForeignByteRegionOperation(_) => {
                CandidateShape::NonCallable { declaration }
            }
        }
    }

    /// Matches one callable shape without opening candidate-local state.
    ///
    /// The generic alternative deliberately contributes its template callable
    /// signature. Specialization may replace parameter types, but it must
    /// preserve the canonical parameter count, labels, and ordinal mapping
    /// established here.
    ///
    fn match_callable_candidate_arguments(
        shape: CandidateShape,
        written_arguments: &ValidatedWrittenArguments,
        notation: ArgumentNotation,
    ) -> Result<MatchedCandidateShape, CandidateArgumentMismatch> {
        let (declaration, signature) = match &shape {
            CandidateShape::Ordinary {
                declaration,
                signature,
            } => (*declaration, signature),
            CandidateShape::Generic {
                declaration,
                callable_signature,
                ..
            } => (*declaration, callable_signature),
            CandidateShape::NonCallable { .. } | CandidateShape::Poisoned { .. } => {
                unreachable!("argument preflight receives only callable candidate shapes")
            }
        };
        let parameters = signature
            .parameters()
            .iter()
            .enumerate()
            .map(|(ordinal, parameter)| {
                MatchableParameter::with_passing_mode(
                    ordinal,
                    parameter.external_label(),
                    parameter.passing_mode(),
                    ParameterProvision::Required,
                )
            })
            .collect::<Vec<_>>();
        match match_arguments(&parameters, written_arguments, notation) {
            Ok(argument_match) => Ok(MatchedCandidateShape {
                shape,
                argument_match,
            }),
            Err(failure) => Err(CandidateArgumentMismatch {
                declaration,
                parameter_count: signature.parameters().len(),
                failure: Box::new(failure),
            }),
        }
    }

    /// Prepares one label-compatible candidate inside an isolated solver world.
    ///
    /// The supplied mapping is the only authority for argument-to-parameter
    /// correspondence. Generic inference, ground coercion planning, ranking
    /// sites, and eventual HIR materialization all consume that same mapping.
    ///
    fn prepare_overload_candidate(
        &mut self,
        fork_source: CandidateForkSource<'_>,
        matched: MatchedCandidateShape,
        context: CandidateCallContext<'_>,
    ) -> CandidateDisposition {
        let MatchedCandidateShape {
            shape,
            argument_match,
        } = matched;
        let CandidateCallContext {
            inference_root,
            call_span,
            explicit_generic_arguments,
            arguments,
            argument_syntheses,
            expected_result,
            visibility,
            available_requirements,
        } = context;
        let declaration = shape.declaration();
        assert!(
            argument_match.omitted_parameter_ordinals().is_empty(),
            "the implemented deferred-call subset has no defaulted parameters",
        );
        assert_eq!(
            argument_match.parameter_ordinals().len(),
            arguments.len(),
            "candidate preflight maps every source argument exactly once",
        );
        assert_eq!(
            argument_syntheses.len(),
            arguments.len(),
            "call-owned synthesis facts parallel source arguments",
        );

        // Argument matching occurred before this candidate owns solver state.
        // All remaining inference, conversion, and conformance failures stay in
        // this child world until selection commits exactly one transaction.
        //
        let candidate = match fork_source {
            CandidateForkSource::Root(root) => self
                .solver
                .fork_candidate_world(&self.types, root)
                .expect("a top-level overload candidate forks from its active statement root"),
            CandidateForkSource::Candidate(parent) => parent
                .fork_nested_candidate_world(&self.types)
                .expect("a nested overload candidate forks from its speculative parent"),
        };
        let (mut candidate, callee, signature) = match shape {
            CandidateShape::Ordinary {
                declaration,
                signature,
            } => {
                if let Some(explicit_generic_arguments) = explicit_generic_arguments {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::ExplicitGenericArgumentsOnNonGeneric {
                            application_span: explicit_generic_arguments.application_span(),
                        },
                    }));
                }

                (
                    GroundCandidateInferenceWorld::open(candidate),
                    PreparedCallee::Ordinary(declaration),
                    PreparedCallableSignature::existing(&signature),
                )
            }
            CandidateShape::Generic {
                declaration,
                generic_signature,
                callable_signature,
            } => {
                let complete_parameter_count = generic_signature.parameters().len();
                let written_parameter_count = generic_signature.written_parameter_count();
                assert!(
                    written_parameter_count <= complete_parameter_count,
                    "a generic signature's written prefix must fit inside its complete telescope",
                );
                let has_hidden_parameter_suffix =
                    written_parameter_count < complete_parameter_count;

                // A wholly written telescope retains the direct preparation
                // path. No solver variables are necessary because source
                // syntax supplies every parameter that the specialization
                // frame will contain.
                if let (Some(explicit_generic_arguments), false) =
                    (explicit_generic_arguments, has_hidden_parameter_suffix)
                {
                    let prepared_generic =
                        match super::specialization::prepare_source_generic_specialization_with_signature(
                            self.specialization_context(),
                            declaration,
                            &generic_signature,
                            explicit_generic_arguments.arguments().iter().copied(),
                        ) {
                            Ok(prepared) => prepared,
                            Err(error) => {
                                if error.is_poisoned() {
                                    self.close_unselected_candidate(candidate);
                                    return CandidateDisposition::Poisoned;
                                }
                                let argument_span = error.argument_index().and_then(|index| {
                                    explicit_generic_arguments.argument_span(index)
                                });
                                self.close_unselected_candidate(candidate);
                                return CandidateDisposition::Refuted(Box::new(
                                    CandidateRejection {
                                        declaration,
                                        reason: CandidateRejectionReason::GenericSpecialization {
                                            error: Box::new(error),
                                            argument_span,
                                        },
                                    },
                                ));
                            }
                        };
                    let prepared = match prepared_generic
                        .instantiate_callable(self.specialization_context(), &callable_signature)
                    {
                        Ok(prepared) => prepared,
                        Err(CallableSpecializationInstantiationError::Refuted(error)) => {
                            let argument_span = error
                                .argument_index()
                                .and_then(|index| explicit_generic_arguments.argument_span(index));
                            self.close_unselected_candidate(candidate);
                            return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                                declaration,
                                reason: CandidateRejectionReason::GenericSpecialization {
                                    error,
                                    argument_span,
                                },
                            }));
                        }
                        Err(CallableSpecializationInstantiationError::Capability(error)) => {
                            self.close_unselected_candidate(candidate);
                            return CandidateDisposition::ExplainedIndeterminate(Box::new(
                                CandidateIndeterminacy {
                                    declaration,
                                    reason:
                                        CandidateIndeterminacyReason::GenericSpecializationCapability {
                                            application_span:
                                                explicit_generic_arguments.application_span(),
                                            error,
                                        },
                                },
                            ));
                        }
                        Err(error @ CallableSpecializationInstantiationError::Invariant { .. }) => {
                            panic!(
                                "overload candidate instantiation violated checked structural knowledge: {error}"
                            )
                        }
                    };
                    let signature = prepared.callable_signature().clone();
                    let evidence = match self.prepare_generic_conformance_arguments(
                        inference_root,
                        visibility,
                        available_requirements,
                        &generic_signature,
                        &prepared,
                    ) {
                        GenericConformancePreparation::Ready(evidence) => evidence,
                        GenericConformancePreparation::Refuted(reason) => {
                            self.close_unselected_candidate(candidate);
                            return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                                declaration,
                                reason: *reason,
                            }));
                        }
                        GenericConformancePreparation::Indeterminate => {
                            self.close_unselected_candidate(candidate);
                            return CandidateDisposition::Indeterminate;
                        }
                        GenericConformancePreparation::Poisoned => {
                            self.close_unselected_candidate(candidate);
                            return CandidateDisposition::Poisoned;
                        }
                    };

                    (
                        GroundCandidateInferenceWorld::open(candidate),
                        PreparedCallee::Generic {
                            specialization: Box::new(prepared),
                            evidence,
                        },
                        signature,
                    )
                } else {
                    // A mixed application validates its written prefix before
                    // opening inference over the hidden suffix. The prefix is
                    // immutable candidate knowledge, while every constraint
                    // introduced for the suffix remains in this candidate's
                    // isolated solver world.
                    let prepared_written_prefix = if let Some(explicit_generic_arguments) =
                        explicit_generic_arguments
                    {
                        match super::specialization::prepare_source_generic_argument_prefix_with_signature(
                            self.specialization_context(),
                            declaration,
                            &generic_signature,
                            explicit_generic_arguments.arguments().iter().copied(),
                        ) {
                            Ok(prepared) => Some(prepared),
                            Err(error) => {
                                if error.is_poisoned() {
                                    self.close_unselected_candidate(candidate);
                                    return CandidateDisposition::Poisoned;
                                }
                                let argument_span = error.argument_index().and_then(|index| {
                                    explicit_generic_arguments.argument_span(index)
                                });
                                self.close_unselected_candidate(candidate);
                                return CandidateDisposition::Refuted(Box::new(
                                    CandidateRejection {
                                        declaration,
                                        reason: CandidateRejectionReason::GenericSpecialization {
                                            error: Box::new(error),
                                            argument_span,
                                        },
                                    },
                                ));
                            }
                        }
                    } else {
                        None
                    };
                    let inference_context = InferredGenericCandidateContext {
                        declaration,
                        generic_signature: &generic_signature,
                        callable_signature: &callable_signature,
                        arguments,
                        argument_syntheses,
                        argument_match: &argument_match,
                        expected_result,
                        prepared_written_prefix: prepared_written_prefix.as_ref(),
                        written_arguments: explicit_generic_arguments
                            .map(DeferredExplicitGenericArguments::arguments)
                            .unwrap_or_default(),
                    };
                    match self.prepare_inferred_generic_candidate(candidate, inference_context) {
                        InferredGenericPreparation::Ready {
                            world,
                            specialization,
                        } => {
                            let signature = specialization.callable_signature().clone();
                            let evidence = match self.prepare_generic_conformance_arguments(
                                inference_root,
                                visibility,
                                available_requirements,
                                &generic_signature,
                                &specialization,
                            ) {
                                GenericConformancePreparation::Ready(evidence) => evidence,
                                GenericConformancePreparation::Refuted(reason) => {
                                    self.close_unselected_ground_candidate(*world);
                                    return CandidateDisposition::Refuted(Box::new(
                                        CandidateRejection {
                                            declaration,
                                            reason: *reason,
                                        },
                                    ));
                                }
                                GenericConformancePreparation::Indeterminate => {
                                    self.close_unselected_ground_candidate(*world);
                                    return CandidateDisposition::Indeterminate;
                                }
                                GenericConformancePreparation::Poisoned => {
                                    self.close_unselected_ground_candidate(*world);
                                    return CandidateDisposition::Poisoned;
                                }
                            };
                            (
                                *world,
                                PreparedCallee::Generic {
                                    specialization: Box::new(specialization),
                                    evidence,
                                },
                                signature,
                            )
                        }
                        InferredGenericPreparation::Refuted(reason) => {
                            return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                                declaration,
                                reason,
                            }));
                        }
                        InferredGenericPreparation::Indeterminate => {
                            return CandidateDisposition::Indeterminate;
                        }
                        InferredGenericPreparation::Poisoned => {
                            return CandidateDisposition::Poisoned;
                        }
                    }
                }
            }
            CandidateShape::NonCallable { .. } | CandidateShape::Poisoned { .. } => {
                unreachable!("only matched callable shapes may enter candidate preparation")
            }
        };
        assert_eq!(
            signature.parameters().len(),
            argument_match.parameter_ordinals().len(),
            "specialization preserves the all-required parameter shape matched in preflight",
        );
        assert!(
            argument_match
                .parameter_ordinals()
                .iter()
                .all(|ordinal| *ordinal < signature.parameters().len()),
            "preflight parameter ordinals remain valid after specialization",
        );
        let mut plans = Vec::with_capacity(arguments.len());
        let mut criteria =
            Vec::with_capacity(arguments.len() + usize::from(expected_result.is_some()));
        for (argument_ordinal, (argument, parameter_ordinal)) in arguments
            .iter()
            .zip(argument_match.parameter_ordinals())
            .enumerate()
        {
            if argument.contains_error() {
                self.close_unselected_ground_candidate(candidate);
                return CandidateDisposition::Poisoned;
            }
            let parameter = &signature.parameters()[*parameter_ordinal];
            let parameter_type = parameter.checked_type().find_existing(&self.types);
            if parameter.passing_mode() == ParameterPassingMode::Inout {
                let Some(parameter_type) = parameter_type else {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::ExplainedIndeterminate(Box::new(
                        CandidateIndeterminacy {
                            declaration,
                            reason: CandidateIndeterminacyReason::PreparedArgumentEndpoint {
                                ordinal: argument_ordinal,
                                argument_span: argument.span(),
                                detail:
                                    "`inout` identity checking requires the specialized parameter type to have canonical identity",
                            },
                        },
                    ));
                };
                let place = match argument {
                    PrecheckedExpression::Place(place) => place,
                    _ => {
                        self.close_unselected_ground_candidate(candidate);
                        return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                            declaration,
                            reason: CandidateRejectionReason::InoutRequiresWritablePlace {
                                ordinal: argument_ordinal,
                                argument_span: argument.span(),
                                read_only: false,
                            },
                        }));
                    }
                };
                if !place.capabilities().is_writable() {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::InoutRequiresWritablePlace {
                            ordinal: argument_ordinal,
                            argument_span: argument.span(),
                            read_only: true,
                        },
                    }));
                }
                if place.stored_type() != parameter_type {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::InoutTypeMismatch {
                            ordinal: argument_ordinal,
                            argument_span: argument.span(),
                            actual: place.stored_type(),
                            expected: parameter_type,
                        },
                    }));
                }
                criteria.push(ConversionCriterion::new(
                    ConversionSite::Argument(argument_ordinal),
                    ConversionQuality::Identity,
                ));
                plans.push(PreparedCallArgument::Inout);
                continue;
            }
            let preparation = self
                .prepare_candidate_coercion_for_expected(
                    inference_root,
                    &mut candidate,
                    argument,
                    argument_syntheses[argument_ordinal].source_type(),
                    parameter.checked_type(),
                    visibility,
                )
                .expect("candidate endpoints belong to this semantic program");
            match preparation {
                CoercionPreparation::Ready(plan) => {
                    criteria.push(ConversionCriterion::new(
                        ConversionSite::Argument(argument_ordinal),
                        ConversionQuality::from_prepared_argument_coercion(
                            &plan,
                            argument_syntheses[argument_ordinal].source_type(),
                        ),
                    ));
                    plans.push(PreparedCallArgument::Value(Box::new(plan)));
                }
                CoercionPreparation::AmbiguousUserConversion { implementations } => {
                    let Some(parameter_type) = parameter_type else {
                        self.close_unselected_ground_candidate(candidate);
                        return CandidateDisposition::ExplainedIndeterminate(Box::new(
                            CandidateIndeterminacy {
                                declaration,
                                reason: CandidateIndeterminacyReason::PreparedArgumentEndpoint {
                                    ordinal: argument_ordinal,
                                    argument_span: argument.span(),
                                    detail:
                                        "a nested conversion is ambiguous while the specialized parameter type is still pending",
                                },
                            },
                        ));
                    };
                    let source = argument
                        .value_source_type()
                        .or_else(|| argument_syntheses[argument_ordinal].source_type())
                        .expect("ambiguous conversion evidence requires a ground value source");
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::AmbiguousUserConversion(Box::new(
                            AmbiguousUserConversionRejection {
                                site: ConversionSite::Argument(argument_ordinal),
                                span: argument.span(),
                                source,
                                destination: parameter_type,
                                implementations,
                            },
                        )),
                    }));
                }
                CoercionPreparation::MissingDirectUserConversion(path) => {
                    let Some(parameter_type) = parameter_type else {
                        self.close_unselected_ground_candidate(candidate);
                        return CandidateDisposition::ExplainedIndeterminate(Box::new(
                            CandidateIndeterminacy {
                                declaration,
                                reason: CandidateIndeterminacyReason::PreparedArgumentEndpoint {
                                    ordinal: argument_ordinal,
                                    argument_span: argument.span(),
                                    detail:
                                        "a nested conversion path requires a direct provider while the specialized parameter type is still pending",
                                },
                            },
                        ));
                    };
                    let source = argument
                        .value_source_type()
                        .or_else(|| argument_syntheses[argument_ordinal].source_type())
                        .expect("an indirect conversion path requires a ground value source");
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::MissingDirectUserConversion(Box::new(
                            MissingDirectUserConversionRejection {
                                site: ConversionSite::Argument(argument_ordinal),
                                span: argument.span(),
                                source,
                                destination: parameter_type,
                                path,
                            },
                        )),
                    }));
                }
                CoercionPreparation::RecursiveUserConversion { provider } => {
                    let Some(parameter_type) = parameter_type else {
                        self.close_unselected_ground_candidate(candidate);
                        return CandidateDisposition::ExplainedIndeterminate(Box::new(
                            CandidateIndeterminacy {
                                declaration,
                                reason: CandidateIndeterminacyReason::PreparedArgumentEndpoint {
                                    ordinal: argument_ordinal,
                                    argument_span: argument.span(),
                                    detail:
                                        "a nested conversion recursively depends on its provider while the specialized parameter type is still pending",
                                },
                            },
                        ));
                    };
                    let source = argument
                        .value_source_type()
                        .or_else(|| argument_syntheses[argument_ordinal].source_type())
                        .expect("recursive conversion evidence requires a ground value source");
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::RecursiveUserConversion(Box::new(
                            RecursiveUserConversionRejection {
                                site: ConversionSite::Argument(argument_ordinal),
                                span: argument.span(),
                                source,
                                destination: parameter_type,
                                provider,
                            },
                        )),
                    }));
                }
                CoercionPreparation::SymbolicArrayCount { span, actual } => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::ExplainedIndeterminate(Box::new(
                        CandidateIndeterminacy {
                            declaration,
                            reason: CandidateIndeterminacyReason::SymbolicArrayCount {
                                ordinal: argument_ordinal,
                                argument_span: span,
                                actual,
                            },
                        },
                    ));
                }
                CoercionPreparation::UnsupportedPreparedEndpoint { span, detail } => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::ExplainedIndeterminate(Box::new(
                        CandidateIndeterminacy {
                            declaration,
                            reason: CandidateIndeterminacyReason::PreparedArgumentEndpoint {
                                ordinal: argument_ordinal,
                                argument_span: span,
                                detail,
                            },
                        },
                    ));
                }
                CoercionPreparation::NestedCallRefutation(failure) => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::NestedCall(failure),
                    }));
                }
                CoercionPreparation::NestedCallIndeterminacy(failure) => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::ExplainedIndeterminate(Box::new(
                        CandidateIndeterminacy {
                            declaration,
                            reason: CandidateIndeterminacyReason::NestedCall(failure),
                        },
                    ));
                }
                CoercionPreparation::Refuted => {
                    let reason = if let Some(parameter_type) = parameter_type {
                        CandidateRejectionReason::Argument {
                            ordinal: argument_ordinal,
                            expected: parameter_type,
                            source: self.overload_argument_description(
                                argument,
                                argument_syntheses[argument_ordinal].source_type(),
                            ),
                        }
                    } else {
                        CandidateRejectionReason::PreparedArgument {
                            ordinal: argument_ordinal,
                            source: self.overload_argument_description(
                                argument,
                                argument_syntheses[argument_ordinal].source_type(),
                            ),
                        }
                    };
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason,
                    }));
                }
                CoercionPreparation::Indeterminate => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Indeterminate;
                }
                CoercionPreparation::Poisoned => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Poisoned;
                }
            }
        }

        let result_plan = if let Some(expected_result) = expected_result {
            let Some(return_type) = signature.return_type().find_existing(&self.types) else {
                self.close_unselected_ground_candidate(candidate);
                return CandidateDisposition::ExplainedIndeterminate(Box::new(
                    CandidateIndeterminacy {
                        declaration,
                        reason: CandidateIndeterminacyReason::PreparedResultEndpoint { call_span },
                    },
                ));
            };
            let preparation = self
                .prepare_candidate_checked_type_coercion(
                    inference_root,
                    &candidate,
                    return_type,
                    expected_result,
                    visibility,
                )
                .expect("candidate result endpoints belong to this semantic program");
            match preparation {
                CoercionPreparation::Ready(plan) => {
                    criteria.push(ConversionCriterion::new(
                        ConversionSite::Result,
                        ConversionQuality::from_prepared_coercion(&plan),
                    ));
                    Some(plan)
                }
                CoercionPreparation::AmbiguousUserConversion { implementations } => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::AmbiguousUserConversion(Box::new(
                            AmbiguousUserConversionRejection {
                                site: ConversionSite::Result,
                                span: call_span,
                                source: return_type,
                                destination: expected_result,
                                implementations,
                            },
                        )),
                    }));
                }
                CoercionPreparation::MissingDirectUserConversion(path) => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::MissingDirectUserConversion(Box::new(
                            MissingDirectUserConversionRejection {
                                site: ConversionSite::Result,
                                span: call_span,
                                source: return_type,
                                destination: expected_result,
                                path,
                            },
                        )),
                    }));
                }
                CoercionPreparation::RecursiveUserConversion { provider } => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::RecursiveUserConversion(Box::new(
                            RecursiveUserConversionRejection {
                                site: ConversionSite::Result,
                                span: call_span,
                                source: return_type,
                                destination: expected_result,
                                provider,
                            },
                        )),
                    }));
                }
                CoercionPreparation::SymbolicArrayCount { .. } => {
                    unreachable!("checked result coercion cannot prepare an Array literal count")
                }
                CoercionPreparation::UnsupportedPreparedEndpoint { .. } => {
                    unreachable!("checked result coercion starts from canonical endpoint types")
                }
                CoercionPreparation::NestedCallRefutation(_)
                | CoercionPreparation::NestedCallIndeterminacy(_) => {
                    unreachable!("checked result coercion contains no nested expression")
                }
                CoercionPreparation::Refuted => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::Result {
                            actual: return_type,
                            expected: expected_result,
                        },
                    }));
                }
                CoercionPreparation::Indeterminate => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Indeterminate;
                }
                CoercionPreparation::Poisoned => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Poisoned;
                }
            }
        } else {
            None
        };

        match candidate
            .finish(&self.types)
            .expect("candidate closure preserves solver structure")
        {
            CandidateInferenceClosure::Viable(transaction) => {
                CandidateDisposition::Viable(Box::new(PreparedCandidate {
                    plan: PreparedCallPlan {
                        source_declaration: declaration,
                        callee,
                        signature,
                        argument_match,
                        argument_plans: plans.into_boxed_slice(),
                        result_plan,
                        evidence: CandidateEvidence::new(criteria.into_boxed_slice()),
                    },
                    transaction,
                }))
            }
            CandidateInferenceClosure::Refuted => {
                CandidateDisposition::Refuted(Box::new(CandidateRejection {
                    declaration,
                    reason: CandidateRejectionReason::ContradictoryRequirements,
                }))
            }
            CandidateInferenceClosure::Indeterminate => CandidateDisposition::Indeterminate,
            CandidateInferenceClosure::Poisoned => CandidateDisposition::Poisoned,
        }
    }

    /// Instantiates and proves every implicit requirement of one candidate.
    ///
    /// The operation deliberately runs after the candidate's generic
    /// arguments are ground but before overload selection. Abstract evidence
    /// is forwarded by exact structural identity. Concrete evidence is only a
    /// prepared recipe here; publishing its proposition, implementation frame,
    /// and witness belongs to selected-candidate materialization.
    fn prepare_generic_conformance_arguments(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        visibility: ProviderVisibilityContext,
        available_requirements: &[GenericConformanceRequirement],
        signature: &GenericSignature,
        specialization: &PreparedCallableSpecialization,
    ) -> GenericConformancePreparation {
        let mut evidence = Vec::with_capacity(signature.requirements().len());
        for requirement in signature.requirements() {
            let template = self
                .protocols
                .proposition(requirement.proposition())
                .expect("a checked generic requirement retains its protocol proposition");
            let constructor = template.constructor();
            let template_arguments = template.arguments().to_vec();
            let mut arguments = Vec::with_capacity(template_arguments.len());
            for argument in &template_arguments {
                let instantiated = match specialization
                    .instantiate_normal_form(self.specialization_context(), argument)
                {
                    Ok(instantiated) => instantiated,
                    Err(
                        super::CompileTimeNormalizationError::ConcreteSpecializationUnsupported {
                            ..
                        }
                        | super::CompileTimeNormalizationError::TypeUnavailable { .. },
                    ) => return GenericConformancePreparation::Indeterminate,
                    Err(error) => panic!(
                        "a checked generic requirement must remain valid during substitution: {error}"
                    ),
                };
                if matches!(instantiated, super::CompileTimeNormalForm::Poisoned { .. }) {
                    return GenericConformancePreparation::Poisoned;
                }
                arguments.push(instantiated);
            }

            // Requirements are accumulated outermost-to-innermost. If a
            // nested binder repeats a proposition already assumed outside it,
            // the nearest assumption is the evidence naturally in scope.
            let abstract_requirement = available_requirements.iter().rev().find_map(|available| {
                let proposition = self.protocols.proposition(available.proposition())?;
                (proposition.constructor() == constructor
                    && proposition.arguments() == arguments.as_slice())
                .then_some(available.reference())
            });
            if let Some(requirement) = abstract_requirement {
                evidence.push(PreparedConformanceArgument::Abstract(requirement));
                continue;
            }

            let proposition =
                StructuralProtocolProposition::new(constructor, arguments.into_boxed_slice());
            match self.prepare_structural_conformance_resolution(
                Some(inference_root),
                visibility,
                proposition,
            ) {
                Ok(PreparedGroundConformanceResolution::Unique(witness)) => {
                    evidence.push(PreparedConformanceArgument::Concrete(witness));
                }
                Ok(PreparedGroundConformanceResolution::Unsatisfied) => {
                    return GenericConformancePreparation::Refuted(Box::new(
                        CandidateRejectionReason::MissingConformance { constructor },
                    ));
                }
                Ok(PreparedGroundConformanceResolution::Ambiguous { .. }) => {
                    return GenericConformancePreparation::Refuted(Box::new(
                        CandidateRejectionReason::AmbiguousConformance { constructor },
                    ));
                }
                Err(ConformanceResolutionError::PoisonedPrerequisite) => {
                    return GenericConformancePreparation::Poisoned;
                }
                Err(
                    ConformanceResolutionError::UnsupportedCapability { .. }
                    | ConformanceResolutionError::IndeterminateCandidate { .. },
                ) => return GenericConformancePreparation::Indeterminate,
                Err(
                    error @ (ConformanceResolutionError::UnknownVisibilityScope { .. }
                    | ConformanceResolutionError::UnknownProtocolProposition { .. }
                    | ConformanceResolutionError::CompilerInvariant { .. }),
                ) => panic!(
                    "a checked call formed an invalid structural conformance request: {error}"
                ),
            }
        }

        GenericConformancePreparation::Ready(evidence.into_boxed_slice())
    }

    /// Infers a generic telescope suffix without retaining provisional evidence.
    ///
    /// With no explicit clause the suffix is the complete telescope. A mixed
    /// call instead begins after a separately validated written prefix, whose
    /// normalization environment fixes those source arguments while hidden
    /// parameters receive candidate-local existentials. Once the local scope
    /// closes, the complete written-plus-inferred argument list enters the same
    /// pure specialization preparation used by direct explicit application.
    /// Ordinary ground coercion preparation runs later against that durable
    /// signature, so ranking never observes provisional witnesses or a partial
    /// specialization frame.
    fn prepare_inferred_generic_candidate(
        &self,
        mut candidate: CandidateInferenceWorld,
        context: InferredGenericCandidateContext<'_>,
    ) -> InferredGenericPreparation {
        let InferredGenericCandidateContext {
            declaration,
            generic_signature,
            callable_signature,
            arguments,
            argument_syntheses,
            argument_match,
            expected_result,
            prepared_written_prefix,
            written_arguments,
        } = context;
        let normalizer = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        );
        let inferred_parameter_start = match prepared_written_prefix {
            Some(prefix) => {
                debug_assert_eq!(
                    prefix.generic(),
                    declaration,
                    "a prepared written prefix belongs to its candidate declaration",
                );
                debug_assert_eq!(
                    prefix.canonical_arguments().len(),
                    generic_signature.written_parameter_count(),
                    "a prepared written prefix must parallel the signature's source arity",
                );
                debug_assert_eq!(
                    written_arguments.len(),
                    generic_signature.written_parameter_count(),
                    "source arguments must parallel their validated written prefix",
                );
                generic_signature.written_parameter_count()
            }
            None => {
                debug_assert!(
                    written_arguments.is_empty(),
                    "all-inferred application cannot retain explicit source arguments",
                );
                0
            }
        };
        let base_environment = match prepared_written_prefix {
            Some(prefix) => prefix.telescope_environment().clone(),
            None => {
                let Ok(environment) = normalizer.environment_for(declaration.substitutions())
                else {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::GenericInferenceCapability {
                            detail: "candidate parent substitutions could not be normalized",
                        },
                    );
                };
                environment
            }
        };
        assert!(
            inferred_parameter_start <= generic_signature.parameters().len(),
            "an inferred suffix must begin within its complete telescope",
        );
        let inferred_parameter_count =
            generic_signature.parameters().len() - inferred_parameter_start;
        let mut overlay = Vec::with_capacity(inferred_parameter_count * 2);
        let mut inferred_terms = Vec::with_capacity(inferred_parameter_count);

        // A telescope is introduced in dependency order. Each declared type
        // can therefore use the exact candidate-local term associated with an
        // earlier template or contextual parameter reference, but never a
        // later one.
        for parameter in generic_signature
            .parameters()
            .iter()
            .copied()
            .skip(inferred_parameter_start)
        {
            let declared_type = match candidate.import_candidate_type_value(
                &self.types,
                &normalizer,
                &base_environment,
                &overlay,
                parameter.declared_type(),
            ) {
                Ok(declared_type) => declared_type,
                Err(CandidateTypeImportFailure::Unsupported) => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::GenericInferenceCapability {
                            detail:
                                "candidate telescope uses an unsupported compound inference shape",
                        },
                    );
                }
                Err(CandidateTypeImportFailure::Poisoned) => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Poisoned;
                }
                Err(
                    error @ (CandidateTypeImportFailure::Normalization(_)
                    | CandidateTypeImportFailure::Solver(_)),
                ) => panic!("candidate telescope type import violated ownership: {error:?}"),
            };
            let declared_type = candidate
                .project_type(&self.types, declared_type.term)
                .expect("a checked generic parameter annotation denotes a type");
            let contextual_parameter = DeclRef::new(
                parameter.declaration().content(),
                declaration.substitutions(),
            );
            let inferred = candidate
                .introduce_existential(
                    declared_type,
                    SolutionPreference::Least,
                    InferenceOrigin::candidate(self.declaration_name_span(contextual_parameter)),
                )
                .expect("a telescope parameter is visible at its candidate scope edge");

            overlay.push((parameter.declaration(), inferred));
            if contextual_parameter != parameter.declaration() {
                overlay.push((contextual_parameter, inferred));
            }
            inferred_terms.push(inferred);
        }

        let mut parameter_types = Vec::with_capacity(callable_signature.parameters().len());
        for parameter_type in callable_signature
            .parameters()
            .iter()
            .map(CallableParameterSignature::checked_type)
        {
            match candidate.import_candidate_type_value(
                &self.types,
                &normalizer,
                &base_environment,
                &overlay,
                parameter_type,
            ) {
                Ok(parameter_type) => parameter_types.push(Some(parameter_type)),
                Err(CandidateTypeImportFailure::Unsupported) => {
                    parameter_types.push(None);
                }
                Err(CandidateTypeImportFailure::Poisoned) => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Poisoned;
                }
                Err(
                    error @ (CandidateTypeImportFailure::Normalization(_)
                    | CandidateTypeImportFailure::Solver(_)),
                ) => panic!("candidate parameter type import violated ownership: {error:?}"),
            }
        }
        let return_type = match candidate.import_candidate_type_value(
            &self.types,
            &normalizer,
            &base_environment,
            &overlay,
            callable_signature.return_type(),
        ) {
            Ok(return_type) => Some(return_type),
            Err(CandidateTypeImportFailure::Unsupported) => None,
            Err(CandidateTypeImportFailure::Poisoned) => {
                self.close_unselected_candidate(candidate);
                return InferredGenericPreparation::Poisoned;
            }
            Err(
                error @ (CandidateTypeImportFailure::Normalization(_)
                | CandidateTypeImportFailure::Solver(_)),
            ) => panic!("candidate result type import violated ownership: {error:?}"),
        };
        let pattern = CandidateCallablePattern {
            parameter_types: parameter_types.into_boxed_slice(),
            return_type,
        };

        // Validate source-owned facts before candidate inference is divided
        // into evidence tiers. In particular, a deferred value cannot become
        // acceptable for an `inout` parameter merely because another site
        // solves its generic type first.
        for (argument_ordinal, parameter_ordinal) in argument_match
            .parameter_ordinals()
            .iter()
            .copied()
            .enumerate()
        {
            let argument = &arguments[argument_ordinal];
            if argument.contains_error() {
                self.close_unselected_candidate(candidate);
                return InferredGenericPreparation::Poisoned;
            }
            let parameter = &callable_signature.parameters()[parameter_ordinal];
            if parameter.passing_mode() == ParameterPassingMode::Inout {
                let place = match argument {
                    PrecheckedExpression::Place(place) => place,
                    _ => {
                        self.close_unselected_candidate(candidate);
                        return InferredGenericPreparation::Refuted(
                            CandidateRejectionReason::InoutRequiresWritablePlace {
                                ordinal: argument_ordinal,
                                argument_span: argument.span(),
                                read_only: false,
                            },
                        );
                    }
                };
                if !place.capabilities().is_writable() {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::InoutRequiresWritablePlace {
                            ordinal: argument_ordinal,
                            argument_span: argument.span(),
                            read_only: true,
                        },
                    );
                }
            }
        }

        // Generic evidence has an explicit strength order. Checked values and
        // places constrain every direct occurrence, while synthesized source
        // types only choose a still-unevidenced direct generic. HIR evaluation
        // order is unaffected: this phase only changes the isolated candidate
        // solver, and selected arguments still materialize in source order.
        let mut evidenced_terms = Vec::new();
        for (argument_ordinal, parameter_ordinal) in argument_match
            .parameter_ordinals()
            .iter()
            .copied()
            .enumerate()
        {
            let argument = &arguments[argument_ordinal];
            let Some(argument_type) = argument.value_source_type() else {
                continue;
            };
            let parameter = &callable_signature.parameters()[parameter_ordinal];
            let Some(parameter_type) = &pattern.parameter_types[parameter_ordinal] else {
                // Compound nominal patterns do not decompose to infer their
                // arguments. Another direct site may still solve the generic;
                // the ground pass then checks this complete parameter type.
                continue;
            };
            if !parameter_type.flexible {
                continue;
            }
            if argument_type.contains_error() {
                self.close_unselected_candidate(candidate);
                return InferredGenericPreparation::Poisoned;
            }
            let source = candidate
                .import_type_value(&self.types, argument_type)
                .expect("a checked argument type belongs to this semantic program");
            let outcome = if parameter.passing_mode() == ParameterPassingMode::Inout {
                candidate.enforce_term_identity(
                    &self.types,
                    source,
                    parameter_type.term,
                    InferenceOrigin::candidate(Some(argument.span())),
                )
            } else {
                candidate.enforce_type_convertibility(
                    &self.types,
                    source,
                    parameter_type.term,
                    InferenceOrigin::candidate(Some(argument.span())),
                )
            };
            match outcome.expect("candidate argument constraints preserve solver ownership") {
                CandidateConstraintOutcome::Accepted => {
                    if !evidenced_terms.contains(&parameter_type.term) {
                        evidenced_terms.push(parameter_type.term);
                    }
                }
                CandidateConstraintOutcome::Refuted => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::ContradictoryRequirements,
                    );
                }
                CandidateConstraintOutcome::Indeterminate => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Indeterminate;
                }
                CandidateConstraintOutcome::Poisoned => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Poisoned;
                }
            }
        }

        // Non-default structural synthesis is the next evidence tier. Collect
        // every source for one direct generic before applying any constraint:
        // unequal sources have no principled winner, so they contradict
        // symmetrically instead of letting written argument order choose one.
        let mut nondefault_structural_groups: Vec<(
            CandidateInferenceTerm,
            CheckedTypeTerm,
            usize,
        )> = Vec::new();
        for (argument_ordinal, parameter_ordinal) in argument_match
            .parameter_ordinals()
            .iter()
            .copied()
            .enumerate()
        {
            if arguments[argument_ordinal].value_source_type().is_some() {
                continue;
            }
            let Some(source) = argument_syntheses[argument_ordinal].known_source() else {
                continue;
            };
            if source.provenance() != ContextFreeSourceTypeProvenance::NonDefault {
                continue;
            }
            let Some(parameter_type) = &pattern.parameter_types[parameter_ordinal] else {
                continue;
            };
            if !parameter_type.flexible || evidenced_terms.contains(&parameter_type.term) {
                continue;
            }
            if source.checked_type().contains_error() {
                self.close_unselected_candidate(candidate);
                return InferredGenericPreparation::Poisoned;
            }
            if let Some((_, previous_source, _)) = nondefault_structural_groups
                .iter()
                .find(|(term, _, _)| *term == parameter_type.term)
            {
                if *previous_source != source.checked_type() {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::ContradictoryRequirements,
                    );
                }
                continue;
            }
            nondefault_structural_groups.push((
                parameter_type.term,
                source.checked_type(),
                argument_ordinal,
            ));
        }
        for (term, source_type, argument_ordinal) in nondefault_structural_groups {
            let source = candidate
                .import_type_value(&self.types, source_type)
                .expect("a synthesized argument type belongs to this semantic program");
            match candidate
                .enforce_type_convertibility(
                    &self.types,
                    source,
                    term,
                    InferenceOrigin::candidate(Some(arguments[argument_ordinal].span())),
                )
                .expect("candidate argument constraints preserve solver ownership")
            {
                CandidateConstraintOutcome::Accepted => {
                    if !evidenced_terms.contains(&term) {
                        evidenced_terms.push(term);
                    }
                }
                CandidateConstraintOutcome::Refuted => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::ContradictoryRequirements,
                    );
                }
                CandidateConstraintOutcome::Indeterminate => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Indeterminate;
                }
                CandidateConstraintOutcome::Poisoned => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Poisoned;
                }
            }
        }

        // An expected result outranks every default-derived source. It still
        // participates after non-default argument evidence, so disagreement
        // between two genuinely contextual facts remains a contradiction.
        if let Some(return_type) = &pattern.return_type {
            if return_type.flexible {
                if let Some(expected_result) = expected_result {
                    let destination = candidate
                        .import_type_value(&self.types, expected_result)
                        .expect("an expected result belongs to this semantic program");
                    match candidate
                        .enforce_type_convertibility(
                            &self.types,
                            return_type.term,
                            destination,
                            InferenceOrigin::candidate(None),
                        )
                        .expect("candidate result constraints preserve solver ownership")
                    {
                        CandidateConstraintOutcome::Accepted => {
                            if !evidenced_terms.contains(&return_type.term) {
                                evidenced_terms.push(return_type.term);
                            }
                        }
                        CandidateConstraintOutcome::Refuted => {
                            self.close_unselected_candidate(candidate);
                            return InferredGenericPreparation::Refuted(
                                CandidateRejectionReason::ContradictoryRequirements,
                            );
                        }
                        CandidateConstraintOutcome::Indeterminate => {
                            self.close_unselected_candidate(candidate);
                            return InferredGenericPreparation::Indeterminate;
                        }
                        CandidateConstraintOutcome::Poisoned => {
                            self.close_unselected_candidate(candidate);
                            return InferredGenericPreparation::Poisoned;
                        }
                    }
                }
            }
        }

        // Default-derived structural and scalar sources are a final fallback.
        // As above, equal evidence is deduplicated and unequal evidence is
        // rejected before the candidate solver can privilege one source site.
        let mut default_groups: Vec<(CandidateInferenceTerm, CheckedTypeTerm, usize)> = Vec::new();
        for (argument_ordinal, parameter_ordinal) in argument_match
            .parameter_ordinals()
            .iter()
            .copied()
            .enumerate()
        {
            if arguments[argument_ordinal].value_source_type().is_some() {
                continue;
            }
            let Some(source) = argument_syntheses[argument_ordinal].known_source() else {
                continue;
            };
            if source.provenance() != ContextFreeSourceTypeProvenance::DefaultDerived {
                continue;
            }
            let Some(parameter_type) = &pattern.parameter_types[parameter_ordinal] else {
                continue;
            };
            if !parameter_type.flexible || evidenced_terms.contains(&parameter_type.term) {
                continue;
            }
            if source.checked_type().contains_error() {
                self.close_unselected_candidate(candidate);
                return InferredGenericPreparation::Poisoned;
            }
            if let Some((_, previous_source, _)) = default_groups
                .iter()
                .find(|(term, _, _)| *term == parameter_type.term)
            {
                if *previous_source != source.checked_type() {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::ContradictoryRequirements,
                    );
                }
                continue;
            }
            default_groups.push((parameter_type.term, source.checked_type(), argument_ordinal));
        }
        for (term, source_type, argument_ordinal) in default_groups {
            let source = candidate
                .import_type_value(&self.types, source_type)
                .expect("a synthesized argument type belongs to this semantic program");
            match candidate
                .enforce_type_convertibility(
                    &self.types,
                    source,
                    term,
                    InferenceOrigin::candidate(Some(arguments[argument_ordinal].span())),
                )
                .expect("candidate argument constraints preserve solver ownership")
            {
                CandidateConstraintOutcome::Accepted => {
                    if !evidenced_terms.contains(&term) {
                        evidenced_terms.push(term);
                    }
                }
                CandidateConstraintOutcome::Refuted => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::ContradictoryRequirements,
                    );
                }
                CandidateConstraintOutcome::Indeterminate => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Indeterminate;
                }
                CandidateConstraintOutcome::Poisoned => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Poisoned;
                }
            }
        }

        let (world, inferred_arguments) = match candidate
            .solve_local_scope(&self.types, &inferred_terms)
            .expect("candidate-local closure preserves solver structure")
        {
            CandidateLocalInferenceClosure::Solved {
                world,
                inferred_arguments,
            } => (world, inferred_arguments),
            CandidateLocalInferenceClosure::Unsolved { argument_indexes } => {
                let parameters = argument_indexes
                    .iter()
                    .map(|index| {
                        generic_signature.parameters()[inferred_parameter_start + *index]
                            .declaration()
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                return InferredGenericPreparation::Refuted(
                    CandidateRejectionReason::CouldNotInferGenericArguments { parameters },
                );
            }
            CandidateLocalInferenceClosure::Refuted => {
                return InferredGenericPreparation::Refuted(
                    CandidateRejectionReason::ContradictoryRequirements,
                );
            }
            CandidateLocalInferenceClosure::Poisoned => {
                return InferredGenericPreparation::Poisoned;
            }
        };

        // `solve_local_scope` zonks only through an already validated child
        // transaction. These terms are therefore ground with respect to the
        // candidate even when one is a rigid parameter from an enclosing
        // generic declaration.
        let generic_specialization =
            match super::specialization::prepare_source_generic_specialization_with_signature(
                self.specialization_context(),
                declaration,
                generic_signature,
                written_arguments.iter().copied().chain(
                    inferred_arguments
                        .iter()
                        .copied()
                        .map(SpecializationArgument::CompileTime)
                        .map(SourceSpecializationArgument::Resolved),
                ),
            ) {
                Ok(specialization) => specialization,
                Err(error) if error.is_poisoned() => return InferredGenericPreparation::Poisoned,
                Err(error) => {
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::GenericSpecialization {
                            error: Box::new(error),
                            argument_span: None,
                        },
                    );
                }
            };
        let specialization = match generic_specialization
            .instantiate_callable(self.specialization_context(), callable_signature)
        {
            Ok(specialization) => specialization,
            Err(CallableSpecializationInstantiationError::Refuted(error)) => {
                return InferredGenericPreparation::Refuted(
                    CandidateRejectionReason::GenericSpecialization {
                        error,
                        argument_span: None,
                    },
                );
            }
            Err(CallableSpecializationInstantiationError::Capability(_)) => {
                return InferredGenericPreparation::Indeterminate;
            }
            Err(error @ CallableSpecializationInstantiationError::Invariant { .. }) => {
                panic!(
                    "inferred overload candidate instantiation violated checked structural knowledge: {error}"
                )
            }
        };

        InferredGenericPreparation::Ready {
            world: Box::new(GroundCandidateInferenceWorld::solved(world)),
            specialization,
        }
    }

    /// Closes a candidate scope whose policy outcome is already known.
    ///
    /// The resulting transaction or solver classification is deliberately
    /// discarded: generic specialization or another candidate-local policy
    /// result has already made this declaration non-selectable. Closing still
    /// exercises the same scope-lifecycle checks as a viable candidate, while
    /// leaving the parent root untouched.
    ///
    fn close_unselected_candidate(&self, candidate: CandidateInferenceWorld) {
        let _ = candidate
            .finish(&self.types)
            .expect("an unselected candidate scope closes without parent mutation");
    }

    /// Closes an already-ground candidate without publishing its transaction.
    ///
    fn close_unselected_ground_candidate(&self, candidate: GroundCandidateInferenceWorld) {
        let _ = candidate
            .finish(&self.types)
            .expect("an unselected ground candidate closes without parent mutation");
    }

    /// Commits one selected world and materializes parameter-ordered HIR.
    ///
    /// Coercions are applied in written evaluation order before expressions are
    /// deposited at their matched canonical parameter ordinals. Labels remain
    /// source-level viability evidence and do not enter the HIR call payload.
    ///
    fn materialize_selected_candidate(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: SelectedCallSource,
        arguments: PrecheckedCallArguments,
        mut selected: PreparedCandidate,
    ) -> HIRExpression {
        self.solver
            .commit_candidate_world(&self.types, inference_root, &mut selected.transaction)
            .expect("the selected candidate still targets the unchanged statement root");
        self.materialize_prepared_call(inference_root, source, arguments, selected.plan)
    }

    /// Materializes a nested call whose solver effects already belong to its outer winner.
    pub(super) fn materialize_prepared_nested_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call: DeferredCall,
        selected: PreparedCallPlan,
    ) -> HIRExpression {
        let DeferredCall {
            span,
            callee,
            call_site,
            authorization,
            explicit_generic_arguments: _,
            arguments,
            visibility: _,
            available_requirements: _,
        } = call;
        self.materialize_prepared_call(
            inference_root,
            SelectedCallSource {
                span,
                callee,
                call_site,
                authorization,
            },
            arguments,
            selected,
        )
    }

    /// Materializes one transaction-free selected-call recipe.
    ///
    /// Top-level selection invokes this after committing to the statement
    /// root. Nested selection invokes it only after the outermost composite
    /// transaction has committed. Both paths therefore publish specializations,
    /// conversion witnesses, and HIR exactly once and in source order.
    fn materialize_prepared_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: SelectedCallSource,
        arguments: PrecheckedCallArguments,
        selected: PreparedCallPlan,
    ) -> HIRExpression {
        let SelectedCallSource {
            span,
            callee,
            call_site,
            authorization,
        } = source;
        let PreparedCallPlan {
            source_declaration,
            callee: selected_callee,
            signature,
            argument_match,
            argument_plans,
            result_plan,
            evidence: _,
        } = selected;
        let (selected_declaration, selected_signature, evidence_arguments) = match selected_callee {
            PreparedCallee::Ordinary(declaration) => {
                let signature = signature
                    .materialize(
                        &self.type_presentation,
                        &mut self.types,
                        &mut self.declarations,
                        &mut self.compile_time_terms,
                    )
                    .expect("an ordinary callable signature is already durable");
                (declaration, signature, Vec::new())
            }
            PreparedCallee::Generic {
                specialization,
                evidence,
            } => {
                let generic = specialization.generic();
                let inner_content = specialization.inner_content();
                let prepared_signature = specialization.callable_signature().clone();
                assert_eq!(
                    generic, source_declaration,
                    "the prepared generic plan retains the source declaration used for ranking",
                );
                assert_eq!(
                    prepared_signature, signature,
                    "candidate ranking uses the signature sealed into its specialization plan",
                );
                let mut evidence_arguments = Vec::with_capacity(evidence.len());
                for argument in evidence.into_vec() {
                    evidence_arguments.push(match argument {
                        PreparedConformanceArgument::Abstract(requirement) => {
                            ConformanceEvidence::Abstract(requirement)
                        }
                        PreparedConformanceArgument::Concrete(witness) => {
                            ConformanceEvidence::Concrete(
                                self.commit_prepared_ground_conformance(*witness),
                            )
                        }
                    });
                }
                let specialization = specialization
                    .with_evidence(
                        self.specialization_context(),
                        evidence_arguments.clone().into_boxed_slice(),
                    )
                    .expect("selected conformance evidence proves the prepared requirements");
                let (declaration, materialized_signature) = specialization
                    .commit(
                        &self.type_presentation,
                        &mut self.types,
                        &mut self.declarations,
                        &mut self.compile_time_terms,
                    )
                    .expect("a selected sealed specialization plan remains committable");
                let durable_frame = self
                    .declarations
                    .substitution_environment(declaration.substitutions())
                    .expect("a committed generic callee retains its substitution frame");
                assert_eq!(
                    durable_frame.evidence(),
                    evidence_arguments,
                    "checked-call evidence must equal the selected specialization frame",
                );
                assert_eq!(
                    declaration.content(),
                    inner_content,
                    "committing a generic plan selects its prepared inner content",
                );
                let durable_signature =
                    self.query_callable_signature(Some(inference_root), declaration);
                assert_eq!(
                    durable_signature, materialized_signature,
                    "the durable specialized fact agrees with selected type materialization",
                );

                (declaration, durable_signature, evidence_arguments)
            }
        };
        let (written_arguments, arguments) = arguments.into_parts();
        let parameter_ordinals = argument_match.parameter_ordinals().to_vec();
        let mut positional_arguments = (0..selected_signature.parameters().len())
            .map(|_| None)
            .collect::<Vec<Option<HIRCallArgument>>>();
        let mut active_inout_arguments = Vec::<ActiveInoutArgument>::new();
        for (((written, argument), plan), parameter_ordinal) in written_arguments
            .arguments()
            .iter()
            .zip(arguments.into_vec())
            .zip(argument_plans.into_vec())
            .zip(parameter_ordinals)
        {
            let checked = match plan {
                PreparedCallArgument::Value(plan) => {
                    let draft = self.apply_prepared_coercion_at_endpoint(
                        inference_root,
                        argument,
                        *plan,
                        Some(selected_signature.parameters()[parameter_ordinal].checked_type()),
                    );
                    let checked = draft.into_subexpression(self, inference_root);
                    let Some(argument) = self.accept_value_call_argument(
                        inference_root,
                        checked,
                        &active_inout_arguments,
                    ) else {
                        return HIRExpression::Error(HIRErrorExpression::new(
                            span,
                            selected_signature.return_type(),
                        ));
                    };
                    argument
                }
                PreparedCallArgument::Inout => {
                    let PrecheckedExpression::Place(place) = argument else {
                        unreachable!("selected inout applicability retains an exact place")
                    };
                    let marker_span = written
                        .passing_mode_span()
                        .expect("selected inout applicability retains its marker");
                    let Some(argument) = self.accept_inout_call_argument(
                        inference_root,
                        written.span(),
                        marker_span,
                        place,
                        selected_signature.parameters()[parameter_ordinal].checked_type(),
                        &mut active_inout_arguments,
                    ) else {
                        return HIRExpression::Error(HIRErrorExpression::new(
                            span,
                            selected_signature.return_type(),
                        ));
                    };
                    argument
                }
            };
            assert!(
                positional_arguments[parameter_ordinal]
                    .replace(checked)
                    .is_none(),
                "candidate matching assigns each parameter ordinal at most once",
            );
        }
        let arguments = positional_arguments
            .into_iter()
            .map(|argument| {
                argument.expect("an all-required successful match supplies every parameter")
            })
            .collect();

        let call = self.specialize_checked_string_operation_call(
            inference_root,
            HIRCallExpression {
                span,
                call_site: call_site.materialize(&callee),
                authorization,
                callee: selected_declaration,
                arguments,
                evidence_arguments,
                checked_type: selected_signature.return_type(),
            },
        );
        let Some(result_plan) = result_plan else {
            return call;
        };
        self.apply_prepared_coercion(
            inference_root,
            PrecheckedExpression::Checked(call),
            result_plan,
        )
        .into_subexpression(self, inference_root)
    }

    fn overload_argument_description(
        &self,
        argument: &PrecheckedExpression,
        effective_source: Option<CheckedTypeTerm>,
    ) -> String {
        if argument.value_source_type().is_none() {
            if let Some(source) = effective_source {
                return format_diagnostic_display(&self.types.display(source));
            }
        }
        match argument {
            PrecheckedExpression::Checked(expression) => {
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            }
            PrecheckedExpression::Place(place) => {
                format_diagnostic_display(&self.types.display(place.stored_type()))
            }
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Integer {
                ..
            }) => "integer literal".to_owned(),
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::String {
                ..
            }) => "string literal".to_owned(),
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Array {
                elements,
                ..
            }) => format!("{}-element array literal", elements.len()),
            PrecheckedExpression::Deferred(
                super::elaboration::DeferredExpression::RepeatedArray { .. },
            ) => "repeated Array construction".to_owned(),
            PrecheckedExpression::Deferred(
                super::elaboration::DeferredExpression::OverloadSet(overloads),
            ) => format!("overload set `{}`", overloads.name()),
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Call(_)) => {
                "deferred call".to_owned()
            }
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Tuple {
                elements,
                ..
            }) => {
                format!("{}-element tuple", elements.len())
            }
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Match(
                expression,
            )) => format!("{}-arm match expression", expression.arms().len()),
        }
    }

    /// Publishes one receipt only after the outermost call has terminally failed.
    ///
    /// Receipt rendering deliberately reuses the ordinary call diagnostics.
    /// The speculative path stores semantic facts rather than presentation
    /// objects, so later wording improvements remain shared by direct and
    /// recursively recovered failures.
    fn emit_prepared_call_failure(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        failure: &PreparedCallFailure,
    ) {
        let callee = DeferredOverloadSet::new(
            failure.source.name.clone(),
            failure.source.callee_span,
            Box::<[DeclRef]>::default(),
        );
        match &failure.kind {
            PreparedCallFailureKind::Ambiguous { candidates } => {
                let diagnostic = self.ambiguous_overload_diagnostic(
                    failure.source.call_span,
                    &failure.source.name,
                    candidates
                        .iter()
                        .map(|candidate| (candidate.declaration, &candidate.evidence)),
                );
                self.emit_inference_diagnostic(inference_root, diagnostic);
            }
            PreparedCallFailureKind::Indeterminate {
                has_unexplained,
                reasons,
            } => {
                let prepared = PreparedCandidateSet {
                    has_indeterminate: true,
                    has_unexplained_indeterminate: *has_unexplained,
                    indeterminacies: reasons.to_vec(),
                    ..PreparedCandidateSet::default()
                };
                self.diagnose_indeterminate_overload(inference_root, &callee, &prepared);
            }
            PreparedCallFailureKind::NoApplicable {
                expected_result,
                rejections,
            } => self.diagnose_no_applicable_overload(
                inference_root,
                failure.source.call_span,
                &callee,
                *expected_result,
                rejections,
            ),
        }
    }

    fn diagnose_no_applicable_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        expected_result: Option<super::CheckedTypeTerm>,
        rejected: &[CandidateRejection],
    ) {
        let rejected_on_result = rejected.iter().any(|rejection| {
            matches!(&rejection.reason, CandidateRejectionReason::Result { .. })
                || matches!(
                    &rejection.reason,
                    CandidateRejectionReason::AmbiguousUserConversion(ambiguity)
                        if ambiguity.site == ConversionSite::Result
                )
                || matches!(
                    &rejection.reason,
                    CandidateRejectionReason::MissingDirectUserConversion(conversion)
                        if conversion.site == ConversionSite::Result
                )
                || matches!(
                    &rejection.reason,
                    CandidateRejectionReason::RecursiveUserConversion(conversion)
                        if conversion.site == ConversionSite::Result
                )
        });
        let (message, primary) = if let (Some(expected_result), true) =
            (expected_result, rejected_on_result)
        {
            let expected = format_diagnostic_display(&self.types.display(expected_result));
            (
                format!("no overload of `{}` accepts this call", callee.name()),
                format!("no declaration matches the arguments and expected result `{expected}`"),
            )
        } else {
            (
                format!("no overload of `{}` accepts these arguments", callee.name()),
                "call has no applicable declaration".to_owned(),
            )
        };
        let mut diagnostic = Diagnostic::new(Severity::Error, message, Label::new(span, primary));
        for rejection in rejected {
            if let Some(label_span) = self.declaration_name_span(rejection.declaration) {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    label_span,
                    self.candidate_rejection_message(&rejection.reason),
                ));
            }
            if let Some((label_span, message)) =
                self.candidate_rejection_source_label(&rejection.reason)
            {
                diagnostic = diagnostic.with_secondary_label(Label::new(label_span, message));
            }
            if let CandidateRejectionReason::AmbiguousUserConversion(ambiguity) = &rejection.reason
            {
                diagnostic = self.add_ambiguous_conversion_provider_labels(
                    diagnostic,
                    &ambiguity.implementations,
                );
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Reports the exact failed relation when one call candidate had multiple proofs.
    ///
    /// Candidate preparation is diagnostic-free, but ambiguity is not a
    /// negative convertibility answer. When this is the sole rejection, the
    /// call boundary therefore restores the same proposition and provider
    /// evidence that a direct coercion would have diagnosed.
    fn diagnose_ambiguous_candidate_conversion(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        reason: &CandidateRejectionReason,
    ) {
        let CandidateRejectionReason::AmbiguousUserConversion(ambiguity) = reason else {
            unreachable!("this diagnostic requires ambiguous conversion evidence")
        };
        let source_display = format_diagnostic_display(&self.types.display(ambiguity.source));
        let destination_display =
            format_diagnostic_display(&self.types.display(ambiguity.destination));
        let diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "implicit conversion from `{source_display}` to `{destination_display}` is ambiguous"
            ),
            Label::new(
                ambiguity.span,
                format!(
                    "more than one visible conformance proves `{source_display}: ImplicitlyConvertibleTo<{destination_display}>`"
                ),
            ),
        );
        let diagnostic =
            self.add_ambiguous_conversion_provider_labels(diagnostic, &ambiguity.implementations);
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn add_ambiguous_conversion_provider_labels(
        &self,
        mut diagnostic: Diagnostic,
        implementations: &[DeclRef],
    ) -> Diagnostic {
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

        diagnostic
    }

    fn diagnose_uninferred_generic_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        parameters: &[DeclRef],
        arguments: &[PrecheckedExpression],
    ) {
        let hidden_parameters = parameters
            .iter()
            .filter_map(|parameter| self.argument_position_some_origin(*parameter))
            .collect::<Vec<_>>();
        if !hidden_parameters.is_empty() {
            self.diagnose_uninferred_call_with_hidden_parameters(
                inference_root,
                span,
                callee,
                parameters,
                arguments,
                &hidden_parameters,
            );
            return;
        }

        let names = parameters
            .iter()
            .map(|parameter| self.declaration_name(*parameter))
            .collect::<Vec<_>>();
        let rendered_names = names.join(", ");
        let singular = parameters.len() == 1;
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            if singular {
                format!(
                    "cannot infer generic argument `{rendered_names}` for `{}`",
                    callee.name()
                )
            } else {
                format!(
                    "cannot infer generic arguments `{rendered_names}` for `{}`",
                    callee.name()
                )
            },
            Label::new(
                span,
                format!("this call provides no evidence that determines `{rendered_names}`"),
            ),
        )
        .with_note(format!(
            "supply an explicit generic argument with `{}<...>(...)` when inference has no structural evidence",
            callee.name()
        ));
        for (parameter, name) in parameters.iter().zip(names) {
            if let Some(span) = self.declaration_name_span(*parameter) {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    span,
                    format!("generic parameter `{name}` declared here"),
                ));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Diagnoses inference failure without exposing synthesized telescope slots.
    ///
    /// A parameter-position `some` binder has no source name and cannot be
    /// supplied by explicit generic syntax. Its useful source identity is the
    /// corresponding runtime argument position. Mixed failures may also retain
    /// written parameters, but advice must preserve the boundary between that
    /// explicit prefix and the inference-only hidden suffix.
    fn diagnose_uninferred_call_with_hidden_parameters(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        parameters: &[DeclRef],
        arguments: &[PrecheckedExpression],
        hidden_parameters: &[(usize, Option<Span>)],
    ) {
        let written_parameters = parameters
            .iter()
            .copied()
            .filter(|parameter| self.argument_position_some_origin(*parameter).is_none())
            .collect::<Vec<_>>();
        let hidden_are_the_only_unknowns = written_parameters.is_empty();
        let hidden_noun = if hidden_parameters.len() == 1 {
            "type"
        } else {
            "types"
        };
        let message = if hidden_are_the_only_unknowns {
            format!(
                "cannot infer the hidden argument {hidden_noun} for `{}`",
                callee.name()
            )
        } else {
            format!("cannot infer all generic arguments for `{}`", callee.name())
        };
        let primary = if hidden_are_the_only_unknowns {
            format!(
                "this call provides no known {hidden_noun} for its `some` parameter{}",
                if hidden_parameters.len() == 1 {
                    ""
                } else {
                    "s"
                },
            )
        } else {
            "this call leaves both written and hidden generic parameters undetermined".to_owned()
        };
        let mut diagnostic = Diagnostic::new(Severity::Error, message, Label::new(span, primary))
            .with_note(
                "hidden `some` arguments are inferred from their corresponding call arguments and cannot be supplied explicitly",
            );

        for (parameter_ordinal, declaration_span) in hidden_parameters {
            if let Some(argument) = arguments.get(*parameter_ordinal) {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    argument.span(),
                    format!(
                        "argument {} needs an independently known type",
                        parameter_ordinal + 1
                    ),
                ));
            }
            if let Some(declaration_span) = declaration_span {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    *declaration_span,
                    "this `some` annotation introduced the hidden type",
                ));
            }
        }

        if !written_parameters.is_empty() {
            let names = written_parameters
                .iter()
                .map(|parameter| self.declaration_name(*parameter))
                .collect::<Vec<_>>();
            diagnostic = diagnostic.with_note(format!(
                "explicit generic syntax may supply only the written parameter{} `{}`",
                if names.len() == 1 { "" } else { "s" },
                names.join(", "),
            ));
            for (parameter, name) in written_parameters.iter().zip(names) {
                if let Some(parameter_span) = self.declaration_name_span(*parameter) {
                    diagnostic = diagnostic.with_secondary_label(Label::new(
                        parameter_span,
                        format!("written generic parameter `{name}` declared here"),
                    ));
                }
            }
        }

        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn argument_position_some_origin(&self, parameter: DeclRef) -> Option<(usize, Option<Span>)> {
        let binding = self.declarations.binding_for_reference(parameter)?;
        let DeclOrigin::Synthesized(origin) = binding.origin() else {
            return None;
        };
        let SynthesizedDeclRole::ArgumentPositionSomeTypeParameter { parameter_ordinal } =
            origin.role()
        else {
            return None;
        };

        Some((parameter_ordinal, origin.diagnostic_anchor()))
    }

    /// Restores source-precise diagnostics when an explicit application names
    /// one generic declaration.
    ///
    /// A singleton still travels through candidate preparation so constrained
    /// and unconstrained calls share transactional semantics. There is no
    /// competing declaration to summarize, however, so replacing the exact
    /// telescope failure with a generic "no overload" message would discard
    /// useful source and parameter evidence.
    fn diagnose_unique_generic_specialization_error(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee: &DeferredOverloadSet,
        explicit: &DeferredExplicitGenericArguments,
        error: &GenericSpecializationError,
    ) {
        let diagnostic = match error {
            GenericSpecializationError::WrongArgumentCount {
                expected, actual, ..
            } => {
                let expected_noun = if *expected == 1 {
                    "argument"
                } else {
                    "arguments"
                };
                let actual_verb = if *actual == 1 { "was" } else { "were" };
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic `{}` expects {expected} {expected_noun}, but {actual} {actual_verb} provided",
                        callee.name()
                    ),
                    Label::new(
                        explicit.argument_clause_span(),
                        "generic application has the wrong number of arguments",
                    ),
                )
            }
            GenericSpecializationError::RuntimeOnlyArgument { argument_index, .. } => {
                let label = explicit
                    .identifier_name(*argument_index)
                    .map(|name| {
                        format!("runtime parameter `{name}` cannot be used as a generic argument")
                    })
                    .unwrap_or_else(|| "this expression requires runtime evaluation".to_owned());
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic argument {} to `{}` is not available at compile time",
                        argument_index + 1,
                        callee.name()
                    ),
                    Label::new(
                        explicit
                            .argument_span(*argument_index)
                            .expect("runtime-only failures identify an argument"),
                        label,
                    ),
                )
            }
            GenericSpecializationError::ArgumentNormalization {
                argument_index,
                source: super::CompileTimeNormalizationError::IntegerOverflow { .. },
                ..
            } => Diagnostic::new(
                Severity::Error,
                format!(
                    "compile-time evaluation of generic argument {} to `{}` overflowed `Int32`",
                    argument_index + 1,
                    callee.name()
                ),
                Label::new(
                    explicit
                        .argument_span(*argument_index)
                        .expect("overflow failures identify an argument"),
                    "this addition is outside the range of `Int32`",
                ),
            ),
            GenericSpecializationError::ContextualIntegerTypeMismatch {
                argument_index, ..
            } => Diagnostic::new(
                Severity::Error,
                format!(
                    "integer generic argument {} to `{}` requires an `Int` or `Int32` parameter",
                    argument_index + 1,
                    callee.name(),
                ),
                Label::new(
                    explicit
                        .argument_span(*argument_index)
                        .expect("contextual integer mismatches identify an argument"),
                    "this integer cannot satisfy the candidate's parameter type",
                ),
            ),
            GenericSpecializationError::ContextualIntegerOutOfRange {
                argument_index,
                expected_type,
                ..
            } => {
                let expected = if *expected_type == self.types.int().type_id() {
                    "Int"
                } else {
                    debug_assert_eq!(*expected_type, self.types.int32().type_id());
                    "Int32"
                };
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "integer generic argument {} to `{}` is outside the `{expected}` range",
                        argument_index + 1,
                        callee.name(),
                    ),
                    Label::new(
                        explicit
                            .argument_span(*argument_index)
                            .expect("out-of-range integers identify an argument"),
                        format!("this integer cannot be represented as `{expected}`"),
                    ),
                )
            }
            GenericSpecializationError::ContextualIntegerLayoutUnavailable {
                argument_index, ..
            } => Diagnostic::new(
                Severity::Error,
                "the selected target has no audited Lace `Int` layout",
                Label::new(
                    explicit
                        .argument_span(*argument_index)
                        .expect("unavailable integer layouts identify an argument"),
                    format!(
                        "integer generic argument {} to `{}` requires target language-layout evidence",
                        argument_index + 1,
                        callee.name(),
                    ),
                ),
            ),
            GenericSpecializationError::ArgumentTypeMismatch {
                parameter,
                argument_index,
                expected,
                actual,
                ..
            } => {
                let parameter_name = self.declaration_name(*parameter);
                let expected = self.display_normalized_type(expected);
                let actual = self.display_normalized_type(actual);
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic argument {} to `{}` has type `{actual}`, but `{parameter_name}` expects `{expected}`",
                        argument_index + 1,
                        callee.name()
                    ),
                    Label::new(
                        explicit
                            .argument_span(*argument_index)
                            .expect("type mismatches identify an argument"),
                        format!(
                            "this argument does not satisfy `{parameter_name}: {expected}`"
                        ),
                    ),
                )
            }
            GenericSpecializationError::NegativeCallableArrayCount {
                argument_index,
                ..
            } => Diagnostic::new(
                Severity::Error,
                "fixed-array element count must be non-negative",
                Label::new(
                    explicit
                        .argument_span(*argument_index)
                        .expect("negative array counts identify a generic argument"),
                    format!(
                        "generic argument {} makes an array count negative",
                        argument_index + 1,
                    ),
                ),
            ),
            GenericSpecializationError::CallableArrayElementIsNotDataType {
                argument_index,
                ..
            } => Diagnostic::new(
                Severity::Error,
                "fixed-array element must be a data type",
                Label::new(
                    explicit
                        .argument_span(*argument_index)
                        .expect("invalid array elements identify a generic argument"),
                    format!(
                        "generic argument {} is not valid array element data",
                        argument_index + 1,
                    ),
                ),
            ),
            _ => Diagnostic::new(
                Severity::Error,
                format!("could not specialize generic `{}`", callee.name()),
                Label::new(explicit.application_span(), error.to_string()),
            ),
        };
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Diagnoses an exact mismatch between source authorization and effects.
    ///
    /// The supplied candidates have already survived the complete transactional
    /// applicability pipeline, including generic inference and the expected
    /// result conversion. This routine therefore cannot hide a label or type
    /// error: it is reached only when the opposite effects class contains a
    /// call that would otherwise be valid.
    fn diagnose_call_authorization_mismatch(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee: &DeferredOverloadSet,
        authorization: &HIRCallAuthorization,
        viable: &[PreparedCandidate],
    ) {
        let (mut diagnostic, candidate_description) = match authorization {
            HIRCallAuthorization::Unmarked => (
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "call to unsafe function `{}` requires an `unsafe` marker",
                        callee.name()
                    ),
                    Label::new(callee.span(), "only unsafe declarations are applicable"),
                )
                .with_note("write `unsafe` immediately before the callee"),
                "applicable unsafe candidate declared here",
            ),
            HIRCallAuthorization::ExplicitUnsafe { marker_span } => (
                Diagnostic::new(
                    Severity::Error,
                    format!("redundant `unsafe` marker on call to `{}`", callee.name()),
                    Label::new(
                        *marker_span,
                        "this marker does not authorize an unsafe operation",
                    ),
                ),
                "applicable safe candidate declared here",
            ),
        };
        for candidate in viable {
            if let Some(declaration_span) = self.declaration_name_span(candidate.source_declaration)
            {
                diagnostic = diagnostic
                    .with_secondary_label(Label::new(declaration_span, candidate_description));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn diagnose_ambiguous_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        viable: &[PreparedCandidate],
    ) {
        let diagnostic = self.ambiguous_overload_diagnostic(
            span,
            callee.name(),
            viable
                .iter()
                .map(|candidate| (candidate.source_declaration, &candidate.evidence)),
        );
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Builds the shared ambiguity presentation from solver-free evidence.
    fn ambiguous_overload_diagnostic<'e>(
        &self,
        span: Span,
        callee_name: &str,
        candidates: impl IntoIterator<Item = (DeclRef, &'e CandidateEvidence)>,
    ) -> Diagnostic {
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!("call to `{callee_name}` is ambiguous"),
            Label::new(span, "more than one declaration accepts these arguments"),
        )
        .with_note("no candidate is better on every available conversion criterion");
        for (ordinal, (declaration, evidence)) in candidates.into_iter().enumerate() {
            if let Some(label_span) = self.declaration_name_span(declaration) {
                diagnostic = diagnostic
                    .with_secondary_label(Label::new(label_span, "viable candidate declared here"));
            }
            diagnostic = diagnostic.with_note(format!(
                "candidate {} evidence: {}",
                ordinal + 1,
                evidence.description()
            ));
        }
        diagnostic
    }

    fn diagnose_indeterminate_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee: &DeferredOverloadSet,
        prepared: &PreparedCandidateSet,
    ) {
        if !prepared.has_unexplained_indeterminate {
            if let [indeterminacy] = prepared.indeterminacies.as_slice() {
                match &indeterminacy.reason {
                    CandidateIndeterminacyReason::SymbolicArrayCount {
                        ordinal,
                        argument_span,
                        actual,
                    } => {
                        let mut diagnostic = Diagnostic::new(
                            Severity::Error,
                            "array literal count cannot be proven equal to this symbolic Array count",
                            Label::new(
                                *argument_span,
                                format!(
                                    "argument {} has {actual} elements, but the specialized count remains generic",
                                    *ordinal + 1,
                                ),
                            ),
                        )
                        .with_note(
                            "a future compile-time proof may establish this equality; the current checker requires a concrete expected count",
                        );
                        if let Some(span) = self.declaration_name_span(indeterminacy.declaration) {
                            diagnostic = diagnostic.with_secondary_label(Label::new(
                                span,
                                "this candidate retains the symbolic Array parameter",
                            ));
                        }
                        self.emit_inference_diagnostic(inference_root, diagnostic);
                        return;
                    }
                    CandidateIndeterminacyReason::GenericSpecializationCapability {
                        application_span,
                        error,
                    } => {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                format!("could not specialize generic `{}`", callee.name()),
                                Label::new(*application_span, error.to_string()),
                            ),
                        );
                        return;
                    }
                    CandidateIndeterminacyReason::PreparedArgumentEndpoint {
                        ordinal,
                        argument_span,
                        detail,
                    } => {
                        let mut diagnostic = Diagnostic::new(
                            Severity::Error,
                            format!(
                                "cannot check argument {} against this specialized pending shape",
                                *ordinal + 1,
                            ),
                            Label::new(*argument_span, *detail),
                        );
                        if let Some(span) = self.declaration_name_span(indeterminacy.declaration) {
                            diagnostic = diagnostic.with_secondary_label(Label::new(
                                span,
                                "this candidate requires the unsupported pending endpoint",
                            ));
                        }
                        self.emit_inference_diagnostic(inference_root, diagnostic);
                        return;
                    }
                    CandidateIndeterminacyReason::PreparedResultEndpoint { call_span } => {
                        let mut diagnostic = Diagnostic::new(
                            Severity::Error,
                            "cannot check this specialized pending result type",
                            Label::new(
                                *call_span,
                                "result conversion requires canonical type identity that selection has not published",
                            ),
                        );
                        if let Some(span) = self.declaration_name_span(indeterminacy.declaration) {
                            diagnostic = diagnostic.with_secondary_label(Label::new(
                                span,
                                "this candidate produces the pending result shape",
                            ));
                        }
                        self.emit_inference_diagnostic(inference_root, diagnostic);
                        return;
                    }
                    CandidateIndeterminacyReason::NestedCall(_) => {}
                }
            }
        }
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!(
                    "overload resolution for `{}` needs more argument information",
                    callee.name()
                ),
                Label::new(
                    callee.span(),
                    "at least one candidate remains indeterminate",
                ),
            ),
        );
    }

    fn declaration_name_span(&self, declaration: DeclRef) -> Option<Span> {
        self.declarations
            .binding_for_reference(declaration)
            .and_then(|binding| binding.name().written_span())
    }

    fn declaration_name(&self, declaration: DeclRef) -> String {
        self.declarations
            .binding_for_reference(declaration)
            .map(|binding| {
                binding
                    .name()
                    .text()
                    .unwrap_or("<anonymous declaration>")
                    .to_owned()
            })
            .unwrap_or_else(|| "<unknown>".to_owned())
    }

    fn protocol_constructor_name(&self, constructor: ProtocolConstructorID) -> String {
        self.protocols
            .constructor(constructor)
            .map(|constructor| self.declaration_name(constructor.declaration()))
            .unwrap_or_else(|| "<unknown interface>".to_owned())
    }

    /// Diagnoses the pure matching phase after every callable candidate failed.
    ///
    /// A singleton retains the focused direct-call contract. Multiple failures
    /// collapse into one call-wide overload diagnostic whose declaration labels
    /// explain the independently rejected candidate vectors in inventory order.
    /// No candidate-local diagnostic has been emitted at this point.
    ///
    fn diagnose_candidate_argument_mismatches(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call_span: Span,
        callee: &DeferredOverloadSet,
        provided_count: usize,
        mismatches: &[CandidateArgumentMismatch],
    ) {
        if let [mismatch] = mismatches {
            match mismatch.failure.as_ref() {
                ArgumentMatchFailure::TooFewArguments { .. }
                | ArgumentMatchFailure::TooManyArguments { .. } => {
                    self.diagnose_unique_deferred_argument_count(
                        inference_root,
                        call_span,
                        callee,
                        provided_count,
                        mismatch,
                    );
                }
                ArgumentMatchFailure::MissingLabel { .. }
                | ArgumentMatchFailure::UnexpectedLabel { .. }
                | ArgumentMatchFailure::OutOfOrderLabel { .. }
                | ArgumentMatchFailure::MissingInoutMarker { .. }
                | ArgumentMatchFailure::UnexpectedInoutMarker { .. } => {
                    self.diagnose_unique_deferred_argument_label_mismatch(
                        inference_root,
                        mismatch.failure.as_ref(),
                    );
                }
            }
            return;
        }

        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!("no overload of `{}` accepts these arguments", callee.name()),
            Label::new(call_span, "call has no applicable declaration"),
        );
        for mismatch in mismatches {
            if let Some(declaration_span) = self.declaration_name_span(mismatch.declaration) {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    declaration_span,
                    Self::candidate_argument_mismatch_message(mismatch, provided_count),
                ));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Restores the ordinary direct-call arity diagnostic for one candidate.
    ///
    fn diagnose_unique_deferred_argument_count(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call_span: Span,
        callee: &DeferredOverloadSet,
        provided_count: usize,
        mismatch: &CandidateArgumentMismatch,
    ) {
        let expected_count = mismatch.parameter_count;
        let expected_noun = if expected_count == 1 {
            "argument"
        } else {
            "arguments"
        };
        let provided_verb = if provided_count == 1 { "was" } else { "were" };
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "function `{}` expects {expected_count} {expected_noun}, but {provided_count} {provided_verb} provided",
                callee.name(),
            ),
            Label::new(call_span, "call has the wrong number of arguments"),
        );
        if let Some(declaration_span) = self.declaration_name_span(mismatch.declaration) {
            diagnostic = diagnostic
                .with_secondary_label(Label::new(declaration_span, "function declared here"));
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Explains one candidate's first greedy matching failure.
    ///
    fn candidate_argument_mismatch_message(
        mismatch: &CandidateArgumentMismatch,
        provided_count: usize,
    ) -> String {
        match mismatch.failure.as_ref() {
            ArgumentMatchFailure::TooFewArguments { .. }
            | ArgumentMatchFailure::TooManyArguments { .. } => {
                let expected_noun = if mismatch.parameter_count == 1 {
                    "argument"
                } else {
                    "arguments"
                };
                let provided_verb = if provided_count == 1 { "was" } else { "were" };
                format!(
                    "candidate expects {} {expected_noun}, but {provided_count} {provided_verb} provided",
                    mismatch.parameter_count,
                )
            }
            ArgumentMatchFailure::MissingLabel {
                argument_ordinal,
                expected_label,
                ..
            } => format!(
                "candidate argument {} requires label `{expected_label}`, but none was written",
                argument_ordinal + 1,
            ),
            ArgumentMatchFailure::UnexpectedLabel {
                argument_ordinal,
                spelling,
                context,
                ..
            } => match context {
                UnexpectedLabelContext::PositionalParameter => format!(
                    "candidate argument {} is positional, but label `{spelling}` was written",
                    argument_ordinal + 1,
                ),
                UnexpectedLabelContext::RequiredLabel(expected) => format!(
                    "candidate argument {} requires label `{expected}`, but `{spelling}` was written",
                    argument_ordinal + 1,
                ),
                UnexpectedLabelContext::NoRemainingParameter => format!(
                    "candidate has no remaining parameter for argument {} labeled `{spelling}`",
                    argument_ordinal + 1,
                ),
            },
            ArgumentMatchFailure::OutOfOrderLabel {
                argument_ordinal,
                spelling,
                expected_label,
                ..
            } => expected_label.as_ref().map_or_else(
                || {
                    format!(
                        "candidate argument {} uses label `{spelling}` after its parameter position",
                        argument_ordinal + 1,
                    )
                },
                |expected| {
                    format!(
                        "candidate argument {} uses label `{spelling}` before required label `{expected}`",
                        argument_ordinal + 1,
                    )
                },
            ),
            ArgumentMatchFailure::MissingInoutMarker {
                argument_ordinal, ..
            } => format!(
                "candidate argument {} requires an explicit `inout` marker",
                argument_ordinal + 1,
            ),
            ArgumentMatchFailure::UnexpectedInoutMarker {
                argument_ordinal, ..
            } => format!(
                "candidate argument {} is passed by value, but `inout` was written",
                argument_ordinal + 1,
            ),
        }
    }

    /// Emits the focused diagnostic retained by a one-candidate deferred call.
    ///
    /// Candidate matching keeps diagnostics inert because an incompatible
    /// declaration may simply lose an overload set. Once cardinality proves
    /// that a named call had one label contract, its failure uses the same
    /// source-focused categories as the unique nongeneric path.
    ///
    fn diagnose_unique_deferred_argument_label_mismatch(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        failure: &ArgumentMatchFailure,
    ) {
        let diagnostic = super::focused_argument_label_mismatch_diagnostic(failure);
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Describes one rejected candidate without emitting speculative errors.
    ///
    fn candidate_rejection_message(&self, reason: &CandidateRejectionReason) -> String {
        match reason {
            CandidateRejectionReason::Argument {
                ordinal,
                expected,
                source,
            } => format!(
                "argument {} `{source}` is not convertible to `{}`",
                ordinal + 1,
                format_diagnostic_display(&self.types.display(*expected))
            ),
            CandidateRejectionReason::PreparedArgument { ordinal, source } => format!(
                "argument {} `{source}` does not match the specialized structural parameter",
                ordinal + 1,
            ),
            CandidateRejectionReason::InoutRequiresWritablePlace {
                ordinal, read_only, ..
            } => {
                let requirement = if *read_only {
                    "designates read-only storage"
                } else {
                    "does not designate storage"
                };
                format!(
                    "argument {} {requirement}, but `inout` requires a writable place",
                    ordinal + 1,
                )
            }
            CandidateRejectionReason::InoutTypeMismatch {
                ordinal,
                actual,
                expected,
                ..
            } => format!(
                "argument {} stores `{}`, but `inout` requires exact type `{}`",
                ordinal + 1,
                format_diagnostic_display(&self.types.display(*actual)),
                format_diagnostic_display(&self.types.display(*expected)),
            ),
            CandidateRejectionReason::Result { actual, expected } => format!(
                "candidate result `{}` is not convertible to expected `{}`",
                format_diagnostic_display(&self.types.display(*actual)),
                format_diagnostic_display(&self.types.display(*expected))
            ),
            CandidateRejectionReason::AmbiguousUserConversion(ambiguity) => format!(
                "{} conversion from `{}` to `{}` is ambiguous",
                ambiguity.site.description(),
                format_diagnostic_display(&self.types.display(ambiguity.source)),
                format_diagnostic_display(&self.types.display(ambiguity.destination))
            ),
            CandidateRejectionReason::MissingDirectUserConversion(conversion) => format!(
                "{} conversion from `{}` to `{}` requires a direct declaration",
                conversion.site.description(),
                format_diagnostic_display(&self.types.display(conversion.source)),
                format_diagnostic_display(&self.types.display(conversion.destination))
            ),
            CandidateRejectionReason::RecursiveUserConversion(conversion) => format!(
                "{} conversion from `{}` to `{}` recursively depends on its own provider",
                conversion.site.description(),
                format_diagnostic_display(&self.types.display(conversion.source)),
                format_diagnostic_display(&self.types.display(conversion.destination))
            ),
            CandidateRejectionReason::ExplicitGenericArgumentsOnNonGeneric { .. } => {
                "candidate is not generic and cannot accept explicit generic arguments".to_owned()
            }
            CandidateRejectionReason::GenericSpecialization { error, .. } => {
                format!("candidate generic arguments do not apply: {error}")
            }
            CandidateRejectionReason::CouldNotInferGenericArguments { parameters } => {
                let subjects = parameters
                    .iter()
                    .map(|parameter| {
                        if let Some((parameter_ordinal, _)) =
                            self.argument_position_some_origin(*parameter)
                        {
                            format!("hidden type for argument {}", parameter_ordinal + 1)
                        } else {
                            format!("generic argument `{}`", self.declaration_name(*parameter))
                        }
                    })
                    .collect::<Vec<_>>();
                format!("candidate could not infer {}", subjects.join(", "))
            }
            CandidateRejectionReason::GenericInferenceCapability { detail } => {
                format!("candidate generic inference is not available: {detail}")
            }
            CandidateRejectionReason::ContradictoryRequirements => {
                "candidate requirements are contradictory".to_owned()
            }
            CandidateRejectionReason::MissingConformance { constructor } => format!(
                "candidate is missing conformance to `{}`",
                self.protocol_constructor_name(*constructor)
            ),
            CandidateRejectionReason::AmbiguousConformance { constructor } => format!(
                "candidate has ambiguous conformance to `{}`",
                self.protocol_constructor_name(*constructor)
            ),
            CandidateRejectionReason::NestedCall(failure) => format!(
                "candidate argument contains a failed call to `{}`",
                failure.source.name,
            ),
            CandidateRejectionReason::NonCallable => {
                "candidate is not a directly callable function".to_owned()
            }
        }
    }

    fn candidate_rejection_source_label(
        &self,
        reason: &CandidateRejectionReason,
    ) -> Option<(Span, String)> {
        match reason {
            CandidateRejectionReason::InoutRequiresWritablePlace {
                argument_span,
                read_only,
                ..
            } => Some((
                *argument_span,
                if *read_only {
                    "this `inout` argument designates read-only storage".to_owned()
                } else {
                    "this marked expression produces a value rather than designating storage"
                        .to_owned()
                },
            )),
            CandidateRejectionReason::InoutTypeMismatch {
                argument_span,
                actual,
                expected,
                ..
            } => Some((
                *argument_span,
                format!(
                    "this place stores `{}`, not exact `{}`",
                    format_diagnostic_display(&self.types.display(*actual)),
                    format_diagnostic_display(&self.types.display(*expected)),
                ),
            )),
            CandidateRejectionReason::ExplicitGenericArgumentsOnNonGeneric { application_span } => {
                Some((
                    *application_span,
                    "explicit generic arguments require a generic declaration".to_owned(),
                ))
            }
            CandidateRejectionReason::GenericSpecialization {
                error,
                argument_span: Some(argument_span),
            } => {
                let message = match error.as_ref() {
                    GenericSpecializationError::ContextualIntegerTypeMismatch {
                        argument_index,
                        ..
                    }
                    | GenericSpecializationError::ArgumentTypeMismatch { argument_index, .. } => {
                        format!("generic argument {} has the wrong type", argument_index + 1)
                    }
                    _ => error.to_string(),
                };
                Some((*argument_span, message))
            }
            CandidateRejectionReason::Argument { .. }
            | CandidateRejectionReason::PreparedArgument { .. }
            | CandidateRejectionReason::Result { .. }
            | CandidateRejectionReason::AmbiguousUserConversion(_)
            | CandidateRejectionReason::MissingDirectUserConversion(_)
            | CandidateRejectionReason::RecursiveUserConversion(_)
            | CandidateRejectionReason::GenericSpecialization {
                argument_span: None,
                ..
            }
            | CandidateRejectionReason::CouldNotInferGenericArguments { .. }
            | CandidateRejectionReason::GenericInferenceCapability { .. }
            | CandidateRejectionReason::ContradictoryRequirements
            | CandidateRejectionReason::MissingConformance { .. }
            | CandidateRejectionReason::AmbiguousConformance { .. }
            | CandidateRejectionReason::NestedCall(_)
            | CandidateRejectionReason::NonCallable => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::SourceManager;

    #[test]
    fn uninferred_hidden_parameter_is_diagnosed_through_its_call_argument() {
        let source = "interface Marker {}\n\
             func inspect(value: some Marker) -> Int32 { return 0 }\n\
             func caller() -> Int32 { return inspect([]) }\n";
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the overload fixture");
        let module = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            "overload-test.lace",
            source,
        )
        .expect("the overload fixture should parse in the kernel source manager");
        let error = crate::check_module(
            crate::KernelSyntaxInput::new(kernel.module()),
            module.module(),
        )
        .expect_err("a context-free empty array cannot determine the hidden type");
        let diagnostic = error
            .diagnostics()
            .iter()
            .find(|diagnostic| diagnostic.message().contains("hidden argument type"))
            .unwrap_or_else(|| {
                panic!(
                    "the hidden inference failure should be diagnosed directly: {:?}",
                    error.diagnostics()
                )
            });
        let complete_text = std::iter::once(diagnostic.message())
            .chain(std::iter::once(diagnostic.primary().message()))
            .chain(
                diagnostic
                    .secondary_labels()
                    .iter()
                    .map(|label| label.message()),
            )
            .chain(diagnostic.notes().iter().map(|note| note.message()))
            .collect::<Vec<_>>()
            .join(" ");

        assert!(complete_text.contains("argument 1 needs an independently known type"));
        assert!(complete_text.contains("cannot be supplied explicitly"));
        assert!(!complete_text.contains("<anonymous"));
        assert!(!complete_text.contains("supply an explicit generic argument"));
    }

    fn argument_evidence(qualities: &[ConversionQuality]) -> CandidateEvidence {
        CandidateEvidence::new(
            qualities
                .iter()
                .copied()
                .enumerate()
                .map(|(ordinal, quality)| {
                    ConversionCriterion::new(ConversionSite::Argument(ordinal), quality)
                })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        )
    }

    fn labeled_evidence(criteria: &[(ConversionSite, ConversionQuality)]) -> CandidateEvidence {
        CandidateEvidence::new(
            criteria
                .iter()
                .map(|(site, quality)| ConversionCriterion::new(*site, *quality))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        )
    }

    #[test]
    fn identity_is_better_than_proper_true_subtyping() {
        assert_eq!(
            ConversionQuality::Identity.compare(ConversionQuality::ProperTrueSubtype),
            CriterionOrdering::Better
        );
        assert_eq!(
            ConversionQuality::ProperTrueSubtype.compare(ConversionQuality::Identity),
            CriterionOrdering::Worse
        );
    }

    #[test]
    fn proper_true_subtyping_is_better_than_user_conversion() {
        assert_eq!(
            ConversionQuality::ProperTrueSubtype.compare(ConversionQuality::UserDefined),
            CriterionOrdering::Better
        );
        assert_eq!(
            ConversionQuality::UserDefined.compare(ConversionQuality::ProperTrueSubtype),
            CriterionOrdering::Worse
        );
        assert_eq!(
            ConversionQuality::UserDefined.compare(ConversionQuality::UserDefined),
            CriterionOrdering::Equal
        );
    }

    #[test]
    fn strict_dominance_requires_better_somewhere_and_worse_nowhere() {
        let better = argument_evidence(&[
            ConversionQuality::Identity,
            ConversionQuality::ProperTrueSubtype,
        ]);
        let worse = argument_evidence(&[
            ConversionQuality::ProperTrueSubtype,
            ConversionQuality::ProperTrueSubtype,
        ]);

        assert_eq!(better.compare_arguments(&worse), CriterionOrdering::Better);
        assert_eq!(worse.compare_arguments(&better), CriterionOrdering::Worse);
    }

    #[test]
    fn cross_criterion_advantages_are_incomparable() {
        let first = argument_evidence(&[
            ConversionQuality::Identity,
            ConversionQuality::ProperTrueSubtype,
        ]);
        let second = argument_evidence(&[
            ConversionQuality::ProperTrueSubtype,
            ConversionQuality::Identity,
        ]);

        assert_eq!(
            first.compare_arguments(&second),
            CriterionOrdering::Unordered
        );
        assert_eq!(
            second.compare_arguments(&first),
            CriterionOrdering::Unordered
        );
    }

    #[test]
    fn argument_improvement_can_dominate_when_result_evidence_ties() {
        let better = labeled_evidence(&[
            (ConversionSite::Argument(0), ConversionQuality::Identity),
            (ConversionSite::Result, ConversionQuality::ProperTrueSubtype),
        ]);
        let worse = labeled_evidence(&[
            (
                ConversionSite::Argument(0),
                ConversionQuality::ProperTrueSubtype,
            ),
            (ConversionSite::Result, ConversionQuality::ProperTrueSubtype),
        ]);

        assert_eq!(preferred_candidate_index(&[&better, &worse]), Some(0));
        assert_eq!(preferred_candidate_index(&[&worse, &better]), Some(1));
    }

    #[test]
    fn argument_advantage_precedes_result_advantage() {
        let better_argument = labeled_evidence(&[
            (ConversionSite::Argument(0), ConversionQuality::Identity),
            (ConversionSite::Result, ConversionQuality::ProperTrueSubtype),
        ]);
        let better_result = labeled_evidence(&[
            (
                ConversionSite::Argument(0),
                ConversionQuality::ProperTrueSubtype,
            ),
            (ConversionSite::Result, ConversionQuality::Identity),
        ]);

        assert_eq!(
            preferred_candidate_index(&[&better_argument, &better_result]),
            Some(0)
        );
        assert_eq!(
            preferred_candidate_index(&[&better_result, &better_argument]),
            Some(1)
        );
    }

    #[test]
    fn stage_comparison_is_independent_of_cross_stage_storage_order() {
        let argument_then_result = labeled_evidence(&[
            (ConversionSite::Argument(0), ConversionQuality::Identity),
            (ConversionSite::Result, ConversionQuality::Identity),
        ]);
        let result_then_argument = labeled_evidence(&[
            (ConversionSite::Result, ConversionQuality::ProperTrueSubtype),
            (
                ConversionSite::Argument(0),
                ConversionQuality::ProperTrueSubtype,
            ),
        ]);

        assert_eq!(
            argument_then_result.compare_arguments(&result_then_argument),
            CriterionOrdering::Better
        );
        assert_eq!(
            argument_then_result.compare_results(&result_then_argument),
            CriterionOrdering::Better
        );
    }

    #[test]
    fn tied_evidence_has_no_strict_dominator() {
        let first = argument_evidence(&[
            ConversionQuality::Identity,
            ConversionQuality::ProperTrueSubtype,
        ]);
        let second = first.clone();

        assert_eq!(first.compare_arguments(&second), CriterionOrdering::Equal);
        assert_eq!(preferred_candidate_index(&[&first, &second]), None);
    }

    #[test]
    fn contextual_materialization_and_relation_evidence_are_unordered() {
        for relation in [
            ConversionQuality::Identity,
            ConversionQuality::ProperTrueSubtype,
        ] {
            assert_eq!(
                ConversionQuality::ContextualMaterialization.compare(relation),
                CriterionOrdering::Unordered
            );
            assert_eq!(
                relation.compare(ConversionQuality::ContextualMaterialization),
                CriterionOrdering::Unordered
            );
        }
    }

    #[test]
    fn language_default_breaks_only_an_otherwise_contextual_tie() {
        let language_default = argument_evidence(&[ConversionQuality::DefaultMaterialization]);
        let other_context = argument_evidence(&[ConversionQuality::ContextualMaterialization]);

        assert_eq!(
            language_default.compare_arguments(&other_context),
            CriterionOrdering::Equal
        );
        assert_eq!(
            language_default.compare_argument_defaults(&other_context),
            CriterionOrdering::Better
        );
        assert_eq!(
            preferred_candidate_index(&[&other_context, &language_default]),
            Some(1)
        );
    }

    #[test]
    fn nested_default_provenance_is_separate_from_boundary_conversion_quality() {
        let language_default = argument_evidence(&[ConversionQuality::DefaultIdentity]);
        let other_context = argument_evidence(&[ConversionQuality::Identity]);

        assert_eq!(
            language_default.compare_arguments(&other_context),
            CriterionOrdering::Equal,
            "default provenance must not weaken nested argument identity",
        );
        assert_eq!(
            language_default.compare_argument_defaults(&other_context),
            CriterionOrdering::Better,
        );
        assert_eq!(
            preferred_candidate_index(&[&other_context, &language_default]),
            Some(1),
        );
    }

    #[test]
    fn deferred_evidence_is_unordered_even_with_itself() {
        for other in [
            ConversionQuality::Identity,
            ConversionQuality::ProperTrueSubtype,
            ConversionQuality::ContextualMaterialization,
            ConversionQuality::Deferred,
        ] {
            assert_eq!(
                ConversionQuality::Deferred.compare(other),
                CriterionOrdering::Unordered
            );
            assert_eq!(
                other.compare(ConversionQuality::Deferred),
                CriterionOrdering::Unordered
            );
        }
    }

    #[test]
    fn three_candidates_select_only_a_universal_dominator() {
        let universal =
            argument_evidence(&[ConversionQuality::Identity, ConversionQuality::Identity]);
        let intermediate = argument_evidence(&[
            ConversionQuality::ProperTrueSubtype,
            ConversionQuality::Identity,
        ]);
        let weakest = argument_evidence(&[
            ConversionQuality::ProperTrueSubtype,
            ConversionQuality::ProperTrueSubtype,
        ]);

        assert_eq!(
            preferred_candidate_index(&[&universal, &intermediate, &weakest]),
            Some(0)
        );
        assert_eq!(
            preferred_candidate_index(&[&weakest, &universal, &intermediate]),
            Some(1)
        );
    }
}
