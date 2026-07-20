//! Transactional selection of a direct call from a same-named declaration set.
//!
//! An overloaded call has two kinds of state that must not be confused. Its
//! source meaning—callee spelling, candidates, and prechecked arguments—is
//! durable enough to defer. Candidate inference state is conditional: every
//! declaration receives an isolated child world, and only a selected child's
//! delta may reach the enclosing statement root.
//!
//! The selector uses arity plus a labeled vector of argument and, when known,
//! result conversions. Conversion quality is deliberately only a partial order:
//! a candidate wins when it is no worse at every site and strictly better at
//! least one, and selection requires that candidate to dominate every viable
//! alternative. Each candidate retains diagnostic-free coercion plans rather
//! than checked HIR. Once comparison finds a unique universal dominator, its
//! transaction commits and those exact plans materialize the call. Rejections
//! remain structured data used by one call-site diagnostic; they are never
//! emitted as speculative standalone errors.
//!
//! An explicit generic clause follows the same ownership rule. Its source terms
//! cross into the compile-time category once, but each generic candidate only
//! prepares a sealed specialization plan in its child world. The selected plan
//! is consumed to intern one environment and demand one specialized callable
//! fact; every other plan disappears without rollback.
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
    compile_time::CompileTimeNormalizer,
    conformance_resolution::{
        PreparedGroundConformanceResolution, PreparedGroundConformanceWitness,
        StructuralProtocolProposition,
    },
    elaboration::{CoercionPreparation, PrecheckedExpression, PreparedCoercion},
    implicit_conversions::KnownImplicitConversionPath,
    solver::{
        ActiveInferenceRoot, CandidateConstraintOutcome, CandidateImportedTypeValue,
        CandidateInferenceClosure, CandidateInferenceTransaction, CandidateInferenceWorld,
        CandidateLocalInferenceClosure, CandidateTypeImportFailure, GroundCandidateInferenceWorld,
        InferenceOrigin, SolutionPreference,
    },
    specialization::{
        GenericSpecializationError, PreparedCallableSpecialization, PreparedGenericArgumentPrefix,
        SpecializationArgument,
    },
    CallableParameterSignature, CallableSignature, CheckedTypeTerm, ConformanceEvidence,
    ConformanceResolutionError, ConformanceVisibilityContext, DeclContent, DeclContentKind,
    DeclOrigin, DeclRef, GenericConformanceRequirement, GenericSignature, HIRCallExpression,
    HIRCallSite, HIRErrorExpression, HIRExpression, OperatorCallableRole, OperatorDeclarationID,
    ProtocolConstructorID, SemanticChecker, SynthesizedDeclRole, TypeConvertibilityWitness,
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

/// Source notation that produced one deferred positional call.
///
/// The operator alternative deliberately has no written argument labels. Its
/// left and right positions implicitly satisfy the two callable slots and add
/// no label viability or ranking evidence. The named alternative can later
/// attach written-label matching without changing operator meaning.
enum DeferredCallSite {
    Named,
    InfixOperator(OperatorDeclarationID),
}

impl DeferredCallSite {
    /// Converts deferred notation into public HIR provenance after selection.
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

/// Lexical semantic context shared by every candidate at one operator use.
#[derive(Clone, Copy)]
pub(super) struct OperatorCallEnvironment<'context> {
    visibility: ConformanceVisibilityContext,
    available_requirements: &'context [GenericConformanceRequirement],
}

impl<'context> OperatorCallEnvironment<'context> {
    /// Captures the lexical visibility and abstract evidence available at a call.
    pub(super) fn new(
        visibility: ConformanceVisibilityContext,
        available_requirements: &'context [GenericConformanceRequirement],
    ) -> Self {
        Self {
            visibility,
            available_requirements,
        }
    }
}

/// An overloaded call whose arguments have completed context-independent work.
pub(super) struct DeferredCall {
    span: Span,
    callee: DeferredOverloadSet,
    call_site: DeferredCallSite,
    explicit_generic_arguments: Option<DeferredExplicitGenericArguments>,
    arguments: Box<[PrecheckedExpression]>,
    visibility: ConformanceVisibilityContext,
    available_requirements: Box<[GenericConformanceRequirement]>,
}

impl DeferredCall {
    pub(super) fn new(
        span: Span,
        callee: DeferredOverloadSet,
        explicit_generic_arguments: Option<DeferredExplicitGenericArguments>,
        arguments: impl Into<Box<[PrecheckedExpression]>>,
        visibility: ConformanceVisibilityContext,
        available_requirements: impl Into<Box<[GenericConformanceRequirement]>>,
    ) -> Self {
        Self {
            span,
            callee,
            call_site: DeferredCallSite::Named,
            explicit_generic_arguments,
            arguments: arguments.into(),
            visibility,
            available_requirements: available_requirements.into(),
        }
    }

    /// Creates a two-operand call whose labels are implicit in operator position.
    pub(super) fn infix_operator(
        span: Span,
        operator: OperatorDeclarationID,
        callee: DeferredOverloadSet,
        arguments: impl Into<Box<[PrecheckedExpression]>>,
        visibility: ConformanceVisibilityContext,
        available_requirements: impl Into<Box<[GenericConformanceRequirement]>>,
    ) -> Self {
        Self {
            span,
            callee,
            call_site: DeferredCallSite::InfixOperator(operator),
            explicit_generic_arguments: None,
            arguments: arguments.into(),
            visibility,
            available_requirements: available_requirements.into(),
        }
    }

    pub(super) fn span(&self) -> Span {
        self.span
    }

    pub(super) fn arguments(&self) -> &[PrecheckedExpression] {
        &self.arguments
    }
}

/// Candidate-independent meaning of one explicit `<...>` clause.
///
/// Source expressions cross the compile-time boundary once, before candidate
/// checking. Their semantic arguments can then be tested against every generic
/// telescope without re-emitting syntax diagnostics. Spans remain attached so
/// an aggregate no-match diagnostic can point back to the exact argument that
/// rejected a particular candidate.
pub(super) struct DeferredExplicitGenericArguments {
    application_span: Span,
    argument_clause_span: Span,
    arguments: Box<[SpecializationArgument]>,
    argument_spans: Box<[Span]>,
    identifier_names: Box<[Option<String>]>,
}

impl DeferredExplicitGenericArguments {
    pub(super) fn new(
        application_span: Span,
        argument_clause_span: Span,
        arguments: impl Into<Box<[SpecializationArgument]>>,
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

    fn arguments(&self) -> &[SpecializationArgument] {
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
}

enum CandidateDisposition {
    Viable(Box<PreparedCandidate>),
    Refuted(Box<CandidateRejection>),
    Indeterminate,
    Poisoned,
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
            PreparedCoercion::IntegerLiteral(_) => Self::ContextualMaterialization,
        }
    }

    fn compare(self, other: Self) -> CriterionOrdering {
        use ConversionQuality::{
            ContextualMaterialization, Deferred, Identity, ProperTrueSubtype, UserDefined,
        };

        match (self, other) {
            (Deferred, _) | (_, Deferred) => CriterionOrdering::Unordered,
            (Identity, ProperTrueSubtype) => CriterionOrdering::Better,
            (ProperTrueSubtype, Identity) => CriterionOrdering::Worse,
            (Identity | ProperTrueSubtype, UserDefined) => CriterionOrdering::Better,
            (UserDefined, Identity | ProperTrueSubtype) => CriterionOrdering::Worse,
            (Identity, Identity)
            | (ProperTrueSubtype, ProperTrueSubtype)
            | (UserDefined, UserDefined)
            | (ContextualMaterialization, ContextualMaterialization) => CriterionOrdering::Equal,
            (ContextualMaterialization, Identity | ProperTrueSubtype | UserDefined)
            | (Identity | ProperTrueSubtype | UserDefined, ContextualMaterialization) => {
                CriterionOrdering::Unordered
            }
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Identity => "identity",
            Self::ProperTrueSubtype => "proper true-subtype conversion",
            Self::UserDefined => "user-defined conversion",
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

    /// Tests strict Pareto dominance: better somewhere and worse nowhere.
    fn strictly_dominates(&self, other: &Self) -> bool {
        if self.criteria.len() != other.criteria.len() {
            return false;
        }

        let mut found_strict_improvement = false;
        for (left, right) in self.criteria.iter().zip(other.criteria.iter()) {
            if left.site != right.site {
                return false;
            }
            match left.quality.compare(right.quality) {
                CriterionOrdering::Better => found_strict_improvement = true,
                CriterionOrdering::Equal => {}
                CriterionOrdering::Worse | CriterionOrdering::Unordered => return false,
            }
        }
        found_strict_improvement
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

/// Finds a candidate that is strictly better than every alternative.
///
/// Merely being undominated is insufficient: a unique selection exists only
/// when one candidate directly dominates all other viable candidates.
fn universal_dominator_index(evidence: &[&CandidateEvidence]) -> Option<usize> {
    evidence
        .iter()
        .enumerate()
        .find_map(|(candidate_index, candidate)| {
            evidence
                .iter()
                .enumerate()
                .all(|(other_index, other)| {
                    candidate_index == other_index || candidate.strictly_dominates(other)
                })
                .then_some(candidate_index)
        })
}

struct PreparedCandidate {
    source_declaration: DeclRef,
    callee: PreparedCallee,
    signature: CallableSignature,
    argument_plans: Box<[PreparedCoercion]>,
    result_plan: Option<PreparedCoercion>,
    evidence: CandidateEvidence,
    transaction: Box<CandidateInferenceTransaction>,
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

#[derive(Clone, Copy)]
struct CandidateCallContext<'call> {
    inference_root: &'call ActiveInferenceRoot,
    call_span: Span,
    explicit_generic_arguments: Option<&'call DeferredExplicitGenericArguments>,
    arguments: &'call [PrecheckedExpression],
    expected_result: Option<CheckedTypeTerm>,
    visibility: ConformanceVisibilityContext,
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
    expected_result: Option<CheckedTypeTerm>,
    prepared_written_prefix: Option<&'call PreparedGenericArgumentPrefix>,
    written_arguments: &'call [SpecializationArgument],
}

struct CandidateCallablePattern {
    parameter_types: Box<[CandidateImportedTypeValue]>,
    return_type: CandidateImportedTypeValue,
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
    Refuted(CandidateRejectionReason),
    Indeterminate,
    Poisoned,
}

struct CandidateRejection {
    declaration: DeclRef,
    reason: CandidateRejectionReason,
}

struct AmbiguousUserConversionRejection {
    site: ConversionSite,
    span: Span,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
    implementations: Box<[DeclRef]>,
}

struct MissingDirectUserConversionRejection {
    site: ConversionSite,
    span: Span,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
    path: KnownImplicitConversionPath,
}

struct RecursiveUserConversionRejection {
    site: ConversionSite,
    span: Span,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
    provider: Option<DeclRef>,
}

enum CandidateRejectionReason {
    WrongArity {
        expected: usize,
        provided: usize,
    },
    Argument {
        ordinal: usize,
        expected: super::CheckedTypeTerm,
        source: String,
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
            .callables(source.operator)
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
                assert_eq!(
                    arguments.len(),
                    signature.parameters().len(),
                    "sealed infix functions have exactly two operand slots",
                );
                let arguments = arguments
                    .into_iter()
                    .zip(signature.parameters())
                    .map(|(argument, parameter)| {
                        self.coerce_expression(
                            inference_root,
                            argument,
                            parameter.checked_type(),
                            environment.visibility,
                        )
                        .into_subexpression(self, inference_root)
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
                        callee: declaration,
                        arguments,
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

    /// Forces one deferred call using every conversion site currently known.
    ///
    /// Synthesis supplies no result site. Coercion supplies the required result
    /// type before candidates are compared, so the selected candidate retains
    /// the exact result witness that justified its use.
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
            explicit_generic_arguments,
            arguments,
            visibility,
            available_requirements,
        } = call;

        // Semantic queries are declaration-owned, not candidate-owned. Demand
        // all immutable callable and conversion-provider shapes before forking
        // so every candidate transaction is based on the exact same root
        // revision. Conversion applicability varies with each candidate's
        // ground endpoint types, but its visible provider inventory depends
        // only on this call's lexical scope and the compiler-known prelude
        // constructor.
        let shapes = callee
            .candidates()
            .iter()
            .map(|candidate| self.overload_candidate_shape(inference_root, *candidate))
            .collect::<Vec<_>>();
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
        let candidate_context = CandidateCallContext {
            inference_root,
            call_span: span,
            explicit_generic_arguments: explicit_generic_arguments.as_ref(),
            arguments: &arguments,
            expected_result,
            visibility,
            available_requirements: &available_requirements,
        };
        let dispositions = shapes
            .into_iter()
            .map(|shape| self.prepare_overload_candidate(shape, candidate_context))
            .collect::<Vec<_>>();

        let mut viable = Vec::new();
        let mut rejected = Vec::new();
        let mut has_indeterminate = false;
        let mut poisoned = false;
        for disposition in dispositions {
            match disposition {
                CandidateDisposition::Viable(candidate) => viable.push(candidate),
                CandidateDisposition::Refuted(rejection) => rejected.push(*rejection),
                CandidateDisposition::Indeterminate => {
                    has_indeterminate = true;
                }
                CandidateDisposition::Poisoned => poisoned = true,
            }
        }

        if poisoned {
            self.recover_deferred_argument_questions(inference_root, &arguments);
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        if has_indeterminate {
            self.diagnose_indeterminate_overload(inference_root, &callee);
            self.recover_deferred_argument_questions(inference_root, &arguments);
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }

        let selected = match viable.len() {
            1 => viable
                .pop()
                .expect("one viable candidate remains after cardinality checking"),
            0 => {
                if let [CandidateRejection {
                    reason: reason @ CandidateRejectionReason::AmbiguousUserConversion(_),
                    ..
                }] = rejected.as_slice()
                {
                    self.diagnose_ambiguous_candidate_conversion(inference_root, reason);
                    self.recover_deferred_argument_questions(inference_root, &arguments);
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
                    self.recover_deferred_argument_questions(inference_root, &arguments);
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
                    self.recover_deferred_argument_questions(inference_root, &arguments);
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                if callee.candidates().len() == 1 {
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
                        self.recover_deferred_argument_questions(inference_root, &arguments);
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
                        &arguments,
                    );
                    self.recover_deferred_argument_questions(inference_root, &arguments);
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                }
                self.diagnose_no_applicable_overload(
                    inference_root,
                    span,
                    &callee,
                    expected_result,
                    &rejected,
                );
                self.recover_deferred_argument_questions(inference_root, &arguments);
                return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
            }
            _ => {
                let evidence = viable
                    .iter()
                    .map(|candidate| &candidate.evidence)
                    .collect::<Vec<_>>();
                let Some(selected_index) = universal_dominator_index(&evidence) else {
                    self.diagnose_ambiguous_overload(inference_root, span, &callee, &viable);
                    self.recover_deferred_argument_questions(inference_root, &arguments);
                    return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
                };
                viable.swap_remove(selected_index)
            }
        };

        self.materialize_selected_candidate(
            inference_root,
            span,
            callee,
            call_site,
            arguments,
            *selected,
        )
    }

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
            DeclContentKind::Function(_) | DeclContentKind::KernelIntrinsic(_) => {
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
            | DeclContentKind::Generic(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_)
            | DeclContentKind::BuiltinType(_) => CandidateShape::NonCallable { declaration },
        }
    }

    fn prepare_overload_candidate(
        &mut self,
        shape: CandidateShape,
        context: CandidateCallContext<'_>,
    ) -> CandidateDisposition {
        let CandidateCallContext {
            inference_root,
            call_span,
            explicit_generic_arguments,
            arguments,
            expected_result,
            visibility,
            available_requirements,
        } = context;
        let declaration = shape.declaration();
        // Every declaration receives a world, including candidates that the
        // selector can classify structurally. This makes rejection uniformly
        // inert and subjects structural and argument-based classifications to
        // the same candidate-local scope lifecycle.
        let candidate = self
            .solver
            .fork_candidate_world(&self.types, inference_root)
            .expect("an overload candidate forks from its active statement root");
        let (candidate, callee, signature) = match shape {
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
                    signature,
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
                        match super::specialization::prepare_generic_specialization_with_signature(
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
                    let prepared = prepared_generic
                        .instantiate_callable(self.specialization_context(), &callable_signature);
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
                                reason,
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
                        match super::specialization::prepare_generic_argument_prefix_with_signature(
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
                    let expected_arity = callable_signature.parameters().len();
                    if arguments.len() != expected_arity {
                        self.close_unselected_candidate(candidate);
                        return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                            declaration,
                            reason: CandidateRejectionReason::WrongArity {
                                expected: expected_arity,
                                provided: arguments.len(),
                            },
                        }));
                    }
                    let inference_context = InferredGenericCandidateContext {
                        declaration,
                        generic_signature: &generic_signature,
                        callable_signature: &callable_signature,
                        arguments,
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
                                            reason,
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
            CandidateShape::NonCallable { .. } => {
                self.close_unselected_candidate(candidate);
                return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                    declaration,
                    reason: CandidateRejectionReason::NonCallable,
                }));
            }
            CandidateShape::Poisoned { .. } => {
                self.close_unselected_candidate(candidate);
                return CandidateDisposition::Poisoned;
            }
        };
        if arguments.len() != signature.parameters().len() {
            self.close_unselected_ground_candidate(candidate);
            return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                declaration,
                reason: CandidateRejectionReason::WrongArity {
                    expected: signature.parameters().len(),
                    provided: arguments.len(),
                },
            }));
        }
        let mut plans = Vec::with_capacity(arguments.len());
        let mut criteria =
            Vec::with_capacity(arguments.len() + usize::from(expected_result.is_some()));
        for (ordinal, (argument, parameter_type)) in arguments
            .iter()
            .zip(
                signature
                    .parameters()
                    .iter()
                    .map(CallableParameterSignature::checked_type),
            )
            .enumerate()
        {
            let preparation = self
                .prepare_candidate_coercion(
                    inference_root,
                    &candidate,
                    argument,
                    parameter_type,
                    visibility,
                )
                .expect("candidate endpoints belong to this semantic program");
            match preparation {
                CoercionPreparation::Ready(plan) => {
                    criteria.push(ConversionCriterion::new(
                        ConversionSite::Argument(ordinal),
                        ConversionQuality::from_prepared_coercion(&plan),
                    ));
                    plans.push(plan);
                }
                CoercionPreparation::AmbiguousUserConversion { implementations } => {
                    let source = argument
                        .value_source_type()
                        .expect("ambiguous conversion evidence requires a ground value source");
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::AmbiguousUserConversion(Box::new(
                            AmbiguousUserConversionRejection {
                                site: ConversionSite::Argument(ordinal),
                                span: argument.span(),
                                source,
                                destination: parameter_type,
                                implementations,
                            },
                        )),
                    }));
                }
                CoercionPreparation::MissingDirectUserConversion(path) => {
                    let source = argument
                        .value_source_type()
                        .expect("an indirect conversion path requires a ground value source");
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::MissingDirectUserConversion(Box::new(
                            MissingDirectUserConversionRejection {
                                site: ConversionSite::Argument(ordinal),
                                span: argument.span(),
                                source,
                                destination: parameter_type,
                                path,
                            },
                        )),
                    }));
                }
                CoercionPreparation::RecursiveUserConversion { provider } => {
                    let source = argument
                        .value_source_type()
                        .expect("recursive conversion evidence requires a ground value source");
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::RecursiveUserConversion(Box::new(
                            RecursiveUserConversionRejection {
                                site: ConversionSite::Argument(ordinal),
                                span: argument.span(),
                                source,
                                destination: parameter_type,
                                provider,
                            },
                        )),
                    }));
                }
                CoercionPreparation::Refuted => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::Argument {
                            ordinal,
                            expected: parameter_type,
                            source: self.overload_argument_description(argument),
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
        }

        let result_plan = if let Some(expected_result) = expected_result {
            let preparation = self
                .prepare_candidate_checked_type_coercion(
                    inference_root,
                    &candidate,
                    signature.return_type(),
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
                                source: signature.return_type(),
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
                                source: signature.return_type(),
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
                                source: signature.return_type(),
                                destination: expected_result,
                                provider,
                            },
                        )),
                    }));
                }
                CoercionPreparation::Refuted => {
                    self.close_unselected_ground_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::Result {
                            actual: signature.return_type(),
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
                    source_declaration: declaration,
                    callee,
                    signature,
                    argument_plans: plans.into_boxed_slice(),
                    result_plan,
                    evidence: CandidateEvidence::new(criteria.into_boxed_slice()),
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
        visibility: ConformanceVisibilityContext,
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
                    return GenericConformancePreparation::Refuted(
                        CandidateRejectionReason::MissingConformance { constructor },
                    );
                }
                Ok(PreparedGroundConformanceResolution::Ambiguous { .. }) => {
                    return GenericConformancePreparation::Refuted(
                        CandidateRejectionReason::AmbiguousConformance { constructor },
                    );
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
                Ok(parameter_type) => parameter_types.push(parameter_type),
                Err(CandidateTypeImportFailure::Unsupported) => {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Refuted(
                        CandidateRejectionReason::GenericInferenceCapability {
                            detail:
                                "candidate callable uses an unsupported compound inference shape",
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
            Ok(return_type) => return_type,
            Err(CandidateTypeImportFailure::Unsupported) => {
                self.close_unselected_candidate(candidate);
                return InferredGenericPreparation::Refuted(
                    CandidateRejectionReason::GenericInferenceCapability {
                        detail: "candidate result uses an unsupported compound inference shape",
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
            ) => panic!("candidate result type import violated ownership: {error:?}"),
        };
        let pattern = CandidateCallablePattern {
            parameter_types: parameter_types.into_boxed_slice(),
            return_type,
        };

        if arguments.len() == pattern.parameter_types.len() {
            for (argument, parameter_type) in arguments.iter().zip(&pattern.parameter_types) {
                if !parameter_type.flexible {
                    continue;
                }
                let Some(argument_type) = argument.value_source_type() else {
                    // A deferred literal has no source type to invent. Another
                    // site may still solve the telescope before the ground pass
                    // contextually materializes it.
                    continue;
                };
                if argument.contains_error() || argument_type.contains_error() {
                    self.close_unselected_candidate(candidate);
                    return InferredGenericPreparation::Poisoned;
                }
                let source = candidate
                    .import_type_value(&self.types, argument_type)
                    .expect("a checked argument type belongs to this semantic program");
                match candidate
                    .enforce_type_convertibility(
                        &self.types,
                        source,
                        parameter_type.term,
                        InferenceOrigin::candidate(Some(argument.span())),
                    )
                    .expect("candidate argument constraints preserve solver ownership")
                {
                    CandidateConstraintOutcome::Accepted => {}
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

        if pattern.return_type.flexible {
            if let Some(expected_result) = expected_result {
                let destination = candidate
                    .import_type_value(&self.types, expected_result)
                    .expect("an expected result belongs to this semantic program");
                match candidate
                    .enforce_type_convertibility(
                        &self.types,
                        pattern.return_type.term,
                        destination,
                        InferenceOrigin::candidate(None),
                    )
                    .expect("candidate result constraints preserve solver ownership")
                {
                    CandidateConstraintOutcome::Accepted => {}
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
            match super::specialization::prepare_generic_specialization_with_signature(
                self.specialization_context(),
                declaration,
                generic_signature,
                written_arguments.iter().copied().chain(
                    inferred_arguments
                        .iter()
                        .copied()
                        .map(SpecializationArgument::CompileTime),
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
        let specialization = generic_specialization
            .instantiate_callable(self.specialization_context(), callable_signature);

        InferredGenericPreparation::Ready {
            world: Box::new(GroundCandidateInferenceWorld::solved(world)),
            specialization,
        }
    }

    /// Closes a candidate scope whose policy outcome is already known.
    ///
    /// The resulting transaction or solver classification is deliberately
    /// discarded: structural arity, unsupported surface, or argument evidence
    /// has already made this candidate non-selectable. Closing still exercises
    /// the same scope-lifecycle checks as a viable candidate, while leaving the
    /// parent root untouched.
    fn close_unselected_candidate(&self, candidate: CandidateInferenceWorld) {
        let _ = candidate
            .finish(&self.types)
            .expect("an unselected candidate scope closes without parent mutation");
    }

    fn close_unselected_ground_candidate(&self, candidate: GroundCandidateInferenceWorld) {
        let _ = candidate
            .finish(&self.types)
            .expect("an unselected ground candidate closes without parent mutation");
    }

    fn materialize_selected_candidate(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: DeferredOverloadSet,
        call_site: DeferredCallSite,
        arguments: Box<[PrecheckedExpression]>,
        mut selected: PreparedCandidate,
    ) -> HIRExpression {
        self.solver
            .commit_candidate_world(&self.types, inference_root, &mut selected.transaction)
            .expect("the selected candidate still targets the unchanged statement root");
        let (selected_declaration, evidence_arguments) = match selected.callee {
            PreparedCallee::Ordinary(declaration) => (declaration, Vec::new()),
            PreparedCallee::Generic {
                specialization,
                evidence,
            } => {
                let generic = specialization.generic();
                let inner_content = specialization.inner_content();
                let prepared_signature = specialization.callable_signature().clone();
                assert_eq!(
                    generic, selected.source_declaration,
                    "the prepared generic plan retains the source declaration used for ranking",
                );
                assert_eq!(
                    prepared_signature, selected.signature,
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
                let declaration = specialization
                    .commit(&mut self.declarations)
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
                    durable_signature, selected.signature,
                    "the durable specialized fact agrees with pure candidate preparation",
                );

                (declaration, evidence_arguments)
            }
        };
        let arguments = arguments
            .into_vec()
            .into_iter()
            .zip(selected.argument_plans.into_vec())
            .map(|(argument, plan)| {
                let draft = self.apply_prepared_coercion(inference_root, argument, plan);
                draft.into_subexpression(self, inference_root)
            })
            .collect();

        let call = HIRExpression::Call(Box::new(HIRCallExpression {
            span,
            call_site: call_site.materialize(&callee),
            callee: selected_declaration,
            arguments,
            evidence_arguments,
            checked_type: selected.signature.return_type(),
        }));
        let Some(result_plan) = selected.result_plan else {
            return call;
        };
        self.apply_prepared_coercion(
            inference_root,
            PrecheckedExpression::Checked(call),
            result_plan,
        )
        .into_subexpression(self, inference_root)
    }

    fn overload_argument_description(&self, argument: &PrecheckedExpression) -> String {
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
            PrecheckedExpression::Deferred(
                super::elaboration::DeferredExpression::EmptyArray { .. },
            ) => "empty array literal".to_owned(),
            PrecheckedExpression::Deferred(
                super::elaboration::DeferredExpression::OverloadSet(overloads),
            ) => format!("overload set `{}`", overloads.name()),
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Call(_)) => {
                "deferred call".to_owned()
            }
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
            _ => Diagnostic::new(
                Severity::Error,
                format!("could not specialize generic `{}`", callee.name()),
                Label::new(explicit.application_span(), error.to_string()),
            ),
        };
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn diagnose_ambiguous_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        viable: &[Box<PreparedCandidate>],
    ) {
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!("call to `{}` is ambiguous", callee.name()),
            Label::new(span, "more than one declaration accepts these arguments"),
        )
        .with_note("no candidate is better on every available conversion criterion");
        for (ordinal, candidate) in viable.iter().enumerate() {
            if let Some(label_span) = self.declaration_name_span(candidate.source_declaration) {
                diagnostic = diagnostic
                    .with_secondary_label(Label::new(label_span, "viable candidate declared here"));
            }
            diagnostic = diagnostic.with_note(format!(
                "candidate {} evidence: {}",
                ordinal + 1,
                candidate.evidence.description()
            ));
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn diagnose_indeterminate_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee: &DeferredOverloadSet,
    ) {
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

    fn candidate_rejection_message(&self, reason: &CandidateRejectionReason) -> String {
        match reason {
            CandidateRejectionReason::WrongArity { expected, provided } => {
                format!("candidate expects {expected} arguments, but {provided} were provided")
            }
            CandidateRejectionReason::Argument {
                ordinal,
                expected,
                source,
            } => format!(
                "argument {} `{source}` is not convertible to `{}`",
                ordinal + 1,
                format_diagnostic_display(&self.types.display(*expected))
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
            CandidateRejectionReason::ExplicitGenericArgumentsOnNonGeneric { application_span } => {
                Some((
                    *application_span,
                    "explicit generic arguments require a generic declaration".to_owned(),
                ))
            }
            CandidateRejectionReason::GenericSpecialization {
                error,
                argument_span: Some(argument_span),
            } => Some((*argument_span, error.to_string())),
            CandidateRejectionReason::WrongArity { .. }
            | CandidateRejectionReason::Argument { .. }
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
            | CandidateRejectionReason::NonCallable => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};

    #[test]
    fn uninferred_hidden_parameter_is_diagnosed_through_its_call_argument() {
        let module = parse_module(
            "interface Marker {}\n\
             func inspect(value: some Marker) -> Int32 { return 0 }\n\
             func caller() -> Int32 { return inspect([]) }\n",
        );
        let error = crate::check_module(&module)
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

        assert!(better.strictly_dominates(&worse));
        assert!(!worse.strictly_dominates(&better));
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

        assert!(!first.strictly_dominates(&second));
        assert!(!second.strictly_dominates(&first));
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

        assert!(better.strictly_dominates(&worse));
        assert!(!worse.strictly_dominates(&better));
    }

    #[test]
    fn argument_and_result_advantages_are_incomparable() {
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

        assert!(!better_argument.strictly_dominates(&better_result));
        assert!(!better_result.strictly_dominates(&better_argument));
    }

    #[test]
    fn criteria_with_different_site_order_cannot_be_compared() {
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

        assert!(!argument_then_result.strictly_dominates(&result_then_argument));
        assert!(!result_then_argument.strictly_dominates(&argument_then_result));
    }

    #[test]
    fn tied_evidence_has_no_strict_dominator() {
        let first = argument_evidence(&[
            ConversionQuality::Identity,
            ConversionQuality::ProperTrueSubtype,
        ]);
        let second = first.clone();

        assert!(!first.strictly_dominates(&second));
        assert_eq!(universal_dominator_index(&[&first, &second]), None);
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
            universal_dominator_index(&[&universal, &intermediate, &weakest]),
            Some(0)
        );
        assert_eq!(
            universal_dominator_index(&[&weakest, &universal, &intermediate]),
            Some(1)
        );
    }

    fn parse_module(text: &str) -> lace_syntax::ModuleSyntax {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("overload-test.lace", text);
        let source = sources.source(source_id).unwrap();
        let span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed = lace_lex::lex_code_block(source, span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        lace_syntax::parse_module_chunk(&lexed, module_chunk).unwrap()
    }
}
