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

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;

use super::{
    elaboration::{CoercionPreparation, PrecheckedExpression, PreparedCoercion},
    solver::{
        ActiveInferenceRoot, CandidateInferenceClosure, CandidateInferenceTransaction,
        CandidateInferenceWorld,
    },
    specialization::{
        GenericSpecializationError, PreparedGenericSpecialization, SpecializationArgument,
    },
    CallableSignature, DeclContent, DeclContentKind, DeclRef, GenericSignature, HIRCallExpression,
    HIRErrorExpression, HIRExpression, LookupCandidate, SemanticChecker, TypeConvertibilityWitness,
};

/// A same-named declaration set preserved until contextual checking selects it.
pub(super) struct DeferredOverloadSet {
    name: String,
    span: Span,
    candidates: Box<[LookupCandidate]>,
}

impl DeferredOverloadSet {
    pub(super) fn new(
        name: impl Into<String>,
        span: Span,
        candidates: impl Into<Box<[LookupCandidate]>>,
    ) -> Self {
        Self {
            name: name.into(),
            span,
            candidates: candidates.into(),
        }
    }

    pub(super) fn name(&self) -> &str {
        &self.name
    }

    pub(super) fn span(&self) -> Span {
        self.span
    }

    fn candidates(&self) -> &[LookupCandidate] {
        &self.candidates
    }
}

/// An overloaded call whose arguments have completed context-independent work.
pub(super) struct DeferredCall {
    span: Span,
    callee: DeferredOverloadSet,
    explicit_generic_arguments: Option<DeferredExplicitGenericArguments>,
    arguments: Box<[PrecheckedExpression]>,
}

impl DeferredCall {
    pub(super) fn new(
        span: Span,
        callee: DeferredOverloadSet,
        explicit_generic_arguments: Option<DeferredExplicitGenericArguments>,
        arguments: impl Into<Box<[PrecheckedExpression]>>,
    ) -> Self {
        Self {
            span,
            callee,
            explicit_generic_arguments,
            arguments: arguments.into(),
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
    arguments: Box<[SpecializationArgument]>,
    argument_spans: Box<[Span]>,
}

impl DeferredExplicitGenericArguments {
    pub(super) fn new(
        application_span: Span,
        arguments: impl Into<Box<[SpecializationArgument]>>,
        argument_spans: impl Into<Box<[Span]>>,
    ) -> Self {
        let arguments = arguments.into();
        let argument_spans = argument_spans.into();
        assert_eq!(
            arguments.len(),
            argument_spans.len(),
            "each explicit generic argument retains its own source span",
        );

        Self {
            application_span,
            arguments,
            argument_spans,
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
}

/// Immutable declaration knowledge demanded before speculative work begins.
enum CandidateShape {
    Ordinary {
        declaration: DeclRef,
        signature: CallableSignature,
    },
    Generic {
        declaration: DeclRef,
        template_signature: GenericSignature,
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
    Indeterminate { generic: bool },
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
            PreparedCoercion::IntegerLiteral(_) => Self::ContextualMaterialization,
        }
    }

    fn compare(self, other: Self) -> CriterionOrdering {
        use ConversionQuality::{ContextualMaterialization, Deferred, Identity, ProperTrueSubtype};

        match (self, other) {
            (Deferred, _) | (_, Deferred) => CriterionOrdering::Unordered,
            (Identity, ProperTrueSubtype) => CriterionOrdering::Better,
            (ProperTrueSubtype, Identity) => CriterionOrdering::Worse,
            (Identity, Identity)
            | (ProperTrueSubtype, ProperTrueSubtype)
            | (ContextualMaterialization, ContextualMaterialization) => CriterionOrdering::Equal,
            (ContextualMaterialization, Identity | ProperTrueSubtype)
            | (Identity | ProperTrueSubtype, ContextualMaterialization) => {
                CriterionOrdering::Unordered
            }
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Identity => "identity",
            Self::ProperTrueSubtype => "proper true-subtype conversion",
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
    ExplicitGeneric(PreparedGenericSpecialization),
}

struct CandidateRejection {
    declaration: DeclRef,
    reason: CandidateRejectionReason,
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
    ExplicitGenericArgumentsOnNonGeneric {
        application_span: Span,
    },
    GenericSpecialization {
        error: Box<GenericSpecializationError>,
        argument_span: Option<Span>,
    },
    ContradictoryRequirements,
    NonCallable,
}

impl<'syntax> SemanticChecker<'syntax> {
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
            explicit_generic_arguments,
            arguments,
        } = call;

        // Semantic queries are declaration-owned, not candidate-owned. Demand
        // all immutable shapes before forking so every candidate transaction is
        // based on the exact same root revision.
        let shapes = callee
            .candidates()
            .iter()
            .map(|candidate| self.overload_candidate_shape(inference_root, *candidate))
            .collect::<Vec<_>>();
        let dispositions = shapes
            .into_iter()
            .map(|shape| {
                self.prepare_overload_candidate(
                    inference_root,
                    shape,
                    explicit_generic_arguments.as_ref(),
                    &arguments,
                    expected_result,
                )
            })
            .collect::<Vec<_>>();

        let mut viable = Vec::new();
        let mut rejected = Vec::new();
        let mut has_indeterminate = false;
        let mut has_indeterminate_generic = false;
        let mut poisoned = false;
        for disposition in dispositions {
            match disposition {
                CandidateDisposition::Viable(candidate) => viable.push(candidate),
                CandidateDisposition::Refuted(rejection) => rejected.push(*rejection),
                CandidateDisposition::Indeterminate { generic } => {
                    has_indeterminate = true;
                    has_indeterminate_generic |= generic;
                }
                CandidateDisposition::Poisoned => poisoned = true,
            }
        }

        if poisoned {
            self.recover_deferred_argument_questions(inference_root, &arguments);
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        if has_indeterminate {
            self.diagnose_indeterminate_overload(
                inference_root,
                &callee,
                has_indeterminate_generic,
            );
            self.recover_deferred_argument_questions(inference_root, &arguments);
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }

        let selected = match viable.len() {
            1 => viable
                .pop()
                .expect("one viable candidate remains after cardinality checking"),
            0 => {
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

        self.materialize_selected_candidate(inference_root, span, callee, arguments, *selected)
    }

    fn overload_candidate_shape(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: LookupCandidate,
    ) -> CandidateShape {
        let declaration = candidate.declaration();
        let content = self
            .declarations
            .content(declaration.content())
            .expect("lookup candidates resolve in the declaration index");
        match content.kind() {
            DeclContentKind::Function(_) => {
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
            DeclContentKind::Generic(_) => {
                let template_signature =
                    self.query_generic_signature(Some(inference_root), declaration);
                if template_signature.contains_error() {
                    CandidateShape::Poisoned { declaration }
                } else {
                    CandidateShape::Generic {
                        declaration,
                        template_signature,
                    }
                }
            }
            DeclContentKind::Alias(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::BuiltinType(_) => CandidateShape::NonCallable { declaration },
        }
    }

    fn prepare_overload_candidate(
        &self,
        inference_root: &ActiveInferenceRoot,
        shape: CandidateShape,
        explicit_generic_arguments: Option<&DeferredExplicitGenericArguments>,
        arguments: &[PrecheckedExpression],
        expected_result: Option<super::CheckedTypeTerm>,
    ) -> CandidateDisposition {
        let declaration = shape.declaration();
        // Every declaration receives a world, including candidates that the
        // selector can classify structurally. This makes rejection uniformly
        // inert and subjects structural and argument-based classifications to
        // the same candidate-local scope lifecycle.
        let candidate = self
            .solver
            .fork_candidate_world(&self.types, inference_root)
            .expect("an overload candidate forks from its active statement root");
        let (callee, signature) = match shape {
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

                (PreparedCallee::Ordinary(declaration), signature)
            }
            CandidateShape::Generic {
                declaration,
                template_signature,
            } => {
                let Some(explicit_generic_arguments) = explicit_generic_arguments else {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Indeterminate { generic: true };
                };
                let prepared =
                    match super::specialization::prepare_generic_specialization_with_signature(
                        &self.types,
                        &self.declarations,
                        &self.semantic_database,
                        &self.compile_time_terms,
                        declaration,
                        &template_signature,
                        explicit_generic_arguments.arguments().iter().copied(),
                    ) {
                        Ok(prepared) => prepared,
                        Err(error) => {
                            if error.is_poisoned() {
                                self.close_unselected_candidate(candidate);
                                return CandidateDisposition::Poisoned;
                            }
                            let argument_span = error
                                .argument_index()
                                .and_then(|index| explicit_generic_arguments.argument_span(index));
                            self.close_unselected_candidate(candidate);
                            return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                                declaration,
                                reason: CandidateRejectionReason::GenericSpecialization {
                                    error: Box::new(error),
                                    argument_span,
                                },
                            }));
                        }
                    };
                let signature = prepared.callable_signature().clone();

                (PreparedCallee::ExplicitGeneric(prepared), signature)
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
        if arguments.len() != signature.parameter_types().len() {
            self.close_unselected_candidate(candidate);
            return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                declaration,
                reason: CandidateRejectionReason::WrongArity {
                    expected: signature.parameter_types().len(),
                    provided: arguments.len(),
                },
            }));
        }
        let mut plans = Vec::with_capacity(arguments.len());
        let mut criteria =
            Vec::with_capacity(arguments.len() + usize::from(expected_result.is_some()));
        for (ordinal, (argument, parameter_type)) in arguments
            .iter()
            .zip(signature.parameter_types().iter().copied())
            .enumerate()
        {
            let preparation = self
                .prepare_candidate_coercion(&candidate, argument, parameter_type)
                .expect("candidate endpoints belong to this semantic program");
            match preparation {
                CoercionPreparation::Ready(plan) => {
                    criteria.push(ConversionCriterion::new(
                        ConversionSite::Argument(ordinal),
                        ConversionQuality::from_prepared_coercion(&plan),
                    ));
                    plans.push(plan);
                }
                CoercionPreparation::Refuted => {
                    self.close_unselected_candidate(candidate);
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
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Indeterminate { generic: false };
                }
                CoercionPreparation::Poisoned => {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Poisoned;
                }
            }
        }

        let result_plan = if let Some(expected_result) = expected_result {
            let preparation = self
                .prepare_candidate_checked_type_coercion(
                    &candidate,
                    signature.return_type(),
                    expected_result,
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
                CoercionPreparation::Refuted => {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Refuted(Box::new(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::Result {
                            actual: signature.return_type(),
                            expected: expected_result,
                        },
                    }));
                }
                CoercionPreparation::Indeterminate => {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Indeterminate { generic: false };
                }
                CoercionPreparation::Poisoned => {
                    self.close_unselected_candidate(candidate);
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
            CandidateInferenceClosure::Indeterminate => {
                CandidateDisposition::Indeterminate { generic: false }
            }
            CandidateInferenceClosure::Poisoned => CandidateDisposition::Poisoned,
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

    fn materialize_selected_candidate(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: DeferredOverloadSet,
        arguments: Box<[PrecheckedExpression]>,
        mut selected: PreparedCandidate,
    ) -> HIRExpression {
        self.solver
            .commit_candidate_world(&self.types, inference_root, &mut selected.transaction)
            .expect("the selected candidate still targets the unchanged statement root");
        let selected_declaration = match selected.callee {
            PreparedCallee::Ordinary(declaration) => declaration,
            PreparedCallee::ExplicitGeneric(prepared) => {
                let generic = prepared.generic();
                let inner_content = prepared.inner_content();
                let prepared_signature = prepared.callable_signature().clone();
                assert_eq!(
                    generic, selected.source_declaration,
                    "the prepared generic plan retains the source declaration used for ranking",
                );
                assert_eq!(
                    prepared_signature, selected.signature,
                    "candidate ranking uses the signature sealed into its specialization plan",
                );
                let declaration = prepared
                    .commit(&mut self.declarations)
                    .expect("a selected sealed specialization plan remains committable");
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

                declaration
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

        let call = HIRExpression::Call(HIRCallExpression {
            span,
            callee_name: callee.name,
            callee_span: callee.span,
            callee: selected_declaration,
            arguments,
            checked_type: selected.signature.return_type(),
        });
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
        let rejected_on_result = rejected
            .iter()
            .any(|rejection| matches!(&rejection.reason, CandidateRejectionReason::Result { .. }));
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
        }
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
        generic: bool,
    ) {
        let (message, label) = if generic {
            (
                format!(
                    "overload resolution for `{}` requires generic inference",
                    callee.name()
                ),
                "a generic candidate remains indeterminate",
            )
        } else {
            (
                format!(
                    "overload resolution for `{}` needs more argument information",
                    callee.name()
                ),
                "at least one candidate remains indeterminate",
            )
        };
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(Severity::Error, message, Label::new(callee.span(), label)),
        );
    }

    fn declaration_name_span(&self, declaration: DeclRef) -> Option<Span> {
        self.declarations
            .content(declaration.content())
            .map(DeclContent::binding)
            .and_then(|binding| self.declarations.binding(binding))
            .and_then(|binding| binding.name_span())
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
            CandidateRejectionReason::ExplicitGenericArgumentsOnNonGeneric { .. } => {
                "candidate is not generic and cannot accept explicit generic arguments".to_owned()
            }
            CandidateRejectionReason::GenericSpecialization { error, .. } => {
                format!("candidate generic arguments do not apply: {error}")
            }
            CandidateRejectionReason::ContradictoryRequirements => {
                "candidate requirements are contradictory".to_owned()
            }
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
            | CandidateRejectionReason::GenericSpecialization {
                argument_span: None,
                ..
            }
            | CandidateRejectionReason::ContradictoryRequirements
            | CandidateRejectionReason::NonCallable => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
