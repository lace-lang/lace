//! Typed enforcing and probing operations for solver relations.
//!
//! Pure semantic classifiers answer questions only when both endpoints are
//! already durable knowledge. Contextual checking needs two additional
//! behaviors: an enforcing operation may install an obligation in the active
//! world, while a probing operation must try the same operation without
//! accidentally changing its caller. This module keeps those effects explicit
//! and keeps identity, true subtyping, convertibility, and conformance in their
//! distinct semantic lanes.
//!
//! Every relation has its own evidence and entry points. The shared five-way
//! outcome vocabulary describes whether evidence is already proven, an exact
//! obligation was deferred, the relation was refuted, the current solver lacks
//! enough legal information, or prior recovery poisoned the question. A viable
//! probe retains an ID-free ranking classification, sealed parent-facing
//! evidence, and its child-world transaction. Only successful commit releases
//! owned committed evidence.
//!
//! Compile-time term identity means definitional identity, not runtime value
//! equality. At this boundary the solver can prove identical canonical ground
//! terms and refute distinct concrete values. Distinct symbolic terms remain
//! indeterminate until a later caller threads the compile-time normalizer and
//! its substitution environments into inference.

use crate::{
    CheckedTypeTerm, CompileTimeTerm, TrueSubtypeRelation, TrueSubtypeWitness,
    TypeConvertibilityClassification, TypeConvertibilityWitness, TypeIdentityWitness, TypeStore,
};

use super::solving::{GroundTermKnowledge, GroundTypeKnowledge};
use super::world::WorldTransaction;
use super::{
    ExistentialState, ExistentialVariableID, InferenceOrigin, InferenceWorldState, SolverError,
    SolverTermID, SolverTermKind,
};

/// Classifies checked ground convertibility without requiring a live world.
pub(super) fn enforce_checked_type_convertibility(
    types: &TypeStore,
    source: CheckedTypeTerm,
    destination: CheckedTypeTerm,
) -> Result<
    RelationEnforcement<TypeConvertibilityEvidence, TypeConvertibilityObligation>,
    SolverError,
> {
    Ok(
        match types.classify_type_convertibility(source, destination)? {
            TypeConvertibilityClassification::Convertible(witness) => {
                RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(witness))
            }
            TypeConvertibilityClassification::Unrelated
                if checked_type_is_symbolic(source) || checked_type_is_symbolic(destination) =>
            {
                RelationEnforcement::Indeterminate
            }
            TypeConvertibilityClassification::Unrelated => RelationEnforcement::Refuted,
            TypeConvertibilityClassification::Poisoned => RelationEnforcement::Poisoned,
        },
    )
}

fn checked_type_is_symbolic(type_term: CheckedTypeTerm) -> bool {
    matches!(
        type_term.as_compile_time_term(),
        CompileTimeTerm::RigidParameter(_) | CompileTimeTerm::Compound(_)
    )
}

/// The result of requiring one semantic relation in the current world.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RelationEnforcement<Proven, Deferred> {
    Proven(Proven),
    Deferred(Deferred),
    Refuted,
    Indeterminate,
    Poisoned,
}

/// Positive evidence whose supporting transaction has reached its parent.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum CommittedRelationEvidence<Proven, Deferred> {
    Proven(Proven),
    Deferred(Deferred),
}

/// Parent-facing evidence kept sealed until its transaction commits.
enum ParentFacingRelationEvidence<Proven, Deferred> {
    Proven(Proven),
    Deferred(Deferred),
}

/// Sanitized relation evidence available only while a probe is borrowed.
///
/// The view distinguishes the semantic reasons needed for candidate ranking,
/// but carries neither relation witnesses nor endpoint IDs. Only a successful
/// commit can return owned, parent-facing evidence.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct RelationRankingView<'probe> {
    classification: &'probe RelationRankingClassification,
}

#[derive(Debug, Eq, PartialEq)]
enum RelationRankingClassification {
    TermIdentity,
    TypeIdentity,
    TrueSubtypingIdentity,
    ProperTrueSubtyping,
    IdentityConvertibility,
    TrueSubtypeConvertibility,
    Deferred,
}

impl RelationRankingView<'_> {
    pub(crate) fn proves_term_identity(&self) -> bool {
        matches!(
            self.classification,
            RelationRankingClassification::TermIdentity
        )
    }

    pub(crate) fn proves_type_identity(&self) -> bool {
        matches!(
            self.classification,
            RelationRankingClassification::TypeIdentity
        )
    }

    pub(crate) fn proves_true_subtyping_identity(&self) -> bool {
        matches!(
            self.classification,
            RelationRankingClassification::TrueSubtypingIdentity
        )
    }

    pub(crate) fn proves_proper_true_subtyping(&self) -> bool {
        matches!(
            self.classification,
            RelationRankingClassification::ProperTrueSubtyping
        )
    }

    pub(crate) fn proves_identity_convertibility(&self) -> bool {
        matches!(
            self.classification,
            RelationRankingClassification::IdentityConvertibility
        )
    }

    pub(crate) fn proves_true_subtype_convertibility(&self) -> bool {
        matches!(
            self.classification,
            RelationRankingClassification::TrueSubtypeConvertibility
        )
    }

    pub(crate) fn is_deferred(&self) -> bool {
        matches!(self.classification, RelationRankingClassification::Deferred)
    }
}

trait ProvenRelationRanking {
    fn ranking_classification(&self) -> RelationRankingClassification;
}

/// One viable probe with inseparable evidence and commit authority.
pub(crate) struct ViableRelationProbe<Proven, Deferred> {
    ranking_classification: RelationRankingClassification,
    parent_facing_evidence: Option<ParentFacingRelationEvidence<Proven, Deferred>>,
    transaction: WorldTransaction,
}

impl<Proven, Deferred> ViableRelationProbe<Proven, Deferred> {
    pub(crate) fn ranking(&self) -> RelationRankingView<'_> {
        RelationRankingView {
            classification: &self.ranking_classification,
        }
    }

    pub(crate) fn commit(
        &mut self,
        parent: &mut InferenceWorldState,
        types: &TypeStore,
    ) -> Result<CommittedRelationEvidence<Proven, Deferred>, SolverError> {
        parent.commit_world(types, &mut self.transaction)?;
        let evidence = self
            .parent_facing_evidence
            .take()
            .expect("a successful first commit owns parent-facing evidence");
        Ok(match evidence {
            ParentFacingRelationEvidence::Proven(evidence) => {
                CommittedRelationEvidence::Proven(evidence)
            }
            ParentFacingRelationEvidence::Deferred(evidence) => {
                CommittedRelationEvidence::Deferred(evidence)
            }
        })
    }
}

/// A probe either keeps one committable positive result or no transaction.
pub(crate) enum RelationProbeOutcome<Proven, Deferred> {
    Viable(Box<ViableRelationProbe<Proven, Deferred>>),
    Refuted,
    Indeterminate,
    Poisoned,
}

/// Proof that two compile-time terms have semantic identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TermIdentityEvidence {
    Ground(CompileTimeTerm),
    Reflexive,
}

impl ProvenRelationRanking for TermIdentityEvidence {
    fn ranking_classification(&self) -> RelationRankingClassification {
        RelationRankingClassification::TermIdentity
    }
}

/// Which ordered operand owns a deferred relation constraint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConstrainedRelationOperand {
    Left,
    Right,
}

/// The polarity used to store a directional relation bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RelationBoundPolarity {
    Lower,
    Upper,
}

/// Evidence that one term-identity obligation was installed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TermIdentityObligation {
    left: SolverTermID,
    right: SolverTermID,
    constrained: ConstrainedRelationOperand,
}

impl TermIdentityObligation {
    pub(crate) fn left(self) -> SolverTermID {
        self.left
    }

    pub(crate) fn right(self) -> SolverTermID {
        self.right
    }

    pub(crate) fn constrained_operand(self) -> ConstrainedRelationOperand {
        self.constrained
    }
}

/// Proof that two type-valued terms denote one semantic type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeIdentityEvidence {
    Ground(TypeIdentityWitness),
    Reflexive,
}

impl ProvenRelationRanking for TypeIdentityEvidence {
    fn ranking_classification(&self) -> RelationRankingClassification {
        RelationRankingClassification::TypeIdentity
    }
}

/// Evidence that one type-identity obligation was installed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeIdentityObligation {
    left: SolverTermID,
    right: SolverTermID,
    constrained: ConstrainedRelationOperand,
}

impl TypeIdentityObligation {
    pub(crate) fn left(self) -> SolverTermID {
        self.left
    }

    pub(crate) fn right(self) -> SolverTermID {
        self.right
    }

    pub(crate) fn constrained_operand(self) -> ConstrainedRelationOperand {
        self.constrained
    }
}

/// Positive evidence for identity or proper true subtyping.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TrueSubtypingEvidence {
    Identity(TypeIdentityEvidence),
    ProperSubtype(TrueSubtypeWitness),
}

impl ProvenRelationRanking for TrueSubtypingEvidence {
    fn ranking_classification(&self) -> RelationRankingClassification {
        match self {
            Self::Identity(_) => RelationRankingClassification::TrueSubtypingIdentity,
            Self::ProperSubtype(_) => RelationRankingClassification::ProperTrueSubtyping,
        }
    }
}

/// Evidence that one directional true-subtyping obligation was installed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TrueSubtypingObligation {
    subtype: SolverTermID,
    supertype: SolverTermID,
    constrained: ConstrainedRelationOperand,
    polarity: RelationBoundPolarity,
}

impl TrueSubtypingObligation {
    pub(crate) fn subtype(self) -> SolverTermID {
        self.subtype
    }

    pub(crate) fn supertype(self) -> SolverTermID {
        self.supertype
    }

    pub(crate) fn constrained_operand(self) -> ConstrainedRelationOperand {
        self.constrained
    }

    pub(crate) fn polarity(self) -> RelationBoundPolarity {
        self.polarity
    }
}

/// Positive convertibility evidence, including its underlying semantic reason.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TypeConvertibilityEvidence {
    Ground(TypeConvertibilityWitness),
    Reflexive,
}

impl TypeConvertibilityEvidence {
    /// Returns evidence that is already durable enough for checked HIR.
    pub(crate) fn durable_witness(&self) -> Option<&TypeConvertibilityWitness> {
        match self {
            Self::Ground(witness) => Some(witness),
            Self::Reflexive => None,
        }
    }
}

impl ProvenRelationRanking for TypeConvertibilityEvidence {
    fn ranking_classification(&self) -> RelationRankingClassification {
        match self {
            Self::Ground(TypeConvertibilityWitness::Identity(_)) | Self::Reflexive => {
                RelationRankingClassification::IdentityConvertibility
            }
            Self::Ground(TypeConvertibilityWitness::TrueSubtype(_)) => {
                RelationRankingClassification::TrueSubtypeConvertibility
            }
            Self::Ground(TypeConvertibilityWitness::UserDefined(_)) => {
                unreachable!("user-defined conversion evidence never enters solver relations")
            }
        }
    }
}

/// Evidence that one directional convertibility obligation was installed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TypeConvertibilityObligation {
    source: SolverTermID,
    destination: SolverTermID,
    constrained: ConstrainedRelationOperand,
    polarity: RelationBoundPolarity,
}

impl TypeConvertibilityObligation {
    pub(crate) fn source(self) -> SolverTermID {
        self.source
    }

    pub(crate) fn destination(self) -> SolverTermID {
        self.destination
    }

    pub(crate) fn constrained_operand(self) -> ConstrainedRelationOperand {
        self.constrained
    }

    pub(crate) fn polarity(self) -> RelationBoundPolarity {
        self.polarity
    }
}

/// Future ground evidence that a subject satisfies a protocol proposition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConformanceEvidence {}

impl ProvenRelationRanking for ConformanceEvidence {
    fn ranking_classification(&self) -> RelationRankingClassification {
        match *self {}
    }
}

/// Evidence that one flexible conformance request was installed distinctly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ConformanceObligation {
    request: ConformanceRequest,
}

impl ConformanceObligation {
    pub(crate) fn request(self) -> ConformanceRequest {
        self.request
    }
}

/// A solver-local request pairing a subject with an interface specialization.
///
/// This flexible pair is deliberately not a durable
/// [`crate::ProtocolPropositionID`]. Its terms may still contain existential
/// variables and can become a canonical protocol proposition only after every
/// argument is grounded.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ConformanceRequest {
    subject: SolverTermID,
    interface_term: SolverTermID,
}

impl ConformanceRequest {
    pub(crate) fn subject(self) -> SolverTermID {
        self.subject
    }

    pub(crate) fn interface_term(self) -> SolverTermID {
        self.interface_term
    }
}

/// Result of validating the subject category before articulating conformance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConformanceRequestConstruction {
    Ready(ConformanceRequest),
    Indeterminate,
    Poisoned,
}

/// Separates knowledge about a term's category from knowledge of its value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RelationTypeKnowledge {
    /// The endpoint is a known type or its classifier contains only types.
    DefinitelyTypeValued(GroundTypeKnowledge),
    /// The classifier admits types, but the flexible value may denote another category.
    AdmissibleTypeTarget(GroundTypeKnowledge),
    CategoryIndeterminate,
    CategoryPoisoned,
}

/// Whether one relation endpoint already denotes a type or may be refined to one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RelationTypeCategory {
    DefinitelyTypeValued,
    AdmissibleTypeTarget,
}

/// Type knowledge retained together with the endpoint's refinement role.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ComparableRelationTypeKnowledge {
    value: GroundTypeKnowledge,
    category: RelationTypeCategory,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RelationTypePairCategoryKnowledge {
    Comparable,
    CategoryIndeterminate,
    CategoryPoisoned,
}

/// The independently classified endpoints of a proposed type relation.
///
/// Keeping the endpoint knowledge in a uniform product avoids hiding the
/// definite/admissible distinction while also avoiding a sum whose successful
/// variant dwarfs its category-only variants.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RelationTypePairKnowledge {
    left: RelationTypeKnowledge,
    right: RelationTypeKnowledge,
}

impl RelationTypePairKnowledge {
    fn category(self) -> RelationTypePairCategoryKnowledge {
        match (self.left, self.right) {
            (RelationTypeKnowledge::CategoryIndeterminate, _)
            | (_, RelationTypeKnowledge::CategoryIndeterminate) => {
                RelationTypePairCategoryKnowledge::CategoryIndeterminate
            }
            (RelationTypeKnowledge::CategoryPoisoned, _)
            | (_, RelationTypeKnowledge::CategoryPoisoned) => {
                RelationTypePairCategoryKnowledge::CategoryPoisoned
            }
            _ => RelationTypePairCategoryKnowledge::Comparable,
        }
    }

    fn comparable_endpoints(
        self,
    ) -> (
        ComparableRelationTypeKnowledge,
        ComparableRelationTypeKnowledge,
    ) {
        let classify = |knowledge| match knowledge {
            RelationTypeKnowledge::DefinitelyTypeValued(value) => ComparableRelationTypeKnowledge {
                value,
                category: RelationTypeCategory::DefinitelyTypeValued,
            },
            RelationTypeKnowledge::AdmissibleTypeTarget(value) => ComparableRelationTypeKnowledge {
                value,
                category: RelationTypeCategory::AdmissibleTypeTarget,
            },
            RelationTypeKnowledge::CategoryIndeterminate
            | RelationTypeKnowledge::CategoryPoisoned => {
                unreachable!("category-only outcomes must be handled before comparison")
            }
        };
        (classify(self.left), classify(self.right))
    }
}

impl InferenceWorldState {
    pub(crate) fn conformance_request(
        &self,
        types: &TypeStore,
        subject: SolverTermID,
        interface_term: SolverTermID,
    ) -> Result<ConformanceRequestConstruction, SolverError> {
        let subject_knowledge = self.relation_type_knowledge(types, subject)?;
        self.current_ground_term_knowledge(types, interface_term)?;
        Ok(match subject_knowledge {
            RelationTypeKnowledge::DefinitelyTypeValued(_)
            | RelationTypeKnowledge::AdmissibleTypeTarget(_) => {
                ConformanceRequestConstruction::Ready(ConformanceRequest {
                    subject,
                    interface_term,
                })
            }
            RelationTypeKnowledge::CategoryIndeterminate => {
                ConformanceRequestConstruction::Indeterminate
            }
            RelationTypeKnowledge::CategoryPoisoned => ConformanceRequestConstruction::Poisoned,
        })
    }

    pub(crate) fn enforce_term_identity(
        &mut self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<RelationEnforcement<TermIdentityEvidence, TermIdentityObligation>, SolverError>
    {
        let left_knowledge = self.current_ground_term_knowledge(types, left)?;
        let right_knowledge = self.current_ground_term_knowledge(types, right)?;
        if Self::term_pair_is_poisoned(left_knowledge, right_knowledge) {
            self.recover_poisoned_direct_variables([left, right])?;
            return Ok(RelationEnforcement::Poisoned);
        }
        if let (GroundTermKnowledge::Known(left), GroundTermKnowledge::Known(right)) =
            (left_knowledge, right_knowledge)
        {
            return Ok(if left == right {
                RelationEnforcement::Proven(TermIdentityEvidence::Ground(left))
            } else if matches!(left, CompileTimeTerm::Concrete(_))
                && matches!(right, CompileTimeTerm::Concrete(_))
            {
                RelationEnforcement::Refuted
            } else {
                RelationEnforcement::Indeterminate
            });
        }
        if left == right {
            return Ok(RelationEnforcement::Proven(TermIdentityEvidence::Reflexive));
        }
        Ok(
            match self.defer_term_identity(types, left, right, origin)? {
                Some(obligation) => RelationEnforcement::Deferred(obligation),
                None => RelationEnforcement::Indeterminate,
            },
        )
    }

    pub(crate) fn probe_term_identity(
        &self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<RelationProbeOutcome<TermIdentityEvidence, TermIdentityObligation>, SolverError>
    {
        self.probe_binary_relation(
            types,
            left,
            right,
            |child, child_left, child_right| {
                child.enforce_term_identity(types, child_left, child_right, origin)
            },
            |obligation| TermIdentityObligation {
                left,
                right,
                constrained: obligation.constrained,
            },
        )
    }

    pub(crate) fn enforce_type_identity(
        &mut self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<RelationEnforcement<TypeIdentityEvidence, TypeIdentityObligation>, SolverError>
    {
        let pair_knowledge = self.relation_type_pair_knowledge(types, left, right)?;
        match pair_knowledge.category() {
            RelationTypePairCategoryKnowledge::Comparable => {}
            RelationTypePairCategoryKnowledge::CategoryIndeterminate => {
                return Ok(RelationEnforcement::Indeterminate);
            }
            RelationTypePairCategoryKnowledge::CategoryPoisoned => {
                self.recover_poisoned_direct_variables([left, right])?;
                return Ok(RelationEnforcement::Poisoned);
            }
        }
        let (left_endpoint, right_endpoint) = pair_knowledge.comparable_endpoints();
        let left_knowledge = left_endpoint.value;
        let right_knowledge = right_endpoint.value;
        if Self::type_pair_is_poisoned(left_knowledge, right_knowledge) {
            self.recover_poisoned_direct_variables([left, right])?;
            return Ok(RelationEnforcement::Poisoned);
        }
        if let (GroundTypeKnowledge::Known(left), GroundTypeKnowledge::Known(right)) =
            (left_knowledge, right_knowledge)
        {
            return Ok(match types.classify_true_subtyping(left, right)? {
                TrueSubtypeRelation::Identity(witness) => {
                    RelationEnforcement::Proven(TypeIdentityEvidence::Ground(witness))
                }
                TrueSubtypeRelation::ProperSubtype(_) | TrueSubtypeRelation::Unrelated => {
                    RelationEnforcement::Refuted
                }
                TrueSubtypeRelation::Poisoned => RelationEnforcement::Poisoned,
            });
        }
        if left == right
            && left_endpoint.category == RelationTypeCategory::DefinitelyTypeValued
            && right_endpoint.category == RelationTypeCategory::DefinitelyTypeValued
        {
            return Ok(RelationEnforcement::Proven(TypeIdentityEvidence::Reflexive));
        }
        Ok(
            match self.defer_type_identity(
                types,
                left,
                left_endpoint.category,
                right,
                right_endpoint.category,
                origin,
            )? {
                Some(obligation) => RelationEnforcement::Deferred(obligation),
                None => RelationEnforcement::Indeterminate,
            },
        )
    }

    pub(crate) fn probe_type_identity(
        &self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<RelationProbeOutcome<TypeIdentityEvidence, TypeIdentityObligation>, SolverError>
    {
        self.probe_binary_relation(
            types,
            left,
            right,
            |child, child_left, child_right| {
                child.enforce_type_identity(types, child_left, child_right, origin)
            },
            |obligation| TypeIdentityObligation {
                left,
                right,
                constrained: obligation.constrained,
            },
        )
    }

    pub(crate) fn enforce_true_subtyping(
        &mut self,
        types: &TypeStore,
        subtype: SolverTermID,
        supertype: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<RelationEnforcement<TrueSubtypingEvidence, TrueSubtypingObligation>, SolverError>
    {
        let pair_knowledge = self.relation_type_pair_knowledge(types, subtype, supertype)?;
        match pair_knowledge.category() {
            RelationTypePairCategoryKnowledge::Comparable => {}
            RelationTypePairCategoryKnowledge::CategoryIndeterminate => {
                return Ok(RelationEnforcement::Indeterminate);
            }
            RelationTypePairCategoryKnowledge::CategoryPoisoned => {
                self.recover_poisoned_direct_variables([subtype, supertype])?;
                return Ok(RelationEnforcement::Poisoned);
            }
        }
        let (subtype_endpoint, supertype_endpoint) = pair_knowledge.comparable_endpoints();
        let subtype_knowledge = subtype_endpoint.value;
        let supertype_knowledge = supertype_endpoint.value;
        if Self::type_pair_is_poisoned(subtype_knowledge, supertype_knowledge) {
            self.recover_poisoned_direct_variables([subtype, supertype])?;
            return Ok(RelationEnforcement::Poisoned);
        }
        if let (GroundTypeKnowledge::Known(subtype), GroundTypeKnowledge::Known(supertype)) =
            (subtype_knowledge, supertype_knowledge)
        {
            return Ok(match types.classify_true_subtyping(subtype, supertype)? {
                TrueSubtypeRelation::Identity(witness) => RelationEnforcement::Proven(
                    TrueSubtypingEvidence::Identity(TypeIdentityEvidence::Ground(witness)),
                ),
                TrueSubtypeRelation::ProperSubtype(witness) => {
                    RelationEnforcement::Proven(TrueSubtypingEvidence::ProperSubtype(witness))
                }
                TrueSubtypeRelation::Unrelated
                    if checked_type_is_symbolic(subtype) || checked_type_is_symbolic(supertype) =>
                {
                    RelationEnforcement::Indeterminate
                }
                TrueSubtypeRelation::Unrelated => RelationEnforcement::Refuted,
                TrueSubtypeRelation::Poisoned => RelationEnforcement::Poisoned,
            });
        }
        if subtype == supertype
            && subtype_endpoint.category == RelationTypeCategory::DefinitelyTypeValued
            && supertype_endpoint.category == RelationTypeCategory::DefinitelyTypeValued
        {
            return Ok(RelationEnforcement::Proven(
                TrueSubtypingEvidence::Identity(TypeIdentityEvidence::Reflexive),
            ));
        }
        Ok(
            match self.defer_true_subtyping(
                types,
                subtype,
                subtype_endpoint.category,
                supertype,
                supertype_endpoint.category,
                origin,
            )? {
                Some(obligation) => RelationEnforcement::Deferred(obligation),
                None => RelationEnforcement::Indeterminate,
            },
        )
    }

    pub(crate) fn probe_true_subtyping(
        &self,
        types: &TypeStore,
        subtype: SolverTermID,
        supertype: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<RelationProbeOutcome<TrueSubtypingEvidence, TrueSubtypingObligation>, SolverError>
    {
        self.probe_binary_relation(
            types,
            subtype,
            supertype,
            |child, child_subtype, child_supertype| {
                child.enforce_true_subtyping(types, child_subtype, child_supertype, origin)
            },
            |obligation| TrueSubtypingObligation {
                subtype,
                supertype,
                constrained: obligation.constrained,
                polarity: obligation.polarity,
            },
        )
    }

    pub(crate) fn enforce_type_convertibility(
        &mut self,
        types: &TypeStore,
        source: SolverTermID,
        destination: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<
        RelationEnforcement<TypeConvertibilityEvidence, TypeConvertibilityObligation>,
        SolverError,
    > {
        let pair_knowledge = self.relation_type_pair_knowledge(types, source, destination)?;
        match pair_knowledge.category() {
            RelationTypePairCategoryKnowledge::Comparable => {}
            RelationTypePairCategoryKnowledge::CategoryIndeterminate => {
                return Ok(RelationEnforcement::Indeterminate);
            }
            RelationTypePairCategoryKnowledge::CategoryPoisoned => {
                self.recover_poisoned_direct_variables([source, destination])?;
                return Ok(RelationEnforcement::Poisoned);
            }
        }
        let (source_endpoint, destination_endpoint) = pair_knowledge.comparable_endpoints();
        let source_knowledge = source_endpoint.value;
        let destination_knowledge = destination_endpoint.value;
        if Self::type_pair_is_poisoned(source_knowledge, destination_knowledge) {
            self.recover_poisoned_direct_variables([source, destination])?;
            return Ok(RelationEnforcement::Poisoned);
        }
        if let (GroundTypeKnowledge::Known(source), GroundTypeKnowledge::Known(destination)) =
            (source_knowledge, destination_knowledge)
        {
            return self.enforce_checked_type_convertibility(types, source, destination);
        }
        if source == destination
            && source_endpoint.category == RelationTypeCategory::DefinitelyTypeValued
            && destination_endpoint.category == RelationTypeCategory::DefinitelyTypeValued
        {
            return Ok(RelationEnforcement::Proven(
                TypeConvertibilityEvidence::Reflexive,
            ));
        }
        Ok(
            match self.defer_type_convertibility(
                types,
                source,
                source_endpoint.category,
                destination,
                destination_endpoint.category,
                origin,
            )? {
                Some(obligation) => RelationEnforcement::Deferred(obligation),
                None => RelationEnforcement::Indeterminate,
            },
        )
    }

    /// Enforces already-checked ground type convertibility without arena work.
    pub(crate) fn enforce_checked_type_convertibility(
        &self,
        types: &TypeStore,
        source: CheckedTypeTerm,
        destination: CheckedTypeTerm,
    ) -> Result<
        RelationEnforcement<TypeConvertibilityEvidence, TypeConvertibilityObligation>,
        SolverError,
    > {
        self.validate_semantic_owner(types)?;
        enforce_checked_type_convertibility(types, source, destination)
    }

    pub(crate) fn probe_type_convertibility(
        &self,
        types: &TypeStore,
        source: SolverTermID,
        destination: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<
        RelationProbeOutcome<TypeConvertibilityEvidence, TypeConvertibilityObligation>,
        SolverError,
    > {
        self.probe_binary_relation(
            types,
            source,
            destination,
            |child, child_source, child_destination| {
                child.enforce_type_convertibility(types, child_source, child_destination, origin)
            },
            |obligation| TypeConvertibilityObligation {
                source,
                destination,
                constrained: obligation.constrained,
                polarity: obligation.polarity,
            },
        )
    }

    pub(crate) fn enforce_conformance(
        &mut self,
        types: &TypeStore,
        request: ConformanceRequest,
        origin: InferenceOrigin,
    ) -> Result<RelationEnforcement<ConformanceEvidence, ConformanceObligation>, SolverError> {
        let subject_knowledge = self.relation_type_knowledge(types, request.subject)?;
        let interface_knowledge =
            self.current_ground_term_knowledge(types, request.interface_term)?;
        let subject_knowledge = match subject_knowledge {
            RelationTypeKnowledge::DefinitelyTypeValued(knowledge)
            | RelationTypeKnowledge::AdmissibleTypeTarget(knowledge) => knowledge,
            RelationTypeKnowledge::CategoryIndeterminate => {
                return Ok(RelationEnforcement::Indeterminate);
            }
            RelationTypeKnowledge::CategoryPoisoned => {
                self.recover_poisoned_direct_variables([request.subject, request.interface_term])?;
                return Ok(RelationEnforcement::Poisoned);
            }
        };
        if matches!(subject_knowledge, GroundTypeKnowledge::Poisoned)
            || matches!(interface_knowledge, GroundTermKnowledge::Poisoned)
        {
            self.recover_poisoned_direct_variables([request.subject, request.interface_term])?;
            return Ok(RelationEnforcement::Poisoned);
        }
        let Some(subject) = self.unresolved_direct_variable(request.subject)? else {
            // Concrete witness lookup belongs to the protocol subsystem in later implementation.
            return Ok(RelationEnforcement::Indeterminate);
        };
        if !self.endpoint_is_visible_to(request.interface_term, subject)? {
            return Ok(RelationEnforcement::Indeterminate);
        }
        self.require_conformance(types, subject, request.interface_term, origin)?;
        Ok(RelationEnforcement::Deferred(ConformanceObligation {
            request,
        }))
    }

    pub(crate) fn probe_conformance(
        &self,
        types: &TypeStore,
        request: ConformanceRequest,
        origin: InferenceOrigin,
    ) -> Result<RelationProbeOutcome<ConformanceEvidence, ConformanceObligation>, SolverError> {
        self.probe_binary_relation(
            types,
            request.subject,
            request.interface_term,
            |child, child_subject, child_interface_term| {
                child.enforce_conformance(
                    types,
                    ConformanceRequest {
                        subject: child_subject,
                        interface_term: child_interface_term,
                    },
                    origin,
                )
            },
            |_| ConformanceObligation { request },
        )
    }

    fn relation_type_knowledge(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<RelationTypeKnowledge, SolverError> {
        if let SolverTermKind::Ground(value) = &self.term(term)?.kind {
            return match types.project_type_term(*value) {
                Ok(type_term) if types.is_error(type_term) => Ok(
                    RelationTypeKnowledge::DefinitelyTypeValued(GroundTypeKnowledge::Poisoned),
                ),
                Ok(type_term) => Ok(RelationTypeKnowledge::DefinitelyTypeValued(
                    GroundTypeKnowledge::Known(type_term),
                )),
                Err(_) => Err(SolverError::NotTypeValued { term }),
            };
        }

        let checked_type = self.checked_type(term)?;
        match self.current_ground_type_term_knowledge(types, checked_type)? {
            GroundTypeKnowledge::Known(classifier) => {
                let value_knowledge = self.current_ground_type_value_knowledge(types, term)?;
                if matches!(value_knowledge, GroundTypeKnowledge::NotTypeValued) {
                    return Err(SolverError::NotTypeValued { term });
                }

                match types.classify_true_subtyping(classifier, types.type_classifier())? {
                    TrueSubtypeRelation::Identity(_) | TrueSubtypeRelation::ProperSubtype(_) => {
                        Ok(RelationTypeKnowledge::DefinitelyTypeValued(value_knowledge))
                    }
                    TrueSubtypeRelation::Poisoned => Ok(RelationTypeKnowledge::CategoryPoisoned),
                    TrueSubtypeRelation::Unrelated => {
                        match types.classify_true_subtyping(types.type_classifier(), classifier)? {
                            TrueSubtypeRelation::Identity(_)
                            | TrueSubtypeRelation::ProperSubtype(_)
                                if matches!(value_knowledge, GroundTypeKnowledge::Known(_)) =>
                            {
                                Ok(RelationTypeKnowledge::DefinitelyTypeValued(value_knowledge))
                            }
                            TrueSubtypeRelation::Identity(_)
                            | TrueSubtypeRelation::ProperSubtype(_) => {
                                Ok(RelationTypeKnowledge::AdmissibleTypeTarget(value_knowledge))
                            }
                            TrueSubtypeRelation::Unrelated => {
                                Err(SolverError::NotTypeValued { term })
                            }
                            TrueSubtypeRelation::Poisoned => {
                                Ok(RelationTypeKnowledge::CategoryPoisoned)
                            }
                        }
                    }
                }
            }
            GroundTypeKnowledge::Indeterminate => Ok(RelationTypeKnowledge::CategoryIndeterminate),
            GroundTypeKnowledge::Poisoned => Ok(RelationTypeKnowledge::CategoryPoisoned),
            GroundTypeKnowledge::NotTypeValued => Err(SolverError::NotTypeValued { term }),
        }
    }

    fn relation_type_pair_knowledge(
        &self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
    ) -> Result<RelationTypePairKnowledge, SolverError> {
        // Classify both endpoint categories before any poison recovery or
        // relation-specific mutation. In particular, a poisoned value cannot
        // disguise a statically non-type-valued endpoint.
        let left_knowledge = self.relation_type_knowledge(types, left)?;
        let right_knowledge = self.relation_type_knowledge(types, right)?;
        Ok(RelationTypePairKnowledge {
            left: left_knowledge,
            right: right_knowledge,
        })
    }

    fn term_pair_is_poisoned(left: GroundTermKnowledge, right: GroundTermKnowledge) -> bool {
        matches!(left, GroundTermKnowledge::Poisoned)
            || matches!(right, GroundTermKnowledge::Poisoned)
    }

    fn type_pair_is_poisoned(left: GroundTypeKnowledge, right: GroundTypeKnowledge) -> bool {
        matches!(left, GroundTypeKnowledge::Poisoned)
            || matches!(right, GroundTypeKnowledge::Poisoned)
    }

    fn unresolved_direct_variable(
        &self,
        term: SolverTermID,
    ) -> Result<Option<ExistentialVariableID>, SolverError> {
        let SolverTermKind::Existential(variable) = &self.term(term)?.kind else {
            return Ok(None);
        };
        Ok((self.variable(*variable)?.state == ExistentialState::Unsolved).then_some(*variable))
    }

    fn recover_poisoned_direct_variables(
        &mut self,
        terms: [SolverTermID; 2],
    ) -> Result<(), SolverError> {
        let first = self.unresolved_direct_variable(terms[0])?;
        let second = self.unresolved_direct_variable(terms[1])?;
        if let Some(variable) = first {
            self.poison(variable)?;
        }
        if let Some(variable) = second.filter(|variable| Some(*variable) != first) {
            self.poison(variable)?;
        }
        Ok(())
    }

    fn endpoint_is_visible_to(
        &self,
        endpoint: SolverTermID,
        target: ExistentialVariableID,
    ) -> Result<bool, SolverError> {
        for referenced in self.term_references(endpoint)? {
            if referenced == target || !self.variable_is_visible_to(referenced, target)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn defer_term_identity(
        &mut self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<Option<TermIdentityObligation>, SolverError> {
        if let Some(variable) = self.unresolved_direct_variable(left)? {
            if self.endpoint_is_visible_to(right, variable)? {
                self.require_value_equality(types, variable, right, origin)?;
                return Ok(Some(TermIdentityObligation {
                    left,
                    right,
                    constrained: ConstrainedRelationOperand::Left,
                }));
            }
        }
        if let Some(variable) = self.unresolved_direct_variable(right)? {
            if self.endpoint_is_visible_to(left, variable)? {
                self.require_value_equality(types, variable, left, origin)?;
                return Ok(Some(TermIdentityObligation {
                    left,
                    right,
                    constrained: ConstrainedRelationOperand::Right,
                }));
            }
        }
        Ok(None)
    }

    fn defer_type_identity(
        &mut self,
        types: &TypeStore,
        left: SolverTermID,
        left_category: RelationTypeCategory,
        right: SolverTermID,
        right_category: RelationTypeCategory,
        origin: InferenceOrigin,
    ) -> Result<Option<TypeIdentityObligation>, SolverError> {
        // A broad universe classifier makes a variable a legal refinement
        // target, but does not prove that the variable already denotes a type.
        // Only a definite opposite operand may therefore become the stored
        // bound endpoint.
        if right_category == RelationTypeCategory::DefinitelyTypeValued {
            if let Some(variable) = self.unresolved_direct_variable(left)? {
                if self.endpoint_is_visible_to(right, variable)? {
                    self.require_type_identity(types, variable, right, origin)?;
                    return Ok(Some(TypeIdentityObligation {
                        left,
                        right,
                        constrained: ConstrainedRelationOperand::Left,
                    }));
                }
            }
        }
        if left_category == RelationTypeCategory::DefinitelyTypeValued {
            if let Some(variable) = self.unresolved_direct_variable(right)? {
                if self.endpoint_is_visible_to(left, variable)? {
                    self.require_type_identity(types, variable, left, origin)?;
                    return Ok(Some(TypeIdentityObligation {
                        left,
                        right,
                        constrained: ConstrainedRelationOperand::Right,
                    }));
                }
            }
        }
        Ok(None)
    }

    fn defer_true_subtyping(
        &mut self,
        types: &TypeStore,
        subtype: SolverTermID,
        subtype_category: RelationTypeCategory,
        supertype: SolverTermID,
        supertype_category: RelationTypeCategory,
        origin: InferenceOrigin,
    ) -> Result<Option<TrueSubtypingObligation>, SolverError> {
        if supertype_category == RelationTypeCategory::DefinitelyTypeValued {
            if let Some(variable) = self.unresolved_direct_variable(subtype)? {
                if self.endpoint_is_visible_to(supertype, variable)? {
                    self.require_true_subtype_upper_bound(types, variable, supertype, origin)?;
                    return Ok(Some(TrueSubtypingObligation {
                        subtype,
                        supertype,
                        constrained: ConstrainedRelationOperand::Left,
                        polarity: RelationBoundPolarity::Upper,
                    }));
                }
            }
        }
        if subtype_category == RelationTypeCategory::DefinitelyTypeValued {
            if let Some(variable) = self.unresolved_direct_variable(supertype)? {
                if self.endpoint_is_visible_to(subtype, variable)? {
                    self.require_true_subtype_lower_bound(types, variable, subtype, origin)?;
                    return Ok(Some(TrueSubtypingObligation {
                        subtype,
                        supertype,
                        constrained: ConstrainedRelationOperand::Right,
                        polarity: RelationBoundPolarity::Lower,
                    }));
                }
            }
        }
        Ok(None)
    }

    fn defer_type_convertibility(
        &mut self,
        types: &TypeStore,
        source: SolverTermID,
        source_category: RelationTypeCategory,
        destination: SolverTermID,
        destination_category: RelationTypeCategory,
        origin: InferenceOrigin,
    ) -> Result<Option<TypeConvertibilityObligation>, SolverError> {
        if destination_category == RelationTypeCategory::DefinitelyTypeValued {
            if let Some(variable) = self.unresolved_direct_variable(source)? {
                if self.endpoint_is_visible_to(destination, variable)? {
                    self.require_convertible_upper_bound(types, variable, destination, origin)?;
                    return Ok(Some(TypeConvertibilityObligation {
                        source,
                        destination,
                        constrained: ConstrainedRelationOperand::Left,
                        polarity: RelationBoundPolarity::Upper,
                    }));
                }
            }
        }
        if source_category == RelationTypeCategory::DefinitelyTypeValued {
            if let Some(variable) = self.unresolved_direct_variable(destination)? {
                if self.endpoint_is_visible_to(source, variable)? {
                    self.require_convertible_lower_bound(types, variable, source, origin)?;
                    return Ok(Some(TypeConvertibilityObligation {
                        source,
                        destination,
                        constrained: ConstrainedRelationOperand::Right,
                        polarity: RelationBoundPolarity::Lower,
                    }));
                }
            }
        }
        Ok(None)
    }

    fn probe_binary_relation<Proven: ProvenRelationRanking, Deferred>(
        &self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        enforce: impl FnOnce(
            &mut InferenceWorldState,
            SolverTermID,
            SolverTermID,
        ) -> Result<RelationEnforcement<Proven, Deferred>, SolverError>,
        parent_facing: impl FnOnce(&Deferred) -> Deferred,
    ) -> Result<RelationProbeOutcome<Proven, Deferred>, SolverError> {
        let mut child = self.child_world();
        let child_left = child.parent_term(left)?;
        let child_right = child.parent_term(right)?;
        let (ranking_classification, parent_facing_evidence) =
            match enforce(&mut child, child_left, child_right)? {
                RelationEnforcement::Proven(evidence) => {
                    let classification = evidence.ranking_classification();
                    (
                        classification,
                        Some(ParentFacingRelationEvidence::Proven(evidence)),
                    )
                }
                RelationEnforcement::Deferred(evidence) => (
                    RelationRankingClassification::Deferred,
                    Some(ParentFacingRelationEvidence::Deferred(parent_facing(
                        &evidence,
                    ))),
                ),
                RelationEnforcement::Refuted => return Ok(RelationProbeOutcome::Refuted),
                RelationEnforcement::Indeterminate => {
                    return Ok(RelationProbeOutcome::Indeterminate);
                }
                RelationEnforcement::Poisoned => return Ok(RelationProbeOutcome::Poisoned),
            };
        let transaction = match child.finish(types) {
            Ok(transaction) => transaction,
            Err(SolverError::ContradictoryBounds(_)) => {
                return Ok(RelationProbeOutcome::Refuted);
            }
            Err(error) => return Err(error),
        };
        Ok(RelationProbeOutcome::Viable(Box::new(
            ViableRelationProbe {
                ranking_classification,
                parent_facing_evidence,
                transaction,
            },
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CompileTimeTerm, DeclContentID, DeclRef, SemanticProgramID, SubstitutionEnvironmentID,
        UniverseLevel,
    };

    use super::super::{ExistentialState, InferenceIsland, SolutionPreference};

    fn types() -> TypeStore {
        TypeStore::new(SemanticProgramID::fresh())
    }

    fn origin() -> InferenceOrigin {
        InferenceOrigin::synthetic()
    }

    fn constraint_count(
        solver: &InferenceWorldState,
        variable: super::super::ExistentialVariableID,
    ) -> usize {
        let bounds = &solver.variable(variable).unwrap().bounds;
        bounds.value_equalities.len()
            + bounds.type_identities.len()
            + bounds.true_subtyping.lower.len()
            + bounds.true_subtyping.upper.len()
            + bounds.convertibility.lower.len()
            + bounds.convertibility.upper.len()
            + bounds.conformances.len()
    }

    struct MixedCategoryPair {
        definite: super::super::ExistentialVariableID,
        definite_term: SolverTermID,
        admissible: super::super::ExistentialVariableID,
        admissible_term: SolverTermID,
    }

    fn introduce_mixed_category_pair(
        solver: &mut InferenceWorldState,
        types: &TypeStore,
        definite_first: bool,
    ) -> MixedCategoryPair {
        let definite_classifier = solver.ground_type(types, types.type_classifier()).unwrap();
        let admissible_classifier = solver
            .ground_type(types, types.universe(UniverseLevel::new(2)))
            .unwrap();
        let introduce_definite = |solver: &mut InferenceWorldState| {
            solver
                .introduce_existential(definite_classifier, SolutionPreference::Least, origin())
                .unwrap()
        };
        let introduce_admissible = |solver: &mut InferenceWorldState| {
            solver
                .introduce_existential(admissible_classifier, SolutionPreference::Least, origin())
                .unwrap()
        };
        let (definite, admissible) = if definite_first {
            (introduce_definite(solver), introduce_admissible(solver))
        } else {
            let admissible = introduce_admissible(solver);
            let definite = introduce_definite(solver);
            (definite, admissible)
        };

        MixedCategoryPair {
            definite,
            definite_term: solver.existential_term(definite).unwrap(),
            admissible,
            admissible_term: solver.existential_term(admissible).unwrap(),
        }
    }

    #[test]
    fn ground_relations_preserve_typed_evidence_and_five_way_outcomes() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let one = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .unwrap();
        let another_one = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .unwrap();
        let two = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(2)),
                types.int32(),
            )
            .unwrap();
        let term_revision = solver.revision;
        assert_eq!(
            solver.enforce_term_identity(&types, one, another_one, origin()),
            Ok(RelationEnforcement::Proven(TermIdentityEvidence::Ground(
                CompileTimeTerm::Concrete(types.int32_value(1))
            )))
        );
        let RelationProbeOutcome::Viable(mut proven_probe) = solver
            .probe_term_identity(&types, one, another_one, origin())
            .unwrap()
        else {
            panic!("ground identity should yield a viable proven probe");
        };
        assert!(proven_probe.ranking().proves_term_identity());
        assert!(!proven_probe.ranking().is_deferred());
        let committed = proven_probe.commit(&mut solver, &types).unwrap();
        assert!(matches!(
            committed,
            CommittedRelationEvidence::Proven(TermIdentityEvidence::Ground(
                CompileTimeTerm::Concrete(_)
            ))
        ));
        assert!(matches!(
            solver.enforce_term_identity(&types, one, two, origin()),
            Ok(RelationEnforcement::Refuted)
        ));
        assert!(matches!(
            solver.probe_term_identity(&types, one, two, origin()),
            Ok(RelationProbeOutcome::Refuted)
        ));
        assert_eq!(solver.revision, term_revision);

        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .unwrap();
        let (same_type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .unwrap();
        let (universe_one, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .unwrap();
        let type_revision = solver.revision;
        assert!(matches!(
            solver.enforce_type_identity(&types, type_term, same_type_term, origin()),
            Ok(RelationEnforcement::Proven(TypeIdentityEvidence::Ground(_)))
        ));
        assert!(matches!(
            solver.enforce_type_identity(&types, type_term, universe_one, origin()),
            Ok(RelationEnforcement::Refuted)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, type_term, same_type_term, origin()),
            Ok(RelationEnforcement::Proven(
                TrueSubtypingEvidence::Identity(TypeIdentityEvidence::Ground(_))
            ))
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, type_term, universe_one, origin()),
            Ok(RelationEnforcement::Proven(
                TrueSubtypingEvidence::ProperSubtype(_)
            ))
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, universe_one, type_term, origin()),
            Ok(RelationEnforcement::Refuted)
        ));
        let RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(identity)) = solver
            .enforce_type_convertibility(&types, type_term, same_type_term, origin())
            .unwrap()
        else {
            panic!("ground identity should satisfy convertibility");
        };
        assert!(matches!(identity, TypeConvertibilityWitness::Identity(_)));
        let RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(witness)) = solver
            .enforce_type_convertibility(&types, type_term, universe_one, origin())
            .unwrap()
        else {
            panic!("ground true-subtype convertibility should be proven");
        };
        assert!(matches!(witness, TypeConvertibilityWitness::TrueSubtype(_)));

        let RelationProbeOutcome::Viable(type_identity_probe) = solver
            .probe_type_identity(&types, type_term, same_type_term, origin())
            .unwrap()
        else {
            panic!("ground type identity should be viable");
        };
        assert!(type_identity_probe.ranking().proves_type_identity());
        let RelationProbeOutcome::Viable(subtyping_identity_probe) = solver
            .probe_true_subtyping(&types, type_term, same_type_term, origin())
            .unwrap()
        else {
            panic!("ground subtype identity should be viable");
        };
        assert!(subtyping_identity_probe
            .ranking()
            .proves_true_subtyping_identity());
        let RelationProbeOutcome::Viable(proper_subtyping_probe) = solver
            .probe_true_subtyping(&types, type_term, universe_one, origin())
            .unwrap()
        else {
            panic!("ground proper subtyping should be viable");
        };
        assert!(proper_subtyping_probe
            .ranking()
            .proves_proper_true_subtyping());
        let RelationProbeOutcome::Viable(identity_convertibility_probe) = solver
            .probe_type_convertibility(&types, type_term, same_type_term, origin())
            .unwrap()
        else {
            panic!("ground identity convertibility should be viable");
        };
        assert!(identity_convertibility_probe
            .ranking()
            .proves_identity_convertibility());
        let RelationProbeOutcome::Viable(subtype_convertibility_probe) = solver
            .probe_type_convertibility(&types, type_term, universe_one, origin())
            .unwrap()
        else {
            panic!("ground true-subtype convertibility should be viable");
        };
        assert!(subtype_convertibility_probe
            .ranking()
            .proves_true_subtype_convertibility());

        let ConformanceRequestConstruction::Ready(request) = solver
            .conformance_request(&types, type_term, same_type_term)
            .unwrap()
        else {
            panic!("a type-valued subject should form a conformance request");
        };
        assert!(matches!(
            solver.enforce_conformance(&types, request, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert_eq!(request.subject(), type_term);
        assert_eq!(request.interface_term(), same_type_term);
        assert_eq!(solver.revision, type_revision);
    }

    #[test]
    fn term_identity_keeps_unnormalized_symbolic_comparisons_indeterminate() {
        let program = SemanticProgramID::fresh();
        let first_parameter = DeclRef::new(
            DeclContentID::new(program, 0),
            SubstitutionEnvironmentID::new(program, 0),
        );
        let second_parameter = DeclRef::new(
            DeclContentID::new(program, 1),
            SubstitutionEnvironmentID::new(program, 0),
        );
        let mut types = TypeStore::new(program);
        types
            .rigid_parameter_type(first_parameter, "T")
            .expect("T is registered as a type-valued rigid parameter");
        types
            .rigid_parameter_type(second_parameter, "U")
            .expect("U is registered as a type-valued rigid parameter");
        let mut solver = InferenceWorldState::new(&types);
        let first = solver
            .ground_term(
                &types,
                CompileTimeTerm::RigidParameter(first_parameter),
                types.type_classifier(),
            )
            .unwrap();
        let same_first = solver
            .ground_term(
                &types,
                CompileTimeTerm::RigidParameter(first_parameter),
                types.type_classifier(),
            )
            .unwrap();
        let second = solver
            .ground_term(
                &types,
                CompileTimeTerm::RigidParameter(second_parameter),
                types.type_classifier(),
            )
            .unwrap();

        assert!(matches!(
            solver.enforce_term_identity(&types, first, same_first, origin()),
            Ok(RelationEnforcement::Proven(TermIdentityEvidence::Ground(
                CompileTimeTerm::RigidParameter(parameter)
            ))) if parameter == first_parameter
        ));
        assert!(matches!(
            solver.enforce_term_identity(&types, first, second, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        let revision = solver.revision;
        assert!(matches!(
            solver.probe_term_identity(&types, first, second, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert_eq!(solver.revision, revision);
    }

    #[test]
    fn flexible_enforcement_uses_only_the_exact_relation_lane_and_polarity() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = solver.ground_type(&types, types.int32()).unwrap();
        let value = solver
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let value_term = solver.existential_term(value).unwrap();
        let seven = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(7)),
                types.int32(),
            )
            .unwrap();
        let RelationEnforcement::Deferred(value_obligation) = solver
            .enforce_term_identity(&types, value_term, seven, origin())
            .unwrap()
        else {
            panic!("flexible term identity should defer");
        };
        assert_eq!(value_obligation.left(), value_term);
        assert_eq!(value_obligation.right(), seven);
        assert_eq!(
            value_obligation.constrained_operand(),
            ConstrainedRelationOperand::Left
        );

        let classifier = solver.ground_type(&types, types.type_classifier()).unwrap();
        let variables = (0..6)
            .map(|_| {
                solver
                    .introduce_existential(classifier, SolutionPreference::Least, origin())
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let terms = variables
            .iter()
            .map(|variable| solver.existential_term(*variable).unwrap())
            .collect::<Vec<_>>();
        let (int, _) = solver.ground_type_value(&types, types.int()).unwrap();
        let RelationEnforcement::Deferred(identity) = solver
            .enforce_type_identity(&types, terms[0], int, origin())
            .unwrap()
        else {
            panic!("flexible type identity should defer");
        };
        assert_eq!(identity.left(), terms[0]);
        assert_eq!(identity.right(), int);
        assert_eq!(
            identity.constrained_operand(),
            ConstrainedRelationOperand::Left
        );

        let RelationEnforcement::Deferred(lower_subtyping) = solver
            .enforce_true_subtyping(&types, int, terms[1], origin())
            .unwrap()
        else {
            panic!("flexible supertype should receive a lower bound");
        };
        assert_eq!(lower_subtyping.subtype(), int);
        assert_eq!(lower_subtyping.supertype(), terms[1]);
        assert_eq!(
            lower_subtyping.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(lower_subtyping.polarity(), RelationBoundPolarity::Lower);

        let RelationEnforcement::Deferred(upper_subtyping) = solver
            .enforce_true_subtyping(&types, terms[2], int, origin())
            .unwrap()
        else {
            panic!("flexible subtype should receive an upper bound");
        };
        assert_eq!(upper_subtyping.subtype(), terms[2]);
        assert_eq!(upper_subtyping.supertype(), int);
        assert_eq!(
            upper_subtyping.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(upper_subtyping.polarity(), RelationBoundPolarity::Upper);

        let RelationEnforcement::Deferred(lower_convertibility) = solver
            .enforce_type_convertibility(&types, int, terms[3], origin())
            .unwrap()
        else {
            panic!("flexible destination should receive a lower bound");
        };
        assert_eq!(lower_convertibility.source(), int);
        assert_eq!(lower_convertibility.destination(), terms[3]);
        assert_eq!(
            lower_convertibility.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(
            lower_convertibility.polarity(),
            RelationBoundPolarity::Lower
        );

        let RelationEnforcement::Deferred(upper_convertibility) = solver
            .enforce_type_convertibility(&types, terms[4], int, origin())
            .unwrap()
        else {
            panic!("flexible source should receive an upper bound");
        };
        assert_eq!(upper_convertibility.source(), terms[4]);
        assert_eq!(upper_convertibility.destination(), int);
        assert_eq!(
            upper_convertibility.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(
            upper_convertibility.polarity(),
            RelationBoundPolarity::Upper
        );

        let ConformanceRequestConstruction::Ready(request) =
            solver.conformance_request(&types, terms[5], int).unwrap()
        else {
            panic!("a type-valued subject should form a conformance request");
        };
        let RelationEnforcement::Deferred(conformance) = solver
            .enforce_conformance(&types, request, origin())
            .unwrap()
        else {
            panic!("flexible conformance should defer");
        };
        assert_eq!(conformance.request(), request);

        assert_eq!(
            solver
                .variable(value)
                .unwrap()
                .bounds
                .value_equalities
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(variables[0])
                .unwrap()
                .bounds
                .type_identities
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(variables[1])
                .unwrap()
                .bounds
                .true_subtyping
                .lower
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(variables[2])
                .unwrap()
                .bounds
                .true_subtyping
                .upper
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(variables[3])
                .unwrap()
                .bounds
                .convertibility
                .lower
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(variables[4])
                .unwrap()
                .bounds
                .convertibility
                .upper
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(variables[5])
                .unwrap()
                .bounds
                .conformances
                .len(),
            1
        );
        for variable in std::iter::once(value).chain(variables.iter().copied()) {
            assert_eq!(constraint_count(&solver, variable), 1);
        }

        for variable in std::iter::once(value).chain(variables) {
            solver.poison(variable).unwrap();
        }
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn poisoned_enforcement_recovers_but_poisoned_probe_has_no_parent_effect() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let direct = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let probed = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let poisoned = parent.poisoned_term(int32_type).unwrap();
        let direct_term = parent.existential_term(direct).unwrap();
        assert!(matches!(
            parent.enforce_term_identity(&types, direct_term, poisoned, origin()),
            Ok(RelationEnforcement::Poisoned)
        ));
        assert_eq!(
            parent.variable(direct).unwrap().state,
            ExistentialState::Poisoned
        );

        let revision = parent.revision;
        let probed_term = parent.existential_term(probed).unwrap();
        assert!(matches!(
            parent.probe_term_identity(&types, probed_term, poisoned, origin()),
            Ok(RelationProbeOutcome::Poisoned)
        ));
        assert_eq!(
            parent.variable(probed).unwrap().state,
            ExistentialState::Unsolved
        );
        assert_eq!(parent.revision, revision);

        parent.poison(probed).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn viable_probe_is_isolated_until_its_evidence_and_transaction_commit_together() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let variable = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let variable_term = parent.existential_term(variable).unwrap();
        let (int, _) = parent.ground_type_value(&types, types.int()).unwrap();

        let RelationProbeOutcome::Viable(mut probe) = parent
            .probe_type_identity(&types, variable_term, int, origin())
            .unwrap()
        else {
            panic!("the deferred identity should be viable");
        };
        assert!(probe.ranking().is_deferred());
        assert!(!probe.ranking().proves_type_identity());
        assert!(parent
            .variable(variable)
            .unwrap()
            .bounds
            .type_identities
            .is_empty());

        let mut wrong_parent = InferenceWorldState::new(&types);
        let wrong_parent_revision = wrong_parent.revision;
        assert_eq!(
            probe.commit(&mut wrong_parent, &types),
            Err(SolverError::WrongWorldTransactionParent)
        );
        assert_eq!(wrong_parent.revision, wrong_parent_revision);

        let committed = probe.commit(&mut parent, &types).unwrap();
        let CommittedRelationEvidence::Deferred(committed_obligation) = committed else {
            panic!("commit should retain the deferred identity obligation");
        };
        assert_eq!(committed_obligation.left(), variable_term);
        assert_eq!(committed_obligation.right(), int);
        assert_eq!(
            committed_obligation.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(committed_obligation.left().owner, parent.owner);
        assert_eq!(committed_obligation.right().owner, parent.owner);
        assert_eq!(
            parent
                .variable(variable)
                .unwrap()
                .bounds
                .type_identities
                .len(),
            1
        );
        assert_eq!(
            probe.commit(&mut parent, &types),
            Err(SolverError::WorldTransactionAlreadyCommitted)
        );

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn relation_validation_is_atomic_for_foreign_and_wrong_category_terms() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let baseline_revision = solver.revision;
        let mut foreign = InferenceWorldState::new(&types);
        let foreign_term = foreign
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(3)),
                types.int32(),
            )
            .unwrap();
        let local = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(3)),
                types.int32(),
            )
            .unwrap();
        let revision_after_local = solver.revision;
        assert!(matches!(
            solver.enforce_term_identity(&types, local, foreign_term, origin()),
            Err(SolverError::ForeignSolverTerm { .. })
        ));
        assert_eq!(solver.revision, revision_after_local);
        assert!(matches!(
            solver.enforce_type_identity(&types, local, local, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert_eq!(solver.revision, revision_after_local);
        assert!(matches!(
            solver.conformance_request(&types, local, local),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert_eq!(solver.revision, revision_after_local);
        assert!(baseline_revision < revision_after_local);
    }

    #[test]
    fn flexible_value_category_rejects_every_type_relation_atomically() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int_type = solver.ground_type(&types, types.int()).unwrap();
        let value = solver
            .introduce_existential(int_type, SolutionPreference::Least, origin())
            .unwrap();
        let value_term = solver.existential_term(value).unwrap();
        let revision = solver.revision;
        let bounds = solver.variable(value).unwrap().bounds.clone();

        assert!(matches!(
            solver.enforce_type_identity(&types, value_term, value_term, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert!(matches!(
            solver.probe_type_identity(&types, value_term, value_term, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, value_term, value_term, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert!(matches!(
            solver.probe_true_subtyping(&types, value_term, value_term, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, value_term, value_term, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert!(matches!(
            solver.probe_type_convertibility(&types, value_term, value_term, origin()),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert!(matches!(
            solver.conformance_request(&types, value_term, value_term),
            Err(SolverError::NotTypeValued { .. })
        ));
        assert_eq!(solver.variable(value).unwrap().bounds, bounds);
        assert_eq!(solver.revision, revision);

        parent_cleanup(&mut solver, &types, scope, value);
    }

    #[test]
    fn unresolved_classifier_withholds_reflexive_type_evidence_and_conformance_requests() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let type_classifier = solver.ground_type(&types, types.type_classifier()).unwrap();
        let classifier = solver
            .introduce_existential(type_classifier, SolutionPreference::Least, origin())
            .unwrap();
        let value = solver
            .introduce_existential(
                super::super::SolverTypeTerm::Existential(classifier),
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let value_term = solver.existential_term(value).unwrap();
        let revision = solver.revision;
        let classifier_bounds = solver.variable(classifier).unwrap().bounds.clone();
        let value_bounds = solver.variable(value).unwrap().bounds.clone();

        assert!(matches!(
            solver.enforce_type_identity(&types, value_term, value_term, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_identity(&types, value_term, value_term, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, value_term, value_term, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_true_subtyping(&types, value_term, value_term, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, value_term, value_term, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_convertibility(&types, value_term, value_term, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert_eq!(
            solver
                .conformance_request(&types, value_term, value_term)
                .unwrap(),
            ConformanceRequestConstruction::Indeterminate
        );
        assert_eq!(
            solver.variable(classifier).unwrap().bounds,
            classifier_bounds
        );
        assert_eq!(solver.variable(value).unwrap().bounds, value_bounds);
        assert_eq!(solver.revision, revision);

        solver.poison(value).unwrap();
        solver.poison(classifier).unwrap();
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn universe_classifier_admits_flexible_type_relations_and_conformance() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let universe_one = solver
            .ground_type(&types, types.universe(UniverseLevel::new(1)))
            .unwrap();
        let direct = solver
            .introduce_existential(universe_one, SolutionPreference::Least, origin())
            .unwrap();
        let probed = solver
            .introduce_existential(universe_one, SolutionPreference::Least, origin())
            .unwrap();
        let direct_term = solver.existential_term(direct).unwrap();
        let probed_term = solver.existential_term(probed).unwrap();
        let (int, _) = solver.ground_type_value(&types, types.int()).unwrap();

        assert!(matches!(
            solver.enforce_type_identity(&types, direct_term, int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, direct_term, int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, direct_term, int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        let ConformanceRequestConstruction::Ready(direct_conformance) = solver
            .conformance_request(&types, direct_term, int)
            .unwrap()
        else {
            panic!("Universe(1) must admit a flexible conformance subject");
        };
        assert!(matches!(
            solver.enforce_conformance(&types, direct_conformance, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        assert_eq!(constraint_count(&solver, direct), 4);

        let revision = solver.revision;
        let RelationProbeOutcome::Viable(identity_probe) = solver
            .probe_type_identity(&types, probed_term, int, origin())
            .unwrap()
        else {
            panic!("Universe(1) must admit a flexible identity probe");
        };
        assert!(identity_probe.ranking().is_deferred());
        let RelationProbeOutcome::Viable(subtyping_probe) = solver
            .probe_true_subtyping(&types, probed_term, int, origin())
            .unwrap()
        else {
            panic!("Universe(1) must admit a flexible subtyping probe");
        };
        assert!(subtyping_probe.ranking().is_deferred());
        let RelationProbeOutcome::Viable(convertibility_probe) = solver
            .probe_type_convertibility(&types, probed_term, int, origin())
            .unwrap()
        else {
            panic!("Universe(1) must admit a flexible convertibility probe");
        };
        assert!(convertibility_probe.ranking().is_deferred());
        let ConformanceRequestConstruction::Ready(probed_conformance) = solver
            .conformance_request(&types, probed_term, int)
            .unwrap()
        else {
            panic!("Universe(1) must admit a probed conformance subject");
        };
        let RelationProbeOutcome::Viable(conformance_probe) = solver
            .probe_conformance(&types, probed_conformance, origin())
            .unwrap()
        else {
            panic!("Universe(1) must admit a flexible conformance probe");
        };
        assert!(conformance_probe.ranking().is_deferred());
        assert!(solver.variable(probed).unwrap().bounds.is_empty());
        assert_eq!(solver.revision, revision);

        solver.poison(direct).unwrap();
        solver.poison(probed).unwrap();
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn universe_two_target_accepts_ground_obligations_but_not_flexible_reflexivity() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .unwrap();
        let direct_variables = (0..4)
            .map(|_| {
                solver
                    .introduce_existential(universe_two, SolutionPreference::Least, origin())
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let probed_variables = (0..4)
            .map(|_| {
                solver
                    .introduce_existential(universe_two, SolutionPreference::Least, origin())
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let reflexive = solver
            .introduce_existential(universe_two, SolutionPreference::Least, origin())
            .unwrap();
        let direct_terms = direct_variables
            .iter()
            .map(|variable| solver.existential_term(*variable).unwrap())
            .collect::<Vec<_>>();
        let probed_terms = probed_variables
            .iter()
            .map(|variable| solver.existential_term(*variable).unwrap())
            .collect::<Vec<_>>();
        let reflexive_term = solver.existential_term(reflexive).unwrap();
        let (int, _) = solver.ground_type_value(&types, types.int()).unwrap();

        assert!(matches!(
            solver.enforce_type_identity(&types, direct_terms[0], int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, direct_terms[1], int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, direct_terms[2], int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        let ConformanceRequestConstruction::Ready(direct_conformance) = solver
            .conformance_request(&types, direct_terms[3], int)
            .unwrap()
        else {
            panic!("Universe(2) must admit conformance construction");
        };
        assert!(matches!(
            solver.enforce_conformance(&types, direct_conformance, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        for variable in &direct_variables {
            assert_eq!(constraint_count(&solver, *variable), 1);
        }

        let revision = solver.revision;
        assert!(matches!(
            solver.enforce_type_identity(&types, reflexive_term, reflexive_term, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, reflexive_term, reflexive_term, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, reflexive_term, reflexive_term, origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_identity(&types, reflexive_term, probed_terms[0], origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, reflexive_term, probed_terms[0], origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, reflexive_term, probed_terms[0], origin()),
            Ok(RelationEnforcement::Indeterminate)
        ));

        let RelationProbeOutcome::Viable(identity_probe) = solver
            .probe_type_identity(&types, probed_terms[0], int, origin())
            .unwrap()
        else {
            panic!("Universe(2) must admit a ground identity obligation");
        };
        assert!(identity_probe.ranking().is_deferred());
        let RelationProbeOutcome::Viable(subtyping_probe) = solver
            .probe_true_subtyping(&types, probed_terms[1], int, origin())
            .unwrap()
        else {
            panic!("Universe(2) must admit a ground subtyping obligation");
        };
        assert!(subtyping_probe.ranking().is_deferred());
        let RelationProbeOutcome::Viable(convertibility_probe) = solver
            .probe_type_convertibility(&types, probed_terms[2], int, origin())
            .unwrap()
        else {
            panic!("Universe(2) must admit a ground convertibility obligation");
        };
        assert!(convertibility_probe.ranking().is_deferred());
        let ConformanceRequestConstruction::Ready(probed_conformance) = solver
            .conformance_request(&types, probed_terms[3], int)
            .unwrap()
        else {
            panic!("Universe(2) must admit probed conformance construction");
        };
        let RelationProbeOutcome::Viable(conformance_probe) = solver
            .probe_conformance(&types, probed_conformance, origin())
            .unwrap()
        else {
            panic!("Universe(2) must admit a ground conformance obligation");
        };
        assert!(conformance_probe.ranking().is_deferred());
        assert!(matches!(
            solver.probe_type_identity(&types, reflexive_term, reflexive_term, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_true_subtyping(&types, reflexive_term, reflexive_term, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_convertibility(&types, reflexive_term, reflexive_term, origin()),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        for variable in &probed_variables {
            assert!(solver.variable(*variable).unwrap().bounds.is_empty());
        }
        assert!(solver.variable(reflexive).unwrap().bounds.is_empty());
        assert_eq!(solver.revision, revision);

        for variable in direct_variables
            .into_iter()
            .chain(probed_variables)
            .chain(std::iter::once(reflexive))
        {
            solver.poison(variable).unwrap();
        }
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn mixed_type_categories_orient_only_toward_an_admissible_later_target() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let direct_legal = introduce_mixed_category_pair(&mut solver, &types, true);
        let probed_legal = introduce_mixed_category_pair(&mut solver, &types, true);
        let reversed_order = introduce_mixed_category_pair(&mut solver, &types, false);

        let direct_revision = solver.revision;
        let RelationEnforcement::Deferred(identity_right) = solver
            .enforce_type_identity(
                &types,
                direct_legal.definite_term,
                direct_legal.admissible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later admissible identity target should accept the definite endpoint");
        };
        assert_eq!(
            identity_right.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        let RelationEnforcement::Deferred(identity_left) = solver
            .enforce_type_identity(
                &types,
                direct_legal.admissible_term,
                direct_legal.definite_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("operand reversal should still constrain the later admissible target");
        };
        assert_eq!(
            identity_left.constrained_operand(),
            ConstrainedRelationOperand::Left
        );

        let RelationEnforcement::Deferred(subtyping_lower) = solver
            .enforce_true_subtyping(
                &types,
                direct_legal.definite_term,
                direct_legal.admissible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("a later admissible supertype should receive the definite lower bound");
        };
        assert_eq!(
            subtyping_lower.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(subtyping_lower.polarity(), RelationBoundPolarity::Lower);
        let RelationEnforcement::Deferred(subtyping_upper) = solver
            .enforce_true_subtyping(
                &types,
                direct_legal.admissible_term,
                direct_legal.definite_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("a later admissible subtype should receive the definite upper bound");
        };
        assert_eq!(
            subtyping_upper.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(subtyping_upper.polarity(), RelationBoundPolarity::Upper);

        let RelationEnforcement::Deferred(convertibility_lower) = solver
            .enforce_type_convertibility(
                &types,
                direct_legal.definite_term,
                direct_legal.admissible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("a later admissible destination should receive the definite lower bound");
        };
        assert_eq!(
            convertibility_lower.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(
            convertibility_lower.polarity(),
            RelationBoundPolarity::Lower
        );
        let RelationEnforcement::Deferred(convertibility_upper) = solver
            .enforce_type_convertibility(
                &types,
                direct_legal.admissible_term,
                direct_legal.definite_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("a later admissible source should receive the definite upper bound");
        };
        assert_eq!(
            convertibility_upper.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(
            convertibility_upper.polarity(),
            RelationBoundPolarity::Upper
        );

        assert_eq!(
            solver
                .variable(direct_legal.admissible)
                .unwrap()
                .bounds
                .type_identities
                .len(),
            2
        );
        assert_eq!(
            solver
                .variable(direct_legal.admissible)
                .unwrap()
                .bounds
                .true_subtyping
                .lower
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(direct_legal.admissible)
                .unwrap()
                .bounds
                .true_subtyping
                .upper
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(direct_legal.admissible)
                .unwrap()
                .bounds
                .convertibility
                .lower
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(direct_legal.admissible)
                .unwrap()
                .bounds
                .convertibility
                .upper
                .len(),
            1
        );
        assert!(solver
            .variable(direct_legal.definite)
            .unwrap()
            .bounds
            .is_empty());
        assert_eq!(constraint_count(&solver, direct_legal.admissible), 6);
        assert_eq!(solver.revision, direct_revision + 6);

        let probe_revision = solver.revision;
        let RelationProbeOutcome::Viable(mut identity_right_probe) = solver
            .probe_type_identity(
                &types,
                probed_legal.definite_term,
                probed_legal.admissible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later admissible identity target should be probe-viable");
        };
        assert!(identity_right_probe.ranking().is_deferred());
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 0);
        assert_eq!(solver.revision, probe_revision);
        let CommittedRelationEvidence::Deferred(identity_right) =
            identity_right_probe.commit(&mut solver, &types).unwrap()
        else {
            panic!("the identity probe should commit its deferred obligation");
        };
        assert_eq!(
            identity_right.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 1);
        assert_eq!(solver.revision, probe_revision + 1);

        let RelationProbeOutcome::Viable(mut identity_left_probe) = solver
            .probe_type_identity(
                &types,
                probed_legal.admissible_term,
                probed_legal.definite_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("operand reversal should preserve probe viability");
        };
        assert!(identity_left_probe.ranking().is_deferred());
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 1);
        assert_eq!(solver.revision, probe_revision + 1);
        let CommittedRelationEvidence::Deferred(identity_left) =
            identity_left_probe.commit(&mut solver, &types).unwrap()
        else {
            panic!("the reversed identity probe should commit its obligation");
        };
        assert_eq!(
            identity_left.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 2);
        assert_eq!(solver.revision, probe_revision + 2);

        let RelationProbeOutcome::Viable(mut subtyping_lower_probe) = solver
            .probe_true_subtyping(
                &types,
                probed_legal.definite_term,
                probed_legal.admissible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later admissible supertype should be probe-viable");
        };
        assert!(subtyping_lower_probe.ranking().is_deferred());
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 2);
        assert_eq!(solver.revision, probe_revision + 2);
        let CommittedRelationEvidence::Deferred(subtyping_lower) =
            subtyping_lower_probe.commit(&mut solver, &types).unwrap()
        else {
            panic!("the lower-bound probe should commit its obligation");
        };
        assert_eq!(
            subtyping_lower.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(subtyping_lower.polarity(), RelationBoundPolarity::Lower);
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 3);
        assert_eq!(solver.revision, probe_revision + 3);

        let RelationProbeOutcome::Viable(mut subtyping_upper_probe) = solver
            .probe_true_subtyping(
                &types,
                probed_legal.admissible_term,
                probed_legal.definite_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later admissible subtype should be probe-viable");
        };
        assert!(subtyping_upper_probe.ranking().is_deferred());
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 3);
        assert_eq!(solver.revision, probe_revision + 3);
        let CommittedRelationEvidence::Deferred(subtyping_upper) =
            subtyping_upper_probe.commit(&mut solver, &types).unwrap()
        else {
            panic!("the upper-bound probe should commit its obligation");
        };
        assert_eq!(
            subtyping_upper.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(subtyping_upper.polarity(), RelationBoundPolarity::Upper);
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 4);
        assert_eq!(solver.revision, probe_revision + 4);

        let RelationProbeOutcome::Viable(mut convertibility_lower_probe) = solver
            .probe_type_convertibility(
                &types,
                probed_legal.definite_term,
                probed_legal.admissible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later admissible destination should be probe-viable");
        };
        assert!(convertibility_lower_probe.ranking().is_deferred());
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 4);
        assert_eq!(solver.revision, probe_revision + 4);
        let CommittedRelationEvidence::Deferred(convertibility_lower) = convertibility_lower_probe
            .commit(&mut solver, &types)
            .unwrap()
        else {
            panic!("the convertible lower-bound probe should commit its obligation");
        };
        assert_eq!(
            convertibility_lower.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(
            convertibility_lower.polarity(),
            RelationBoundPolarity::Lower
        );
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 5);
        assert_eq!(solver.revision, probe_revision + 5);

        let RelationProbeOutcome::Viable(mut convertibility_upper_probe) = solver
            .probe_type_convertibility(
                &types,
                probed_legal.admissible_term,
                probed_legal.definite_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later admissible source should be probe-viable");
        };
        assert!(convertibility_upper_probe.ranking().is_deferred());
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 5);
        assert_eq!(solver.revision, probe_revision + 5);
        let CommittedRelationEvidence::Deferred(convertibility_upper) = convertibility_upper_probe
            .commit(&mut solver, &types)
            .unwrap()
        else {
            panic!("the convertible upper-bound probe should commit its obligation");
        };
        assert_eq!(
            convertibility_upper.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(
            convertibility_upper.polarity(),
            RelationBoundPolarity::Upper
        );
        assert_eq!(constraint_count(&solver, probed_legal.admissible), 6);
        assert_eq!(solver.revision, probe_revision + 6);
        assert!(solver
            .variable(probed_legal.definite)
            .unwrap()
            .bounds
            .is_empty());
        let probed_bounds = &solver.variable(probed_legal.admissible).unwrap().bounds;
        assert_eq!(probed_bounds.type_identities.len(), 2);
        assert_eq!(probed_bounds.true_subtyping.lower.len(), 1);
        assert_eq!(probed_bounds.true_subtyping.upper.len(), 1);
        assert_eq!(probed_bounds.convertibility.lower.len(), 1);
        assert_eq!(probed_bounds.convertibility.upper.len(), 1);

        let indeterminate_revision = solver.revision;
        assert!(matches!(
            solver.enforce_type_identity(
                &types,
                reversed_order.admissible_term,
                reversed_order.definite_term,
                origin(),
            ),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_identity(
                &types,
                reversed_order.definite_term,
                reversed_order.admissible_term,
                origin(),
            ),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(
                &types,
                reversed_order.admissible_term,
                reversed_order.definite_term,
                origin(),
            ),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(
                &types,
                reversed_order.definite_term,
                reversed_order.admissible_term,
                origin(),
            ),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(
                &types,
                reversed_order.admissible_term,
                reversed_order.definite_term,
                origin(),
            ),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(
                &types,
                reversed_order.definite_term,
                reversed_order.admissible_term,
                origin(),
            ),
            Ok(RelationEnforcement::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_identity(
                &types,
                reversed_order.admissible_term,
                reversed_order.definite_term,
                origin(),
            ),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_identity(
                &types,
                reversed_order.definite_term,
                reversed_order.admissible_term,
                origin(),
            ),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_true_subtyping(
                &types,
                reversed_order.admissible_term,
                reversed_order.definite_term,
                origin(),
            ),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_true_subtyping(
                &types,
                reversed_order.definite_term,
                reversed_order.admissible_term,
                origin(),
            ),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_convertibility(
                &types,
                reversed_order.admissible_term,
                reversed_order.definite_term,
                origin(),
            ),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(matches!(
            solver.probe_type_convertibility(
                &types,
                reversed_order.definite_term,
                reversed_order.admissible_term,
                origin(),
            ),
            Ok(RelationProbeOutcome::Indeterminate)
        ));
        assert!(solver
            .variable(reversed_order.definite)
            .unwrap()
            .bounds
            .is_empty());
        assert!(solver
            .variable(reversed_order.admissible)
            .unwrap()
            .bounds
            .is_empty());
        assert_eq!(solver.revision, indeterminate_revision);

        for variable in [
            direct_legal.definite,
            direct_legal.admissible,
            probed_legal.definite,
            probed_legal.admissible,
            reversed_order.definite,
            reversed_order.admissible,
        ] {
            solver.poison(variable).unwrap();
        }
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn checked_ground_convertibility_is_typed_and_allocates_no_solver_state() {
        let types = types();
        let solver = InferenceWorldState::new(&types);
        let revision = solver.revision;
        let term_count = solver.terms.len();

        let RelationEnforcement::Proven(identity) = solver
            .enforce_checked_type_convertibility(
                &types,
                types.type_classifier(),
                types.type_classifier(),
            )
            .unwrap()
        else {
            panic!("checked type identity should prove convertibility");
        };
        assert!(matches!(
            identity.durable_witness(),
            Some(TypeConvertibilityWitness::Identity(_))
        ));
        let RelationEnforcement::Proven(subtype) = solver
            .enforce_checked_type_convertibility(
                &types,
                types.type_classifier(),
                types.universe(UniverseLevel::new(1)),
            )
            .unwrap()
        else {
            panic!("checked true subtyping should prove convertibility");
        };
        assert!(matches!(
            subtype.durable_witness(),
            Some(TypeConvertibilityWitness::TrueSubtype(_))
        ));
        assert!(matches!(
            solver.enforce_checked_type_convertibility(&types, types.int(), types.int32()),
            Ok(RelationEnforcement::Refuted)
        ));
        assert!(matches!(
            solver.enforce_checked_type_convertibility(&types, types.error(), types.int()),
            Ok(RelationEnforcement::Poisoned)
        ));

        assert_eq!(solver.revision, revision);
        assert_eq!(solver.terms.len(), term_count);
        assert!(solver.variables.is_empty());
        assert!(solver.diagnostics.is_empty());
    }

    #[test]
    fn two_flexible_endpoints_constrain_the_later_visible_operand() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int_type = solver.ground_type(&types, types.int()).unwrap();
        let earlier_value = solver
            .introduce_existential(int_type, SolutionPreference::Least, origin())
            .unwrap();
        let later_value = solver
            .introduce_existential(int_type, SolutionPreference::Least, origin())
            .unwrap();
        let earlier_value_term = solver.existential_term(earlier_value).unwrap();
        let later_value_term = solver.existential_term(later_value).unwrap();
        let RelationEnforcement::Deferred(value_identity) = solver
            .enforce_term_identity(&types, earlier_value_term, later_value_term, origin())
            .unwrap()
        else {
            panic!("the later value operand should accept term identity");
        };
        assert_eq!(
            value_identity.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        let RelationEnforcement::Deferred(reversed_value_identity) = solver
            .enforce_term_identity(&types, later_value_term, earlier_value_term, origin())
            .unwrap()
        else {
            panic!("reversing values should still constrain the later variable");
        };
        assert_eq!(
            reversed_value_identity.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert!(solver.variable(earlier_value).unwrap().bounds.is_empty());
        assert_eq!(
            solver
                .variable(later_value)
                .unwrap()
                .bounds
                .value_equalities
                .len(),
            2
        );

        let classifier = solver.ground_type(&types, types.type_classifier()).unwrap();
        let earlier = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let later = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let earlier_term = solver.existential_term(earlier).unwrap();
        let later_term = solver.existential_term(later).unwrap();

        let RelationEnforcement::Deferred(obligation) = solver
            .enforce_type_identity(&types, earlier_term, later_term, origin())
            .unwrap()
        else {
            panic!("the later flexible operand should accept the identity obligation");
        };
        assert_eq!(obligation.left(), earlier_term);
        assert_eq!(obligation.right(), later_term);
        assert_eq!(
            obligation.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert!(solver.variable(earlier).unwrap().bounds.is_empty());
        assert_eq!(constraint_count(&solver, later), 1);

        let RelationEnforcement::Deferred(reversed_identity) = solver
            .enforce_type_identity(&types, later_term, earlier_term, origin())
            .unwrap()
        else {
            panic!("reversing operands should still constrain the later variable");
        };
        assert_eq!(reversed_identity.left(), later_term);
        assert_eq!(reversed_identity.right(), earlier_term);
        assert_eq!(
            reversed_identity.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert!(solver.variable(earlier).unwrap().bounds.is_empty());
        assert_eq!(constraint_count(&solver, later), 2);

        let earlier_subtype = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let later_subtype = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let earlier_subtype_term = solver.existential_term(earlier_subtype).unwrap();
        let later_subtype_term = solver.existential_term(later_subtype).unwrap();
        let RelationEnforcement::Deferred(lower) = solver
            .enforce_true_subtyping(&types, earlier_subtype_term, later_subtype_term, origin())
            .unwrap()
        else {
            panic!("the later supertype should receive a lower bound");
        };
        assert_eq!(lower.subtype(), earlier_subtype_term);
        assert_eq!(lower.supertype(), later_subtype_term);
        assert_eq!(
            lower.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(lower.polarity(), RelationBoundPolarity::Lower);
        let RelationEnforcement::Deferred(upper) = solver
            .enforce_true_subtyping(&types, later_subtype_term, earlier_subtype_term, origin())
            .unwrap()
        else {
            panic!("the later subtype should receive an upper bound");
        };
        assert_eq!(upper.subtype(), later_subtype_term);
        assert_eq!(upper.supertype(), earlier_subtype_term);
        assert_eq!(
            upper.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(upper.polarity(), RelationBoundPolarity::Upper);
        assert!(solver.variable(earlier_subtype).unwrap().bounds.is_empty());
        assert_eq!(
            solver
                .variable(later_subtype)
                .unwrap()
                .bounds
                .true_subtyping
                .lower
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(later_subtype)
                .unwrap()
                .bounds
                .true_subtyping
                .upper
                .len(),
            1
        );

        let earlier_convertible = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let later_convertible = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let earlier_convertible_term = solver.existential_term(earlier_convertible).unwrap();
        let later_convertible_term = solver.existential_term(later_convertible).unwrap();
        let RelationEnforcement::Deferred(lower) = solver
            .enforce_type_convertibility(
                &types,
                earlier_convertible_term,
                later_convertible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later destination should receive a lower bound");
        };
        assert_eq!(lower.source(), earlier_convertible_term);
        assert_eq!(lower.destination(), later_convertible_term);
        assert_eq!(
            lower.constrained_operand(),
            ConstrainedRelationOperand::Right
        );
        assert_eq!(lower.polarity(), RelationBoundPolarity::Lower);
        let RelationEnforcement::Deferred(upper) = solver
            .enforce_type_convertibility(
                &types,
                later_convertible_term,
                earlier_convertible_term,
                origin(),
            )
            .unwrap()
        else {
            panic!("the later source should receive an upper bound");
        };
        assert_eq!(upper.source(), later_convertible_term);
        assert_eq!(upper.destination(), earlier_convertible_term);
        assert_eq!(
            upper.constrained_operand(),
            ConstrainedRelationOperand::Left
        );
        assert_eq!(upper.polarity(), RelationBoundPolarity::Upper);
        assert!(solver
            .variable(earlier_convertible)
            .unwrap()
            .bounds
            .is_empty());
        assert_eq!(
            solver
                .variable(later_convertible)
                .unwrap()
                .bounds
                .convertibility
                .lower
                .len(),
            1
        );
        assert_eq!(
            solver
                .variable(later_convertible)
                .unwrap()
                .bounds
                .convertibility
                .upper
                .len(),
            1
        );

        solver.poison(earlier_value).unwrap();
        solver.poison(later_value).unwrap();
        solver.poison(earlier).unwrap();
        solver.poison(later).unwrap();
        solver.poison(earlier_subtype).unwrap();
        solver.poison(later_subtype).unwrap();
        solver.poison(earlier_convertible).unwrap();
        solver.poison(later_convertible).unwrap();
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn poison_recovery_is_relation_specific_and_probes_discard_it() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = solver.ground_type(&types, types.type_classifier()).unwrap();
        let direct = (0..4)
            .map(|_| {
                solver
                    .introduce_existential(classifier, SolutionPreference::Least, origin())
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let probed = (0..4)
            .map(|_| {
                solver
                    .introduce_existential(classifier, SolutionPreference::Least, origin())
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let direct_terms = direct
            .iter()
            .map(|variable| solver.existential_term(*variable).unwrap())
            .collect::<Vec<_>>();
        let probed_terms = probed
            .iter()
            .map(|variable| solver.existential_term(*variable).unwrap())
            .collect::<Vec<_>>();
        let poisoned = solver.poisoned_term(classifier).unwrap();

        assert!(matches!(
            solver.enforce_type_identity(&types, direct_terms[0], poisoned, origin()),
            Ok(RelationEnforcement::Poisoned)
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, direct_terms[1], poisoned, origin()),
            Ok(RelationEnforcement::Poisoned)
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, direct_terms[2], poisoned, origin()),
            Ok(RelationEnforcement::Poisoned)
        ));
        let ConformanceRequestConstruction::Ready(conformance) = solver
            .conformance_request(&types, direct_terms[3], poisoned)
            .unwrap()
        else {
            panic!("a type-valued subject should form a conformance request");
        };
        assert!(matches!(
            solver.enforce_conformance(&types, conformance, origin()),
            Ok(RelationEnforcement::Poisoned)
        ));
        for variable in &direct {
            assert_eq!(
                solver.variable(*variable).unwrap().state,
                ExistentialState::Poisoned
            );
        }

        let revision = solver.revision;
        assert!(matches!(
            solver.probe_type_identity(&types, probed_terms[0], poisoned, origin()),
            Ok(RelationProbeOutcome::Poisoned)
        ));
        assert!(matches!(
            solver.probe_true_subtyping(&types, probed_terms[1], poisoned, origin()),
            Ok(RelationProbeOutcome::Poisoned)
        ));
        assert!(matches!(
            solver.probe_type_convertibility(&types, probed_terms[2], poisoned, origin()),
            Ok(RelationProbeOutcome::Poisoned)
        ));
        let ConformanceRequestConstruction::Ready(conformance) = solver
            .conformance_request(&types, probed_terms[3], poisoned)
            .unwrap()
        else {
            panic!("a type-valued subject should form a conformance request");
        };
        assert!(matches!(
            solver.probe_conformance(&types, conformance, origin()),
            Ok(RelationProbeOutcome::Poisoned)
        ));
        assert_eq!(solver.revision, revision);
        for variable in &probed {
            assert_eq!(
                solver.variable(*variable).unwrap().state,
                ExistentialState::Unsolved
            );
            solver.poison(*variable).unwrap();
        }
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn contradictory_relation_probe_is_refuted_without_parent_effects() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let variable = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let variable_term = parent.existential_term(variable).unwrap();
        let (int, _) = parent.ground_type_value(&types, types.int()).unwrap();
        let (int32, _) = parent.ground_type_value(&types, types.int32()).unwrap();
        assert!(matches!(
            parent.enforce_type_identity(&types, variable_term, int, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));

        let bounds = parent.variable(variable).unwrap().bounds.clone();
        let revision = parent.revision;
        let diagnostics = parent.diagnostics.clone();
        assert!(matches!(
            parent.probe_type_identity(&types, variable_term, int32, origin()),
            Ok(RelationProbeOutcome::Refuted)
        ));
        assert_eq!(parent.variable(variable).unwrap().bounds, bounds);
        assert_eq!(parent.revision, revision);
        assert_eq!(parent.diagnostics, diagnostics);

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn stale_probe_cannot_publish_evidence_or_constraints() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let variable = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let variable_term = parent.existential_term(variable).unwrap();
        let (int, _) = parent.ground_type_value(&types, types.int()).unwrap();
        let (universe_one, _) = parent
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .unwrap();

        let RelationProbeOutcome::Viable(mut probe) = parent
            .probe_type_identity(&types, variable_term, int, origin())
            .unwrap()
        else {
            panic!("the isolated identity should initially be viable");
        };
        let probe_revision = parent.revision;
        assert!(matches!(
            parent.enforce_true_subtyping(&types, variable_term, universe_one, origin()),
            Ok(RelationEnforcement::Deferred(_))
        ));
        assert!(parent.revision > probe_revision);

        assert!(matches!(
            probe.commit(&mut parent, &types),
            Err(SolverError::StaleWorldTransaction { .. })
        ));
        assert!(matches!(
            probe.commit(&mut parent, &types),
            Err(SolverError::StaleWorldTransaction { .. })
        ));
        assert!(parent
            .variable(variable)
            .unwrap()
            .bounds
            .type_identities
            .is_empty());
        assert_eq!(
            parent
                .variable(variable)
                .unwrap()
                .bounds
                .true_subtyping
                .upper
                .len(),
            1
        );

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn flexible_reflexivity_is_proven_without_installing_an_obligation() {
        let types = types();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = solver.ground_type(&types, types.type_classifier()).unwrap();
        let variable = solver
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let term = solver.existential_term(variable).unwrap();
        let revision = solver.revision;
        assert!(matches!(
            solver.enforce_term_identity(&types, term, term, origin()),
            Ok(RelationEnforcement::Proven(TermIdentityEvidence::Reflexive))
        ));
        assert!(matches!(
            solver.enforce_type_identity(&types, term, term, origin()),
            Ok(RelationEnforcement::Proven(TypeIdentityEvidence::Reflexive))
        ));
        assert!(matches!(
            solver.enforce_true_subtyping(&types, term, term, origin()),
            Ok(RelationEnforcement::Proven(
                TrueSubtypingEvidence::Identity(TypeIdentityEvidence::Reflexive)
            ))
        ));
        assert!(matches!(
            solver.enforce_type_convertibility(&types, term, term, origin()),
            Ok(RelationEnforcement::Proven(
                TypeConvertibilityEvidence::Reflexive
            ))
        ));
        assert!(solver.variable(variable).unwrap().bounds.is_empty());
        assert_eq!(solver.revision, revision);

        parent_cleanup(&mut solver, &types, scope, variable);
    }

    fn parent_cleanup(
        solver: &mut InferenceWorldState,
        types: &TypeStore,
        scope: super::super::SolverScopeID,
        variable: super::super::ExistentialVariableID,
    ) {
        solver.poison(variable).unwrap();
        solver.close_scope(types, scope).unwrap();
    }
}
