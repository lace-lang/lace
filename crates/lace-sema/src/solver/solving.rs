//! Relation-specific constraints and atomic scope-exit solving.
//!
//! A constraint records semantic evidence without choosing an answer eagerly.
//! Each relation therefore has its own lane, and directional relations retain
//! their lower/upper polarity. Scope exit reads those lanes through a
//! prospective state, constructs an immutable plan in context order, and only
//! mutates existential states after every local variable has a complete answer.
//! This separation is the transaction seam that later solver worlds can reuse
//! without adding revision or rollback machinery to this increment.

use std::fmt;

use crate::{
    CheckedTypeTerm, CompileTimeTerm, TrueSubtypeRelation, TypeConvertibilityClassification,
    TypeStore,
};

use super::{
    ExistentialState, ExistentialVariable, ExistentialVariableID, InferenceOrigin,
    InferenceWorldState, SolutionPreference, SolverError, SolverScope, SolverScopeID, SolverTerm,
    SolverTermID, SolverTermKind, SolverTypeTerm, UnsolvedExistential, UnsolvedExistentialReason,
};

/// One relation endpoint together with the source context that required it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Bound<T> {
    pub(super) endpoint: T,
    pub(super) origin: InferenceOrigin,
}

/// Directional constraints around one existential.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DirectedBounds<T> {
    pub(super) lower: Vec<Bound<T>>,
    pub(super) upper: Vec<Bound<T>>,
}

impl<T> Default for DirectedBounds<T> {
    fn default() -> Self {
        Self {
            lower: Vec::new(),
            upper: Vec::new(),
        }
    }
}

/// A non-directional requirement pairing a subject with an interface term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ConformanceGoal {
    pub(super) subject: ExistentialVariableID,
    pub(super) interface_term: SolverTermID,
    pub(super) origin: InferenceOrigin,
}

/// Independent constraint lanes for one existential.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct ExistentialBounds {
    pub(super) value_equalities: Vec<Bound<SolverTermID>>,
    pub(super) type_identities: Vec<Bound<SolverTermID>>,
    pub(super) true_subtyping: DirectedBounds<SolverTermID>,
    pub(super) convertibility: DirectedBounds<SolverTermID>,
    pub(super) conformances: Vec<ConformanceGoal>,
}

impl ExistentialBounds {
    pub(super) fn is_empty(&self) -> bool {
        self.value_equalities.is_empty()
            && self.type_identities.is_empty()
            && self.true_subtyping.lower.is_empty()
            && self.true_subtyping.upper.is_empty()
            && self.convertibility.lower.is_empty()
            && self.convertibility.upper.is_empty()
            && self.conformances.is_empty()
    }
}

/// The semantic lane that contributed one constraint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ConstraintRelation {
    ValueEquality,
    TypeIdentity,
    TrueSubtyping,
    Convertibility,
    Conformance,
}

/// The endpoint's position relative to the constrained existential.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ConstraintDirection {
    Exact,
    Lower,
    Upper,
    Proposition,
}

/// Relation-specific source context retained for diagnostics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ConstraintSite {
    pub(super) relation: ConstraintRelation,
    pub(super) direction: ConstraintDirection,
    pub(super) origin: InferenceOrigin,
}

/// A ground proof that the current constraint set has no solution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum BoundContradictionKind {
    ConflictingExactConstraints,
    ExactConstraintRefuted,
    CrossedTrueSubtypeBounds,
}

/// Structured contradiction preserving both relation lanes and origins.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BoundContradiction {
    pub(super) variable: ExistentialVariableID,
    pub(super) kind: BoundContradictionKind,
    pub(super) first: ConstraintSite,
    pub(super) second: ConstraintSite,
}

impl fmt::Display for BoundContradiction {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            BoundContradictionKind::ConflictingExactConstraints => {
                formatter.write_str("existential has incompatible exact constraints")
            }
            BoundContradictionKind::ExactConstraintRefuted => {
                formatter.write_str("exact existential answer violates another constraint")
            }
            BoundContradictionKind::CrossedTrueSubtypeBounds => {
                formatter.write_str("existential has crossed true-subtype bounds")
            }
        }
    }
}

/// Result of asking one ground semantic relation about two endpoints.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GroundOracleOutcome {
    Proven,
    Refuted,
    Poisoned,
    Indeterminate,
}

/// Durable term knowledge available without normalization or solver identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GroundTermKnowledge {
    Known(CompileTimeTerm),
    Poisoned,
    Indeterminate,
}

/// Type-valued knowledge available to the ground relation classifiers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GroundTypeKnowledge {
    Known(CheckedTypeTerm),
    NotTypeValued,
    Poisoned,
    Indeterminate,
}

/// One answer prepared without mutating the solver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PlannedResolution {
    Solved(SolverTermID),
    Poisoned,
}

/// Complete immutable answers for one scope in context order.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ScopeSolutionPlan {
    scope: SolverScopeID,
    resolutions: Vec<(ExistentialVariableID, PlannedResolution)>,
}

/// One finite ground endpoint considered as a possible solution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct GroundCandidate {
    term: SolverTermID,
    value: CompileTimeTerm,
    source: ConstraintSite,
}

/// A variable's prospective scope-exit outcome before atomic commit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VariablePlan {
    Resolution(PlannedResolution),
    Unsolved(UnsolvedExistentialReason),
}

/// Result of checking a candidate against every lane.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct CandidateCheck {
    outcome: GroundOracleOutcome,
    failed_constraint: Option<ConstraintSite>,
}

/// The read-only solver knowledge needed by constraint evaluation.
///
/// later implementation can layer a child-world view over these lookups without copying
/// the relation algorithms or exposing a write-capable transaction trait.
trait SolverStateView {
    fn variable_count(&self) -> usize;
    fn term(&self, term: SolverTermID) -> Result<&SolverTerm, SolverError>;
    fn variable(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<&ExistentialVariable, SolverError>;
    fn scope(&self, scope: SolverScopeID) -> Result<&SolverScope, SolverError>;
    fn resolution(&self, variable: ExistentialVariableID) -> Option<PlannedResolution>;
}

impl SolverStateView for InferenceWorldState {
    fn variable_count(&self) -> usize {
        self.variables.len()
    }

    fn term(&self, term: SolverTermID) -> Result<&SolverTerm, SolverError> {
        InferenceWorldState::term(self, term)
    }

    fn variable(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<&ExistentialVariable, SolverError> {
        InferenceWorldState::variable(self, variable)
    }

    fn scope(&self, scope: SolverScopeID) -> Result<&SolverScope, SolverError> {
        self.validate_scope(scope)?;
        Ok(&self.scopes[scope.index])
    }

    fn resolution(&self, variable: ExistentialVariableID) -> Option<PlannedResolution> {
        match self.variables[variable.index].state {
            ExistentialState::Unsolved => None,
            ExistentialState::Solved(term) => Some(PlannedResolution::Solved(term)),
            ExistentialState::Poisoned => Some(PlannedResolution::Poisoned),
        }
    }
}

/// Read-only solver state with scratch overrides for earlier planned answers.
struct ProspectiveState<'view, View: SolverStateView + ?Sized> {
    base: &'view View,
    overrides: Vec<Option<PlannedResolution>>,
}

impl<'view, View: SolverStateView + ?Sized> ProspectiveState<'view, View> {
    fn new(base: &'view View) -> Self {
        Self {
            base,
            overrides: vec![None; base.variable_count()],
        }
    }

    fn record(&mut self, variable: ExistentialVariableID, resolution: PlannedResolution) {
        self.overrides[variable.index] = Some(resolution);
    }
}

impl<View: SolverStateView + ?Sized> SolverStateView for ProspectiveState<'_, View> {
    fn variable_count(&self) -> usize {
        self.base.variable_count()
    }

    fn term(&self, term: SolverTermID) -> Result<&SolverTerm, SolverError> {
        self.base.term(term)
    }

    fn variable(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<&ExistentialVariable, SolverError> {
        self.base.variable(variable)
    }

    fn scope(&self, scope: SolverScopeID) -> Result<&SolverScope, SolverError> {
        self.base.scope(scope)
    }

    fn resolution(&self, variable: ExistentialVariableID) -> Option<PlannedResolution> {
        self.overrides[variable.index].or_else(|| self.base.resolution(variable))
    }
}

impl InferenceWorldState {
    /// Returns current durable or recovery knowledge for one solver term.
    pub(super) fn current_ground_term_knowledge(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<GroundTermKnowledge, SolverError> {
        self.ground_term_knowledge(types, term, self)
    }

    /// Returns current type-valued knowledge for one solver term.
    pub(super) fn current_ground_type_value_knowledge(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<GroundTypeKnowledge, SolverError> {
        self.ground_type_value_knowledge(types, term, self)
    }

    /// Returns current ground knowledge about a term's checked classifier.
    pub(super) fn current_ground_type_term_knowledge(
        &self,
        types: &TypeStore,
        type_term: SolverTypeTerm,
    ) -> Result<GroundTypeKnowledge, SolverError> {
        self.ground_type_term_knowledge(types, type_term, self)
    }

    pub(super) fn require_value_equality(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_constraint_endpoint(types, variable, endpoint)?;
        self.variables[variable.index]
            .bounds
            .value_equalities
            .push(Bound { endpoint, origin });
        self.bump_revision();
        Ok(())
    }

    pub(super) fn require_type_identity(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_type_constraint_endpoint(types, variable, endpoint)?;
        self.variables[variable.index]
            .bounds
            .type_identities
            .push(Bound { endpoint, origin });
        self.bump_revision();
        Ok(())
    }

    pub(super) fn require_true_subtype_lower_bound(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_type_constraint_endpoint(types, variable, endpoint)?;
        self.variables[variable.index]
            .bounds
            .true_subtyping
            .lower
            .push(Bound { endpoint, origin });
        self.bump_revision();
        Ok(())
    }

    pub(super) fn require_true_subtype_upper_bound(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_type_constraint_endpoint(types, variable, endpoint)?;
        self.variables[variable.index]
            .bounds
            .true_subtyping
            .upper
            .push(Bound { endpoint, origin });
        self.bump_revision();
        Ok(())
    }

    pub(super) fn require_convertible_lower_bound(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_type_constraint_endpoint(types, variable, endpoint)?;
        self.variables[variable.index]
            .bounds
            .convertibility
            .lower
            .push(Bound { endpoint, origin });
        self.bump_revision();
        Ok(())
    }

    pub(super) fn require_convertible_upper_bound(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_type_constraint_endpoint(types, variable, endpoint)?;
        self.variables[variable.index]
            .bounds
            .convertibility
            .upper
            .push(Bound { endpoint, origin });
        self.bump_revision();
        Ok(())
    }

    pub(super) fn require_conformance(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        interface_term: SolverTermID,
        origin: InferenceOrigin,
    ) -> Result<(), SolverError> {
        self.validate_type_lane_variable(types, variable)?;
        // This solver-local term is still a subject-awaiting interface
        // specialization, not the durable `Protocol`-classified proposition
        // that can be formed only after its subject and arguments are ground.
        self.validate_constraint_endpoint(types, variable, interface_term)?;
        self.variables[variable.index]
            .bounds
            .conformances
            .push(ConformanceGoal {
                subject: variable,
                interface_term,
                origin,
            });
        self.bump_revision();
        Ok(())
    }

    /// Solves and closes the innermost scope through one atomic plan.
    pub(super) fn close_scope(
        &mut self,
        types: &TypeStore,
        scope: SolverScopeID,
    ) -> Result<(), SolverError> {
        self.validate_semantic_owner(types)?;
        self.validate_scope_is_innermost(scope)?;

        let plan = self.scope_solution_plan(types, scope)?;
        self.apply_scope_solution_plan(plan);
        self.scopes[scope.index].open = false;
        self.active_scopes.pop();
        self.bump_revision();
        Ok(())
    }

    /// Proves that a complete speculative world contains no known failure.
    ///
    /// Active inherited variables are planned together in context order, just
    /// as they would be at scope exit. Recording each earlier tentative answer
    /// is essential: a patch to an earlier variable can make the unchanged
    /// bounds of a later variable contradictory. Open inherited scopes may
    /// remain underconstrained because validation is not scope closure.
    ///
    /// Candidate-local variables have already left their scopes, so their
    /// answers must also be free of recovery knowledge. This check deliberately
    /// uses the same transitive ground oracle as ordinary solving, including
    /// prospective answers for inherited variables.
    pub(super) fn validate_world_candidate(
        &self,
        types: &TypeStore,
        active_inherited_scopes: &[SolverScopeID],
        inherited_variable_count: usize,
    ) -> Result<(), SolverError> {
        // No semantic oracle below is allowed to discover malformed graph
        // structure by recursively traversing it. In particular, a forged
        // solved self-cycle must report an occurs check rather than recurse in
        // `prospective_checked_type` or ground normalization.
        self.validate_structure()?;
        let mut prospective = ProspectiveState::new(self);
        for scope in active_inherited_scopes {
            let variables = prospective.scope(*scope)?.variables.clone();
            for variable in variables {
                if variable.index >= inherited_variable_count
                    || prospective.resolution(variable).is_some()
                {
                    continue;
                }
                if let VariablePlan::Resolution(resolution) =
                    self.plan_variable(types, variable, &prospective)?
                {
                    prospective.record(variable, resolution);
                }
            }
        }

        for index in 0..self.variables.len() {
            let variable = ExistentialVariableID {
                owner: self.owner,
                index,
            };
            let Some(PlannedResolution::Solved(solution)) = prospective.resolution(variable) else {
                continue;
            };
            let check = self.check_candidate(types, variable, solution, &prospective)?;
            if check.outcome == GroundOracleOutcome::Refuted {
                return Err(SolverError::ResolvedVariableViolatesConstraints { variable });
            }
            if index >= inherited_variable_count
                && (check.outcome == GroundOracleOutcome::Poisoned
                    || self.ground_term_knowledge(types, solution, &prospective)?
                        == GroundTermKnowledge::Poisoned)
            {
                return Err(SolverError::PoisonedChildVariable { variable });
            }
        }
        Ok(())
    }

    fn validate_constraint_endpoint(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
    ) -> Result<(), SolverError> {
        self.validate_semantic_owner(types)?;
        self.validate_variable(variable)?;
        self.validate_term(endpoint)?;
        if self.variables[variable.index].state != ExistentialState::Unsolved {
            return Err(SolverError::VariableAlreadyResolved { variable });
        }

        let references = self.term_references(endpoint)?;
        if references.contains(&variable) {
            return Err(SolverError::OccursCheck { variable });
        }
        for referenced in references {
            if !self.variable_is_visible_to(referenced, variable)? {
                return Err(SolverError::InvisibleVariable {
                    variable,
                    referenced,
                });
            }
        }
        Ok(())
    }

    fn validate_type_constraint_endpoint(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoint: SolverTermID,
    ) -> Result<(), SolverError> {
        self.validate_type_lane_variable(types, variable)?;
        self.validate_constraint_endpoint(types, variable, endpoint)?;
        self.project_type_term(types, endpoint)?;
        Ok(())
    }

    /// Rejects variables whose declared classifier cannot contain `Type`.
    ///
    /// This relation admits `Type` itself and every universe above it, while
    /// rejecting `Universe(0)` and ordinary value types without duplicating
    /// the universe lattice in solver code.
    fn validate_type_lane_variable(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
    ) -> Result<(), SolverError> {
        self.validate_semantic_owner(types)?;
        let declared_type = self.variable(variable)?.declared_type;
        match self.finalize_type_term(types, declared_type) {
            Ok(classifier) => {
                match types.classify_true_subtyping(types.type_classifier(), classifier)? {
                    TrueSubtypeRelation::Identity(_)
                    | TrueSubtypeRelation::ProperSubtype(_)
                    | TrueSubtypeRelation::Poisoned => Ok(()),
                    TrueSubtypeRelation::Unrelated => {
                        Err(SolverError::ConstraintRequiresTypeValuedVariable { variable })
                    }
                }
            }
            Err(
                SolverError::UnresolvedVariable { .. }
                | SolverError::CompoundTermNotReified { .. }
                | SolverError::PoisonedTerm,
            ) => Ok(()),
            Err(SolverError::NotTypeValued { .. }) => {
                Err(SolverError::ConstraintRequiresTypeValuedVariable { variable })
            }
            Err(error) => Err(error),
        }
    }

    fn validate_scope_is_innermost(&self, scope: SolverScopeID) -> Result<(), SolverError> {
        self.validate_scope(scope)?;
        let Some(active) = self.active_scopes.last().copied() else {
            return Err(SolverError::ScopeNotActive { scope });
        };
        if active == scope {
            Ok(())
        } else {
            Err(SolverError::ScopeNotInnermost {
                requested: scope,
                innermost: active,
            })
        }
    }

    fn scope_solution_plan(
        &self,
        types: &TypeStore,
        scope: SolverScopeID,
    ) -> Result<ScopeSolutionPlan, SolverError> {
        let mut prospective = ProspectiveState::new(self);
        let mut resolutions = Vec::new();
        let mut unresolved = Vec::new();
        let variables = prospective.scope(scope)?.variables.clone();

        for variable in variables {
            if prospective.resolution(variable).is_some() {
                continue;
            }

            match self.plan_variable(types, variable, &prospective)? {
                VariablePlan::Resolution(resolution) => {
                    prospective.record(variable, resolution);
                    resolutions.push((variable, resolution));
                }
                VariablePlan::Unsolved(reason) => unresolved.push(UnsolvedExistential {
                    variable,
                    origin: prospective.variable(variable)?.origin,
                    reason,
                }),
            }
        }

        if unresolved.is_empty() {
            Ok(ScopeSolutionPlan { scope, resolutions })
        } else {
            Err(SolverError::UnsolvedExistentials { scope, unresolved })
        }
    }

    fn apply_scope_solution_plan(&mut self, plan: ScopeSolutionPlan) {
        debug_assert_eq!(self.active_scopes.last().copied(), Some(plan.scope));
        for (variable, resolution) in plan.resolutions {
            debug_assert_eq!(
                self.variables[variable.index].state,
                ExistentialState::Unsolved
            );
            self.variables[variable.index].state = match resolution {
                PlannedResolution::Solved(term) => ExistentialState::Solved(term),
                PlannedResolution::Poisoned => ExistentialState::Poisoned,
            };
        }
    }

    fn plan_variable(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        prospective: &impl SolverStateView,
    ) -> Result<VariablePlan, SolverError> {
        let record = prospective.variable(variable)?;
        let bounds = &record.bounds;
        if self.ground_type_term_knowledge(types, record.declared_type, prospective)?
            == GroundTypeKnowledge::Poisoned
        {
            return Ok(VariablePlan::Resolution(PlannedResolution::Poisoned));
        }
        if self.constraint_set_is_poisoned(types, bounds, prospective)? {
            return Ok(VariablePlan::Resolution(PlannedResolution::Poisoned));
        }
        if let Some(result) =
            self.check_crossed_true_subtype_bounds(types, variable, bounds, prospective)?
        {
            return Ok(result);
        }

        let exact = Self::exact_constraints(bounds);
        if !exact.is_empty() {
            return self.plan_from_exact_constraints(types, variable, &exact, prospective);
        }

        let candidates = Self::preferred_candidate_constraints(bounds, record.preference);
        if candidates.is_empty() {
            let reason = if bounds.is_empty() {
                UnsolvedExistentialReason::Unconstrained
            } else {
                UnsolvedExistentialReason::Indeterminate
            };
            return Ok(VariablePlan::Unsolved(reason));
        }

        self.plan_from_directional_candidates(types, variable, &candidates, prospective)
    }

    /// Finds recovery knowledge before relation or preference branching.
    ///
    /// Poison belongs to the complete constraint set, not to whichever lane
    /// happens to supply a candidate. Inspecting every endpoint here prevents a
    /// non-preferred bound or conformance request from being hidden by an earlier
    /// contradiction or an empty preferred candidate pool.
    fn constraint_set_is_poisoned(
        &self,
        types: &TypeStore,
        bounds: &ExistentialBounds,
        prospective: &impl SolverStateView,
    ) -> Result<bool, SolverError> {
        let mut poisoned = false;
        for bound in bounds
            .value_equalities
            .iter()
            .chain(&bounds.type_identities)
            .chain(&bounds.true_subtyping.lower)
            .chain(&bounds.true_subtyping.upper)
            .chain(&bounds.convertibility.lower)
            .chain(&bounds.convertibility.upper)
        {
            if self.ground_term_knowledge(types, bound.endpoint, prospective)?
                == GroundTermKnowledge::Poisoned
            {
                poisoned = true;
            }
        }
        for goal in &bounds.conformances {
            if self.ground_term_knowledge(types, goal.interface_term, prospective)?
                == GroundTermKnowledge::Poisoned
            {
                poisoned = true;
            }
        }
        Ok(poisoned)
    }

    fn exact_constraints(bounds: &ExistentialBounds) -> Vec<(SolverTermID, ConstraintSite)> {
        let mut exact = Vec::new();
        exact.extend(bounds.value_equalities.iter().map(|bound| {
            (
                bound.endpoint,
                ConstraintSite {
                    relation: ConstraintRelation::ValueEquality,
                    direction: ConstraintDirection::Exact,
                    origin: bound.origin,
                },
            )
        }));
        exact.extend(bounds.type_identities.iter().map(|bound| {
            (
                bound.endpoint,
                ConstraintSite {
                    relation: ConstraintRelation::TypeIdentity,
                    direction: ConstraintDirection::Exact,
                    origin: bound.origin,
                },
            )
        }));
        exact
    }

    fn preferred_candidate_constraints(
        bounds: &ExistentialBounds,
        preference: SolutionPreference,
    ) -> Vec<(SolverTermID, ConstraintSite)> {
        let (preferred_true_subtyping, preferred_convertibility, preferred_direction) =
            match preference {
                SolutionPreference::Least => (
                    &bounds.true_subtyping.lower,
                    &bounds.convertibility.lower,
                    ConstraintDirection::Lower,
                ),
                SolutionPreference::Greatest => (
                    &bounds.true_subtyping.upper,
                    &bounds.convertibility.upper,
                    ConstraintDirection::Upper,
                ),
            };
        let mut candidates = Self::directional_constraints(
            preferred_true_subtyping,
            preferred_convertibility,
            preferred_direction,
        );
        if !candidates.is_empty() {
            return candidates;
        }

        // Preference selects an extremum when both polarities offer possible
        // answers; it does not make the opposite polarity unusable. A result
        // constraint such as `T -> Int32` supplies only an upper endpoint, yet
        // that endpoint is still the unique available answer for a
        // least-preferring variable. Fall back only when the preferred
        // collection is structurally empty. Existing but indeterminate or
        // conflicting preferred evidence must retain its own solver outcome.
        let (fallback_true_subtyping, fallback_convertibility, fallback_direction) =
            match preference {
                SolutionPreference::Least => (
                    &bounds.true_subtyping.upper,
                    &bounds.convertibility.upper,
                    ConstraintDirection::Upper,
                ),
                SolutionPreference::Greatest => (
                    &bounds.true_subtyping.lower,
                    &bounds.convertibility.lower,
                    ConstraintDirection::Lower,
                ),
            };
        candidates = Self::directional_constraints(
            fallback_true_subtyping,
            fallback_convertibility,
            fallback_direction,
        );
        candidates
    }

    fn directional_constraints(
        true_subtyping: &[Bound<SolverTermID>],
        convertibility: &[Bound<SolverTermID>],
        direction: ConstraintDirection,
    ) -> Vec<(SolverTermID, ConstraintSite)> {
        let mut candidates = Vec::new();
        candidates.extend(true_subtyping.iter().map(|bound| {
            (
                bound.endpoint,
                ConstraintSite {
                    relation: ConstraintRelation::TrueSubtyping,
                    direction,
                    origin: bound.origin,
                },
            )
        }));
        candidates.extend(convertibility.iter().map(|bound| {
            (
                bound.endpoint,
                ConstraintSite {
                    relation: ConstraintRelation::Convertibility,
                    direction,
                    origin: bound.origin,
                },
            )
        }));
        candidates
    }

    fn check_crossed_true_subtype_bounds(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        bounds: &ExistentialBounds,
        prospective: &impl SolverStateView,
    ) -> Result<Option<VariablePlan>, SolverError> {
        let mut poisoned = false;
        let mut contradiction = None;
        for lower in &bounds.true_subtyping.lower {
            for upper in &bounds.true_subtyping.upper {
                match self.ground_true_subtyping(
                    types,
                    lower.endpoint,
                    upper.endpoint,
                    prospective,
                )? {
                    GroundOracleOutcome::Proven | GroundOracleOutcome::Indeterminate => {}
                    GroundOracleOutcome::Poisoned => poisoned = true,
                    GroundOracleOutcome::Refuted => {
                        contradiction.get_or_insert(BoundContradiction {
                            variable,
                            kind: BoundContradictionKind::CrossedTrueSubtypeBounds,
                            first: ConstraintSite {
                                relation: ConstraintRelation::TrueSubtyping,
                                direction: ConstraintDirection::Lower,
                                origin: lower.origin,
                            },
                            second: ConstraintSite {
                                relation: ConstraintRelation::TrueSubtyping,
                                direction: ConstraintDirection::Upper,
                                origin: upper.origin,
                            },
                        });
                    }
                }
            }
        }

        if poisoned {
            return Ok(Some(VariablePlan::Resolution(PlannedResolution::Poisoned)));
        }
        if let Some(contradiction) = contradiction {
            return Err(SolverError::ContradictoryBounds(contradiction));
        }
        Ok(None)
    }

    fn plan_from_exact_constraints(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        exact: &[(SolverTermID, ConstraintSite)],
        prospective: &impl SolverStateView,
    ) -> Result<VariablePlan, SolverError> {
        let mut knowledge = Vec::with_capacity(exact.len());
        let mut poisoned = false;
        for (term, _) in exact.iter().copied() {
            let endpoint_knowledge = self.ground_term_knowledge(types, term, prospective)?;
            if endpoint_knowledge == GroundTermKnowledge::Poisoned {
                poisoned = true;
            }
            knowledge.push(endpoint_knowledge);
        }

        let mut comparison_was_indeterminate = false;
        let mut contradiction = None;
        for (left_index, (left, left_site)) in exact.iter().copied().enumerate() {
            for (right, right_site) in exact.iter().copied().skip(left_index + 1) {
                // Type identity is the compatibility rule as soon as either
                // endpoint constrains type identity. Requiring value equality
                // as well would silently collapse the two semantic lanes.
                let compatibility_relation = if left_site.relation
                    == ConstraintRelation::TypeIdentity
                    || right_site.relation == ConstraintRelation::TypeIdentity
                {
                    ConstraintRelation::TypeIdentity
                } else {
                    ConstraintRelation::ValueEquality
                };
                match self.ground_exact_relation(
                    types,
                    left,
                    right,
                    compatibility_relation,
                    prospective,
                )? {
                    GroundOracleOutcome::Proven => {}
                    GroundOracleOutcome::Poisoned => poisoned = true,
                    GroundOracleOutcome::Indeterminate => comparison_was_indeterminate = true,
                    GroundOracleOutcome::Refuted => {
                        contradiction.get_or_insert(BoundContradiction {
                            variable,
                            kind: BoundContradictionKind::ConflictingExactConstraints,
                            first: left_site,
                            second: right_site,
                        });
                    }
                }
            }
        }

        if poisoned {
            return Ok(VariablePlan::Resolution(PlannedResolution::Poisoned));
        }
        if let Some(contradiction) = contradiction {
            return Err(SolverError::ContradictoryBounds(contradiction));
        }
        if comparison_was_indeterminate {
            return Ok(VariablePlan::Unsolved(
                UnsolvedExistentialReason::Indeterminate,
            ));
        }

        // Value equality fixes the answer more specifically than type identity,
        // so prefer that endpoint even if collection order changes later.
        let candidate =
            exact
                .iter()
                .copied()
                .zip(knowledge.iter().copied())
                .filter(|((_, source), _)| source.relation == ConstraintRelation::ValueEquality)
                .chain(
                    exact.iter().copied().zip(knowledge.iter().copied()).filter(
                        |((_, source), _)| source.relation == ConstraintRelation::TypeIdentity,
                    ),
                )
                .find_map(|((term, source), knowledge)| match knowledge {
                    GroundTermKnowledge::Known(value) => Some(GroundCandidate {
                        term,
                        value,
                        source,
                    }),
                    GroundTermKnowledge::Poisoned | GroundTermKnowledge::Indeterminate => None,
                });
        let Some(candidate) = candidate else {
            return Ok(VariablePlan::Unsolved(
                UnsolvedExistentialReason::Indeterminate,
            ));
        };

        let check = self.check_candidate(types, variable, candidate.term, prospective)?;
        match check.outcome {
            GroundOracleOutcome::Proven => Ok(VariablePlan::Resolution(PlannedResolution::Solved(
                candidate.term,
            ))),
            GroundOracleOutcome::Poisoned => {
                Ok(VariablePlan::Resolution(PlannedResolution::Poisoned))
            }
            GroundOracleOutcome::Indeterminate => Ok(VariablePlan::Unsolved(
                UnsolvedExistentialReason::Indeterminate,
            )),
            GroundOracleOutcome::Refuted => {
                Err(SolverError::ContradictoryBounds(BoundContradiction {
                    variable,
                    kind: BoundContradictionKind::ExactConstraintRefuted,
                    first: candidate.source,
                    second: check.failed_constraint.unwrap_or(candidate.source),
                }))
            }
        }
    }

    fn plan_from_directional_candidates(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        endpoints: &[(SolverTermID, ConstraintSite)],
        prospective: &impl SolverStateView,
    ) -> Result<VariablePlan, SolverError> {
        let mut candidates = Vec::new();
        let mut poisoned = false;
        let mut endpoint_was_indeterminate = false;
        for (term, source) in endpoints.iter().copied() {
            match self.ground_term_knowledge(types, term, prospective)? {
                GroundTermKnowledge::Known(value) => {
                    if !candidates
                        .iter()
                        .any(|candidate: &GroundCandidate| candidate.value == value)
                    {
                        candidates.push(GroundCandidate {
                            term,
                            value,
                            source,
                        });
                    }
                }
                GroundTermKnowledge::Poisoned => poisoned = true,
                GroundTermKnowledge::Indeterminate => endpoint_was_indeterminate = true,
            }
        }
        if poisoned {
            return Ok(VariablePlan::Resolution(PlannedResolution::Poisoned));
        }
        if endpoint_was_indeterminate {
            return Ok(VariablePlan::Unsolved(
                UnsolvedExistentialReason::Indeterminate,
            ));
        }

        let mut admissible = Vec::new();
        let mut comparison_was_indeterminate = false;
        for candidate in candidates {
            match self
                .check_candidate(types, variable, candidate.term, prospective)?
                .outcome
            {
                GroundOracleOutcome::Proven => admissible.push(candidate),
                GroundOracleOutcome::Refuted => {}
                GroundOracleOutcome::Poisoned => {
                    return Ok(VariablePlan::Resolution(PlannedResolution::Poisoned));
                }
                GroundOracleOutcome::Indeterminate => comparison_was_indeterminate = true,
            }
        }
        if comparison_was_indeterminate || admissible.is_empty() {
            return Ok(VariablePlan::Unsolved(
                UnsolvedExistentialReason::Indeterminate,
            ));
        }
        if admissible.len() == 1 {
            return Ok(VariablePlan::Resolution(PlannedResolution::Solved(
                admissible[0].term,
            )));
        }

        self.select_extremal_candidate(types, variable, &admissible, prospective)
    }

    /// Chooses by true subtyping alone. Convertibility may admit candidates,
    /// but it never supplies ranking edges or a transitive path search.
    fn select_extremal_candidate(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        candidates: &[GroundCandidate],
        prospective: &impl SolverStateView,
    ) -> Result<VariablePlan, SolverError> {
        let preference = prospective.variable(variable)?.preference;
        let mut extremal = Vec::new();
        let mut indeterminate = false;

        for (candidate_index, candidate) in candidates.iter().enumerate() {
            let mut is_extremal = true;
            for (other_index, other) in candidates.iter().enumerate() {
                if candidate_index == other_index {
                    continue;
                }
                let (subtype, supertype) = match preference {
                    SolutionPreference::Least => (candidate.term, other.term),
                    SolutionPreference::Greatest => (other.term, candidate.term),
                };
                match self.ground_true_subtyping(types, subtype, supertype, prospective)? {
                    GroundOracleOutcome::Proven => {}
                    GroundOracleOutcome::Refuted => is_extremal = false,
                    GroundOracleOutcome::Poisoned => {
                        return Ok(VariablePlan::Resolution(PlannedResolution::Poisoned));
                    }
                    GroundOracleOutcome::Indeterminate => indeterminate = true,
                }
            }
            if is_extremal {
                extremal.push(*candidate);
            }
        }

        if !indeterminate && extremal.len() == 1 {
            Ok(VariablePlan::Resolution(PlannedResolution::Solved(
                extremal[0].term,
            )))
        } else {
            Ok(VariablePlan::Unsolved(
                UnsolvedExistentialReason::Indeterminate,
            ))
        }
    }

    fn check_candidate(
        &self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        candidate: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<CandidateCheck, SolverError> {
        let record = prospective.variable(variable)?;
        let actual_type = self.prospective_checked_type(candidate, prospective)?;
        let habitation = self.ground_true_subtyping_type_terms(
            types,
            actual_type,
            record.declared_type,
            prospective,
        )?;
        let mut result = CandidateCheck {
            outcome: habitation,
            failed_constraint: None,
        };
        for bound in &record.bounds.value_equalities {
            self.merge_candidate_check(
                &mut result,
                self.ground_value_equality(types, candidate, bound.endpoint, prospective)?,
                ConstraintSite {
                    relation: ConstraintRelation::ValueEquality,
                    direction: ConstraintDirection::Exact,
                    origin: bound.origin,
                },
            );
        }
        for bound in &record.bounds.type_identities {
            self.merge_candidate_check(
                &mut result,
                self.ground_type_identity(types, candidate, bound.endpoint, prospective)?,
                ConstraintSite {
                    relation: ConstraintRelation::TypeIdentity,
                    direction: ConstraintDirection::Exact,
                    origin: bound.origin,
                },
            );
        }
        for bound in &record.bounds.true_subtyping.lower {
            self.merge_candidate_check(
                &mut result,
                self.ground_true_subtyping(types, bound.endpoint, candidate, prospective)?,
                ConstraintSite {
                    relation: ConstraintRelation::TrueSubtyping,
                    direction: ConstraintDirection::Lower,
                    origin: bound.origin,
                },
            );
        }
        for bound in &record.bounds.true_subtyping.upper {
            self.merge_candidate_check(
                &mut result,
                self.ground_true_subtyping(types, candidate, bound.endpoint, prospective)?,
                ConstraintSite {
                    relation: ConstraintRelation::TrueSubtyping,
                    direction: ConstraintDirection::Upper,
                    origin: bound.origin,
                },
            );
        }
        for bound in &record.bounds.convertibility.lower {
            self.merge_candidate_check(
                &mut result,
                self.ground_convertibility(types, bound.endpoint, candidate, prospective)?,
                ConstraintSite {
                    relation: ConstraintRelation::Convertibility,
                    direction: ConstraintDirection::Lower,
                    origin: bound.origin,
                },
            );
        }
        for bound in &record.bounds.convertibility.upper {
            self.merge_candidate_check(
                &mut result,
                self.ground_convertibility(types, candidate, bound.endpoint, prospective)?,
                ConstraintSite {
                    relation: ConstraintRelation::Convertibility,
                    direction: ConstraintDirection::Upper,
                    origin: bound.origin,
                },
            );
        }
        for goal in &record.bounds.conformances {
            if goal.subject != variable {
                return Err(SolverError::ConformanceSubjectMismatch {
                    variable,
                    subject: goal.subject,
                });
            }
            let _interface_term = prospective.term(goal.interface_term)?;
            // later implementation supplies the conformance oracle. Until then, retaining
            // the request blocks a guess but does not hide a contradiction
            // already proved by an independent relation lane.
            self.merge_candidate_check(
                &mut result,
                GroundOracleOutcome::Indeterminate,
                ConstraintSite {
                    relation: ConstraintRelation::Conformance,
                    direction: ConstraintDirection::Proposition,
                    origin: goal.origin,
                },
            );
        }
        Ok(result)
    }

    /// Returns the checked type of the answer denoted by one candidate.
    ///
    /// An endpoint may be an occurrence of an earlier existential. Grounding
    /// that endpoint follows the scratch answer, so habitation must follow the
    /// same path instead of using the broader type stamped on the occurrence.
    fn prospective_checked_type(
        &self,
        term: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<SolverTypeTerm, SolverError> {
        let data = prospective.term(term)?;
        let SolverTermKind::Existential(variable) = &data.kind else {
            return Ok(data.checked_type);
        };
        match prospective.resolution(*variable) {
            Some(PlannedResolution::Solved(solution)) => {
                self.prospective_checked_type(solution, prospective)
            }
            Some(PlannedResolution::Poisoned) => Ok(SolverTypeTerm::Poisoned),
            None => Ok(data.checked_type),
        }
    }

    fn merge_candidate_check(
        &self,
        result: &mut CandidateCheck,
        outcome: GroundOracleOutcome,
        site: ConstraintSite,
    ) {
        match outcome {
            GroundOracleOutcome::Poisoned => {
                result.outcome = GroundOracleOutcome::Poisoned;
                result.failed_constraint = Some(site);
            }
            GroundOracleOutcome::Refuted if result.outcome != GroundOracleOutcome::Poisoned => {
                result.outcome = GroundOracleOutcome::Refuted;
                result.failed_constraint.get_or_insert(site);
            }
            GroundOracleOutcome::Indeterminate if result.outcome == GroundOracleOutcome::Proven => {
                result.outcome = GroundOracleOutcome::Indeterminate;
            }
            GroundOracleOutcome::Proven
            | GroundOracleOutcome::Refuted
            | GroundOracleOutcome::Indeterminate => {}
        }
    }

    fn ground_exact_relation(
        &self,
        types: &TypeStore,
        candidate: SolverTermID,
        endpoint: SolverTermID,
        relation: ConstraintRelation,
        prospective: &impl SolverStateView,
    ) -> Result<GroundOracleOutcome, SolverError> {
        match relation {
            ConstraintRelation::ValueEquality => {
                self.ground_value_equality(types, candidate, endpoint, prospective)
            }
            ConstraintRelation::TypeIdentity => {
                self.ground_type_identity(types, candidate, endpoint, prospective)
            }
            ConstraintRelation::TrueSubtyping
            | ConstraintRelation::Convertibility
            | ConstraintRelation::Conformance => {
                unreachable!("only exact relation lanes reach exact comparison")
            }
        }
    }

    fn ground_value_equality(
        &self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<GroundOracleOutcome, SolverError> {
        let left = self.ground_term_knowledge(types, left, prospective)?;
        let right = self.ground_term_knowledge(types, right, prospective)?;
        Ok(match (left, right) {
            (GroundTermKnowledge::Poisoned, _) | (_, GroundTermKnowledge::Poisoned) => {
                GroundOracleOutcome::Poisoned
            }
            (GroundTermKnowledge::Indeterminate, _) | (_, GroundTermKnowledge::Indeterminate) => {
                GroundOracleOutcome::Indeterminate
            }
            (GroundTermKnowledge::Known(left), GroundTermKnowledge::Known(right))
                if left == right =>
            {
                GroundOracleOutcome::Proven
            }
            (
                GroundTermKnowledge::Known(CompileTimeTerm::Concrete(_)),
                GroundTermKnowledge::Known(CompileTimeTerm::Concrete(_)),
            ) => GroundOracleOutcome::Refuted,
            (GroundTermKnowledge::Known(_), GroundTermKnowledge::Known(_)) => {
                // Symbolic terms require the compile-time normalizer and its
                // active substitution environment. Absence of that evidence
                // is indeterminate, never semantic inequality.
                GroundOracleOutcome::Indeterminate
            }
        })
    }

    fn ground_type_identity(
        &self,
        types: &TypeStore,
        left: SolverTermID,
        right: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<GroundOracleOutcome, SolverError> {
        let left = self.ground_type_value_knowledge(types, left, prospective)?;
        let right = self.ground_type_value_knowledge(types, right, prospective)?;
        Ok(match (left, right) {
            (GroundTypeKnowledge::Poisoned, _) | (_, GroundTypeKnowledge::Poisoned) => {
                GroundOracleOutcome::Poisoned
            }
            (GroundTypeKnowledge::Indeterminate, _) | (_, GroundTypeKnowledge::Indeterminate) => {
                GroundOracleOutcome::Indeterminate
            }
            (GroundTypeKnowledge::NotTypeValued, _) | (_, GroundTypeKnowledge::NotTypeValued) => {
                GroundOracleOutcome::Refuted
            }
            (GroundTypeKnowledge::Known(left), GroundTypeKnowledge::Known(right)) => {
                if left.type_id() == right.type_id() {
                    GroundOracleOutcome::Proven
                } else {
                    GroundOracleOutcome::Refuted
                }
            }
        })
    }

    fn ground_true_subtyping(
        &self,
        types: &TypeStore,
        subtype: SolverTermID,
        supertype: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<GroundOracleOutcome, SolverError> {
        let subtype = self.ground_type_value_knowledge(types, subtype, prospective)?;
        let supertype = self.ground_type_value_knowledge(types, supertype, prospective)?;
        self.classify_ground_true_subtyping(types, subtype, supertype)
    }

    fn ground_true_subtyping_type_terms(
        &self,
        types: &TypeStore,
        subtype: SolverTypeTerm,
        supertype: SolverTypeTerm,
        prospective: &impl SolverStateView,
    ) -> Result<GroundOracleOutcome, SolverError> {
        let subtype = self.ground_type_term_knowledge(types, subtype, prospective)?;
        let supertype = self.ground_type_term_knowledge(types, supertype, prospective)?;
        self.classify_ground_true_subtyping(types, subtype, supertype)
    }

    fn classify_ground_true_subtyping(
        &self,
        types: &TypeStore,
        subtype: GroundTypeKnowledge,
        supertype: GroundTypeKnowledge,
    ) -> Result<GroundOracleOutcome, SolverError> {
        let (GroundTypeKnowledge::Known(subtype), GroundTypeKnowledge::Known(supertype)) =
            (subtype, supertype)
        else {
            return Ok(Self::non_ground_type_outcome(subtype, supertype));
        };
        Ok(match types.classify_true_subtyping(subtype, supertype)? {
            TrueSubtypeRelation::Identity(_) | TrueSubtypeRelation::ProperSubtype(_) => {
                GroundOracleOutcome::Proven
            }
            TrueSubtypeRelation::Poisoned => GroundOracleOutcome::Poisoned,
            TrueSubtypeRelation::Unrelated
                if Self::type_term_is_symbolic(subtype)
                    || Self::type_term_is_symbolic(supertype) =>
            {
                GroundOracleOutcome::Indeterminate
            }
            TrueSubtypeRelation::Unrelated => GroundOracleOutcome::Refuted,
        })
    }

    fn ground_convertibility(
        &self,
        types: &TypeStore,
        source: SolverTermID,
        destination: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<GroundOracleOutcome, SolverError> {
        let source = self.ground_type_value_knowledge(types, source, prospective)?;
        let destination = self.ground_type_value_knowledge(types, destination, prospective)?;
        let (GroundTypeKnowledge::Known(source), GroundTypeKnowledge::Known(destination)) =
            (source, destination)
        else {
            return Ok(Self::non_ground_type_outcome(source, destination));
        };
        Ok(
            match types.classify_type_convertibility(source, destination)? {
                TypeConvertibilityClassification::Convertible(_) => GroundOracleOutcome::Proven,
                TypeConvertibilityClassification::Poisoned => GroundOracleOutcome::Poisoned,
                TypeConvertibilityClassification::Unrelated
                    if Self::type_term_is_symbolic(source)
                        || Self::type_term_is_symbolic(destination) =>
                {
                    GroundOracleOutcome::Indeterminate
                }
                TypeConvertibilityClassification::Unrelated => GroundOracleOutcome::Refuted,
            },
        )
    }

    fn non_ground_type_outcome(
        left: GroundTypeKnowledge,
        right: GroundTypeKnowledge,
    ) -> GroundOracleOutcome {
        match (left, right) {
            (GroundTypeKnowledge::Poisoned, _) | (_, GroundTypeKnowledge::Poisoned) => {
                GroundOracleOutcome::Poisoned
            }
            (GroundTypeKnowledge::NotTypeValued, _) | (_, GroundTypeKnowledge::NotTypeValued) => {
                GroundOracleOutcome::Refuted
            }
            (GroundTypeKnowledge::Indeterminate, _) | (_, GroundTypeKnowledge::Indeterminate) => {
                GroundOracleOutcome::Indeterminate
            }
            (GroundTypeKnowledge::Known(_), GroundTypeKnowledge::Known(_)) => {
                unreachable!("known ground types are classified by the caller")
            }
        }
    }

    fn type_term_is_symbolic(type_term: CheckedTypeTerm) -> bool {
        matches!(
            type_term.as_compile_time_term(),
            CompileTimeTerm::RigidParameter(_) | CompileTimeTerm::Compound(_)
        )
    }

    fn ground_term_knowledge(
        &self,
        types: &TypeStore,
        term: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<GroundTermKnowledge, SolverError> {
        self.validate_semantic_owner(types)?;
        match &prospective.term(term)?.kind {
            SolverTermKind::Ground(term) if term.contains_error() => {
                Ok(GroundTermKnowledge::Poisoned)
            }
            SolverTermKind::Ground(term) => Ok(GroundTermKnowledge::Known(*term)),
            SolverTermKind::Existential(variable) => {
                if let Some(resolution) = prospective.resolution(*variable) {
                    match resolution {
                        PlannedResolution::Solved(solution) => {
                            self.ground_term_knowledge(types, solution, prospective)
                        }
                        PlannedResolution::Poisoned => Ok(GroundTermKnowledge::Poisoned),
                    }
                } else {
                    Ok(GroundTermKnowledge::Indeterminate)
                }
            }
            SolverTermKind::Compound(compound) => {
                for child in compound.children() {
                    match self.ground_term_knowledge(types, child, prospective)? {
                        GroundTermKnowledge::Poisoned => {
                            return Ok(GroundTermKnowledge::Poisoned);
                        }
                        GroundTermKnowledge::Known(_) | GroundTermKnowledge::Indeterminate => {}
                    }
                }
                // Reifying and normalizing solver compounds needs the
                // compile-time term store supplied by later integration.
                Ok(GroundTermKnowledge::Indeterminate)
            }
            SolverTermKind::Poisoned => Ok(GroundTermKnowledge::Poisoned),
        }
    }

    fn ground_type_value_knowledge(
        &self,
        types: &TypeStore,
        term: SolverTermID,
        prospective: &impl SolverStateView,
    ) -> Result<GroundTypeKnowledge, SolverError> {
        Ok(
            match self.ground_term_knowledge(types, term, prospective)? {
                GroundTermKnowledge::Known(term) => match types.project_type_term(term) {
                    Ok(type_term) if types.is_error(type_term) => GroundTypeKnowledge::Poisoned,
                    Ok(type_term) => GroundTypeKnowledge::Known(type_term),
                    Err(_) => GroundTypeKnowledge::NotTypeValued,
                },
                GroundTermKnowledge::Poisoned => GroundTypeKnowledge::Poisoned,
                GroundTermKnowledge::Indeterminate => GroundTypeKnowledge::Indeterminate,
            },
        )
    }

    fn ground_type_term_knowledge(
        &self,
        types: &TypeStore,
        type_term: SolverTypeTerm,
        prospective: &impl SolverStateView,
    ) -> Result<GroundTypeKnowledge, SolverError> {
        Ok(match type_term {
            SolverTypeTerm::Ground(type_term) => {
                types.most_specific_type_of(type_term)?;
                if types.is_error(type_term) {
                    GroundTypeKnowledge::Poisoned
                } else {
                    GroundTypeKnowledge::Known(type_term)
                }
            }
            SolverTypeTerm::Existential(variable) => {
                let term = prospective.variable(variable)?.term;
                self.ground_type_value_knowledge(types, term, prospective)?
            }
            SolverTypeTerm::Compound(term) => {
                self.ground_type_value_knowledge(types, term, prospective)?
            }
            SolverTypeTerm::Poisoned => GroundTypeKnowledge::Poisoned,
        })
    }
}
