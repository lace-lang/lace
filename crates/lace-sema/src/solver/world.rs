//! Isolated solver worlds and parent-bound commit transactions.
//!
//! Speculation owns a snapshot whose IDs are rewritten to a fresh world owner.
//! The fresh owner prevents a candidate-local handle from accidentally naming
//! a parent allocation at the same arena index. Finishing retains the complete
//! child snapshot and its baseline in an opaque transaction. At commit, that
//! evidence is reduced to patches on parent variables, the ordered diagnostic
//! suffix, and only those child-local terms reachable from a patch.
//!
//! Candidate-local scopes and variables never enter that delta. Scope exit
//! must solve every local variable first; commit planning then zonks occurrences
//! of those variables while compacting reachable terms. Articulation variables
//! are the deliberate exception: their persistent placement records say which
//! inherited variable they precede, so a selected candidate can extend the
//! parent's ordered context without confusing arena allocation order with
//! visibility order.
//!
//! The planner reserves parent identities for every exported variable and its
//! occurrence term before it remaps a single edge. It then replays the declared
//! insertions over inherited scope order and validates a complete prospective
//! parent. Once that validation succeeds, applying the plan consists only of
//! infallible vector appends and indexed replacements.

use std::ops::{Deref, DerefMut};

use lace_diagnostics::Diagnostic;

use crate::TypeStore;

use super::solving::{Bound, ConformanceGoal, DirectedBounds, ExistentialBounds};
use super::{
    ExistentialPlacement, ExistentialState, ExistentialVariable, ExistentialVariableID,
    InferenceRootRecord, InferenceWorldState, SolverCompoundTerm, SolverError, SolverOwnerID,
    SolverScope, SolverScopeID, SolverTerm, SolverTermID, SolverTermKind, SolverTypeTerm,
};

/// One speculative world with a uniquely owned view of its immediate parent.
///
/// Dropping this value rejects the speculative work: the parent is never
/// borrowed mutably and no rollback is required. [`ChildSolverWorld::finish`]
/// consumes the child and returns the only object that can request a commit.
#[derive(Debug)]
pub(super) struct ChildSolverWorld {
    solver: InferenceWorldState,
    baseline: ChildBaseline,
}

/// Parent facts captured at child creation and used to derive a minimal delta.
#[derive(Clone, Debug)]
struct ChildBaseline {
    parent_owner: SolverOwnerID,
    parent_revision: u64,
    parent_active_scopes: Vec<SolverScopeID>,
    parent_root: Option<InferenceRootRecord>,
    child_root: Option<InferenceRootRecord>,
    term_count: usize,
    variable_count: usize,
    scope_count: usize,
    diagnostic_count: usize,
    diagnostics: Vec<Diagnostic>,
    terms: Vec<SolverTerm>,
    variables: Vec<ExistentialVariable>,
    scopes: Vec<SolverScope>,
}

/// Opaque, immediate-parent-bound permission to apply one successful child.
///
/// Commit takes this value by mutable reference so repeated attempts have a
/// structured runtime result. Only a successful commit consumes its authority;
/// wrong-parent and stale failures leave both parent and transaction unchanged.
#[derive(Debug)]
pub(super) struct WorldTransaction {
    child: InferenceWorldState,
    baseline: ChildBaseline,
    committed: bool,
}

/// A fully validated parent mutation with no remaining fallible operation.
#[derive(Debug)]
struct WorldApplyPlan {
    new_terms: Vec<SolverTerm>,
    new_variables: Vec<ExistentialVariable>,
    variable_patches: Vec<(usize, ExistentialVariable)>,
    scope_order_patches: Vec<(usize, Vec<ExistentialVariableID>)>,
    diagnostics: Vec<Diagnostic>,
}

impl WorldApplyPlan {
    fn changes_parent(&self) -> bool {
        !self.new_terms.is_empty()
            || !self.new_variables.is_empty()
            || !self.variable_patches.is_empty()
            || !self.scope_order_patches.is_empty()
            || !self.diagnostics.is_empty()
    }
}

impl InferenceWorldState {
    /// Forks an isolated child whose handles cannot alias this world's handles.
    pub(super) fn child_world(&self) -> ChildSolverWorld {
        ChildSolverWorld::from_parent(self)
    }

    /// Atomically applies one transaction to the exact world that created it.
    pub(super) fn commit_world(
        &mut self,
        types: &TypeStore,
        transaction: &mut WorldTransaction,
    ) -> Result<(), SolverError> {
        self.validate_semantic_owner(types)?;
        if transaction.committed {
            return Err(SolverError::WorldTransactionAlreadyCommitted);
        }
        if self.owner != transaction.baseline.parent_owner {
            return Err(SolverError::WrongWorldTransactionParent);
        }
        if self.active_scopes != transaction.baseline.parent_active_scopes
            || self.root != transaction.baseline.parent_root
        {
            return Err(SolverError::WorldTransactionParentScopesChanged);
        }
        if self.revision != transaction.baseline.parent_revision {
            return Err(SolverError::StaleWorldTransaction {
                expected_revision: transaction.baseline.parent_revision,
                actual_revision: self.revision,
            });
        }

        let plan = WorldPlanBuilder::new(self, transaction).build(types)?;
        let changed = plan.changes_parent();
        let committed_revision = changed.then(|| {
            self.revision
                .checked_add(1)
                .expect("a solver world revision cannot overflow in one compiler request")
        });
        self.terms.extend(plan.new_terms);
        self.variables.extend(plan.new_variables);
        for (index, patch) in plan.variable_patches {
            self.variables[index] = patch;
        }
        for (index, variables) in plan.scope_order_patches {
            self.scopes[index].variables = variables;
        }
        self.diagnostics.extend(plan.diagnostics);
        if let Some(revision) = committed_revision {
            self.revision = revision;
        }
        transaction.committed = true;
        Ok(())
    }
}

impl WorldTransaction {
    /// Forks a speculative grandchild from this sealed child snapshot.
    pub(super) fn child_world(&self) -> ChildSolverWorld {
        self.child.child_world()
    }

    /// Composes one immediate-child transaction into this sealed snapshot.
    pub(super) fn commit_child_world(
        &mut self,
        types: &TypeStore,
        transaction: &mut WorldTransaction,
    ) -> Result<(), SolverError> {
        self.child.commit_world(types, transaction)
    }

    /// Zonk one term only after this transaction has passed finish validation.
    pub(super) fn finalize_candidate_term(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<super::CompileTimeTerm, SolverError> {
        self.child.finalize_term(types, term)
    }

    /// Runs the ordinary ground classifier against a sealed candidate world.
    pub(super) fn enforce_checked_type_convertibility(
        &self,
        types: &TypeStore,
        source: super::CheckedTypeTerm,
        destination: super::CheckedTypeTerm,
    ) -> Result<
        super::RelationEnforcement<
            super::TypeConvertibilityEvidence,
            super::relations::TypeConvertibilityObligation,
        >,
        SolverError,
    > {
        self.child
            .enforce_checked_type_convertibility(types, source, destination)
    }
}

impl ChildSolverWorld {
    fn from_parent(parent: &InferenceWorldState) -> Self {
        let child_owner = SolverOwnerID::fresh();
        let remap = OwnerRemap {
            source: parent.owner,
            destination: child_owner,
        };
        let terms = parent
            .terms
            .iter()
            .map(|term| remap.term(term))
            .collect::<Vec<_>>();
        let variables = parent
            .variables
            .iter()
            .map(|variable| remap.variable(variable))
            .collect::<Vec<_>>();
        let scopes = parent
            .scopes
            .iter()
            .map(|scope| remap.scope(scope))
            .collect::<Vec<_>>();
        let active_scopes = parent
            .active_scopes
            .iter()
            .copied()
            .map(|scope| remap.scope_id(scope))
            .collect();
        let child_root = parent.root.map(|root| remap.root(root));
        let baseline = ChildBaseline {
            parent_owner: parent.owner,
            parent_revision: parent.revision,
            parent_active_scopes: parent.active_scopes.clone(),
            parent_root: parent.root,
            child_root,
            term_count: parent.terms.len(),
            variable_count: parent.variables.len(),
            scope_count: parent.scopes.len(),
            diagnostic_count: parent.diagnostics.len(),
            diagnostics: parent.diagnostics.clone(),
            terms: terms.clone(),
            variables: variables.clone(),
            scopes: scopes.clone(),
        };

        Self {
            solver: InferenceWorldState {
                owner: child_owner,
                semantic_owner: parent.semantic_owner,
                revision: 0,
                terms,
                variables,
                scopes,
                active_scopes,
                diagnostics: parent.diagnostics.clone(),
                root: child_root,
            },
            baseline,
        }
    }

    /// Maps a term visible in the immediate parent into this world's owner.
    pub(super) fn parent_term(&self, term: SolverTermID) -> Result<SolverTermID, SolverError> {
        if term.owner != self.baseline.parent_owner {
            return Err(SolverError::ForeignSolverTerm { term });
        }
        if term.index >= self.baseline.term_count {
            return Err(SolverError::UnknownSolverTerm { term });
        }
        Ok(SolverTermID {
            owner: self.solver.owner,
            index: term.index,
        })
    }

    /// Maps a variable visible in the immediate parent into this world's owner.
    pub(super) fn parent_variable(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<ExistentialVariableID, SolverError> {
        if variable.owner != self.baseline.parent_owner {
            return Err(SolverError::ForeignExistential { variable });
        }
        if variable.index >= self.baseline.variable_count {
            return Err(SolverError::UnknownExistential { variable });
        }
        Ok(ExistentialVariableID {
            owner: self.solver.owner,
            index: variable.index,
        })
    }

    /// Maps a scope visible in the immediate parent into this world's owner.
    pub(super) fn parent_scope(&self, scope: SolverScopeID) -> Result<SolverScopeID, SolverError> {
        if scope.owner != self.baseline.parent_owner {
            return Err(SolverError::ForeignSolverScope { scope });
        }
        if scope.index >= self.baseline.scope_count {
            return Err(SolverError::UnknownSolverScope { scope });
        }
        Ok(SolverScopeID {
            owner: self.solver.owner,
            index: scope.index,
        })
    }

    /// Identifies child allocations whose placement deliberately extends an
    /// inherited ordered context.
    ///
    /// An insertion can target an earlier exported articulation. Allocation is
    /// append-only and a target must already exist, so one forward scan computes
    /// that transitive, acyclic export set.
    fn exported_articulation_indexes(&self) -> Result<Vec<usize>, SolverError> {
        let mut exported = Vec::new();
        for index in self.baseline.variable_count..self.solver.variables.len() {
            let variable = &self.solver.variables[index];
            let ExistentialPlacement::ArticulatedBefore { target } = variable.placement else {
                continue;
            };
            self.solver.validate_scope(variable.scope)?;
            self.solver.validate_variable(target)?;
            let target_crosses_boundary =
                target.index < self.baseline.variable_count || exported.contains(&target.index);
            if !target_crosses_boundary {
                continue;
            }
            let target_record = self.solver.variable(target)?;
            if variable.scope != target_record.scope
                || variable.scope.index >= self.baseline.scope_count
                || !self.baseline.scopes[variable.scope.index].open
                || !self.solver.scopes[variable.scope.index].open
                || !self.solver.active_scopes.contains(&variable.scope)
                || !self
                    .baseline
                    .parent_active_scopes
                    .iter()
                    .any(|scope| scope.index == variable.scope.index)
            {
                return Err(SolverError::ChildWorldModifiedParentScopes);
            }
            exported.push(index);
        }
        Ok(exported)
    }

    /// Replays only declared articulation insertions over inherited order.
    fn expected_inherited_scopes(
        &self,
        exported: &[usize],
    ) -> Result<Vec<SolverScope>, SolverError> {
        let mut expected = self.baseline.scopes.clone();
        for index in exported {
            let variable_id = ExistentialVariableID {
                owner: self.solver.owner,
                index: *index,
            };
            let variable = self.solver.variable(variable_id)?;
            let ExistentialPlacement::ArticulatedBefore { target } = variable.placement else {
                unreachable!("the exported set contains only articulation placements")
            };
            let order = &mut expected[variable.scope.index].variables;
            let position = order
                .iter()
                .position(|candidate| *candidate == target)
                .ok_or(SolverError::ChildWorldModifiedParentScopes)?;
            order.insert(position, variable_id);
        }
        Ok(expected)
    }

    /// Validates local closure and parent-patch viability without mutation.
    pub(super) fn finish(self, types: &TypeStore) -> Result<WorldTransaction, SolverError> {
        self.solver.validate_semantic_owner(types)?;
        self.solver.validate_structure()?;
        let parent_to_child = OwnerRemap {
            source: self.baseline.parent_owner,
            destination: self.solver.owner,
        };
        let expected_active = self
            .baseline
            .parent_active_scopes
            .iter()
            .copied()
            .map(|scope| parent_to_child.scope_id(scope))
            .collect::<Vec<_>>();
        let exported = self.exported_articulation_indexes()?;
        let expected_scopes = self.expected_inherited_scopes(&exported)?;
        if self.solver.scopes.len() < self.baseline.scope_count
            || self.solver.scopes[..self.baseline.scope_count] != expected_scopes
            || self.solver.root != self.baseline.child_root
        {
            return Err(SolverError::ChildWorldModifiedParentScopes);
        }
        if self.solver.terms.len() < self.baseline.term_count
            || self.solver.terms[..self.baseline.term_count] != self.baseline.terms
            || self.solver.variables.len() < self.baseline.variable_count
            || self.solver.diagnostics.len() < self.baseline.diagnostic_count
            || self.solver.diagnostics[..self.baseline.diagnostic_count]
                != self.baseline.diagnostics
        {
            return Err(SolverError::ChildWorldModifiedParentState);
        }
        if self.solver.active_scopes != expected_active
            || self.solver.scopes[self.baseline.scope_count..]
                .iter()
                .any(|scope| scope.open)
        {
            return Err(SolverError::ChildWorldHasOpenLocalScopes);
        }
        for index in self.baseline.variable_count..self.solver.variables.len() {
            let variable = &self.solver.variables[index];
            let variable_id = ExistentialVariableID {
                owner: self.solver.owner,
                index,
            };
            let is_exported = exported.binary_search(&index).is_ok();
            if is_exported {
                self.solver
                    .validate_variable_declared_type_visibility(variable_id)?;
                let occurrence = self.solver.term(variable.term)?;
                if occurrence.checked_type != variable.declared_type
                    || occurrence.kind != SolverTermKind::Existential(variable_id)
                {
                    return Err(SolverError::ChildWorldModifiedParentState);
                }
                if variable.state == ExistentialState::Poisoned {
                    return Err(SolverError::PoisonedChildVariable {
                        variable: variable_id,
                    });
                }
                continue;
            }
            match variable.state {
                ExistentialState::Solved(_) => {}
                ExistentialState::Unsolved => {
                    return Err(SolverError::EscapingChildVariable {
                        variable: variable_id,
                    });
                }
                ExistentialState::Poisoned => {
                    return Err(SolverError::PoisonedChildVariable {
                        variable: variable_id,
                    });
                }
            }
        }

        for index in 0..self.baseline.variable_count {
            let variable = &self.solver.variables[index];
            let baseline = &self.baseline.variables[index];
            if variable.scope != baseline.scope
                || variable.term != baseline.term
                || variable.placement != baseline.placement
                || variable.declared_type != baseline.declared_type
                || variable.preference != baseline.preference
                || variable.origin != baseline.origin
            {
                return Err(SolverError::ChildWorldModifiedParentState);
            }
        }
        self.solver.validate_world_candidate(
            types,
            &expected_active,
            self.baseline.variable_count,
        )?;
        // Exported articulations are child allocations but become members of
        // inherited open scopes. A second planning view therefore treats the
        // complete arena as inherited and proves their retained constraints
        // viable without requiring underconstrained exports to be solved.
        self.solver.validate_world_candidate(
            types,
            &expected_active,
            self.solver.variables.len(),
        )?;

        Ok(WorldTransaction {
            child: self.solver,
            baseline: self.baseline,
            committed: false,
        })
    }
}

impl Deref for ChildSolverWorld {
    type Target = InferenceWorldState;

    fn deref(&self) -> &Self::Target {
        &self.solver
    }
}

impl DerefMut for ChildSolverWorld {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.solver
    }
}

/// Rewrites every solver-local handle while retaining arena indexes.
struct OwnerRemap {
    source: SolverOwnerID,
    destination: SolverOwnerID,
}

impl OwnerRemap {
    fn root(&self, root: InferenceRootRecord) -> InferenceRootRecord {
        InferenceRootRecord {
            scope: self.scope_id(root.scope),
            boundary: root.boundary,
            phase: root.phase,
        }
    }
    fn term_id(&self, term: SolverTermID) -> SolverTermID {
        debug_assert_eq!(term.owner, self.source);
        SolverTermID {
            owner: self.destination,
            index: term.index,
        }
    }

    fn variable_id(&self, variable: ExistentialVariableID) -> ExistentialVariableID {
        debug_assert_eq!(variable.owner, self.source);
        ExistentialVariableID {
            owner: self.destination,
            index: variable.index,
        }
    }

    fn scope_id(&self, scope: SolverScopeID) -> SolverScopeID {
        debug_assert_eq!(scope.owner, self.source);
        SolverScopeID {
            owner: self.destination,
            index: scope.index,
        }
    }

    fn type_term(&self, type_term: SolverTypeTerm) -> SolverTypeTerm {
        match type_term {
            SolverTypeTerm::Ground(term) => SolverTypeTerm::Ground(term),
            SolverTypeTerm::Existential(variable) => {
                SolverTypeTerm::Existential(self.variable_id(variable))
            }
            SolverTypeTerm::Compound(term) => SolverTypeTerm::Compound(self.term_id(term)),
            SolverTypeTerm::Poisoned => SolverTypeTerm::Poisoned,
        }
    }

    fn term(&self, term: &SolverTerm) -> SolverTerm {
        let kind = match &term.kind {
            SolverTermKind::Ground(term) => SolverTermKind::Ground(*term),
            SolverTermKind::Existential(variable) => {
                SolverTermKind::Existential(self.variable_id(*variable))
            }
            SolverTermKind::Compound(SolverCompoundTerm::Application { callee, arguments }) => {
                SolverTermKind::Compound(SolverCompoundTerm::Application {
                    callee: self.term_id(*callee),
                    arguments: arguments
                        .iter()
                        .copied()
                        .map(|argument| self.term_id(argument))
                        .collect::<Vec<_>>()
                        .into_boxed_slice(),
                })
            }
            SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                intrinsic,
                arguments,
            }) => SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                intrinsic: *intrinsic,
                arguments: arguments
                    .iter()
                    .copied()
                    .map(|argument| self.term_id(argument))
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
            }),
            SolverTermKind::Poisoned => SolverTermKind::Poisoned,
        };
        SolverTerm {
            kind,
            checked_type: self.type_term(term.checked_type),
        }
    }

    fn bound(&self, bound: &Bound<SolverTermID>) -> Bound<SolverTermID> {
        Bound {
            endpoint: self.term_id(bound.endpoint),
            origin: bound.origin,
        }
    }

    fn directed(&self, bounds: &DirectedBounds<SolverTermID>) -> DirectedBounds<SolverTermID> {
        DirectedBounds {
            lower: bounds.lower.iter().map(|bound| self.bound(bound)).collect(),
            upper: bounds.upper.iter().map(|bound| self.bound(bound)).collect(),
        }
    }

    fn bounds(&self, bounds: &ExistentialBounds) -> ExistentialBounds {
        ExistentialBounds {
            value_equalities: bounds
                .value_equalities
                .iter()
                .map(|bound| self.bound(bound))
                .collect(),
            type_identities: bounds
                .type_identities
                .iter()
                .map(|bound| self.bound(bound))
                .collect(),
            true_subtyping: self.directed(&bounds.true_subtyping),
            convertibility: self.directed(&bounds.convertibility),
            conformances: bounds
                .conformances
                .iter()
                .map(|goal| ConformanceGoal {
                    subject: self.variable_id(goal.subject),
                    interface_term: self.term_id(goal.interface_term),
                    origin: goal.origin,
                })
                .collect(),
        }
    }

    fn variable(&self, variable: &ExistentialVariable) -> ExistentialVariable {
        ExistentialVariable {
            scope: self.scope_id(variable.scope),
            term: self.term_id(variable.term),
            placement: match variable.placement {
                ExistentialPlacement::ScopeEdge => ExistentialPlacement::ScopeEdge,
                ExistentialPlacement::ArticulatedBefore { target } => {
                    ExistentialPlacement::ArticulatedBefore {
                        target: self.variable_id(target),
                    }
                }
            },
            declared_type: self.type_term(variable.declared_type),
            preference: variable.preference,
            origin: variable.origin,
            bounds: self.bounds(&variable.bounds),
            state: match variable.state {
                ExistentialState::Unsolved => ExistentialState::Unsolved,
                ExistentialState::Solved(term) => ExistentialState::Solved(self.term_id(term)),
                ExistentialState::Poisoned => ExistentialState::Poisoned,
            },
        }
    }

    fn scope(&self, scope: &SolverScope) -> SolverScope {
        SolverScope {
            parent: scope.parent.map(|parent| self.scope_id(parent)),
            island: scope.island,
            variables: scope
                .variables
                .iter()
                .copied()
                .map(|variable| self.variable_id(variable))
                .collect(),
            open: scope.open,
        }
    }
}

/// Compacts a finished child into parent-owned terms and variable records.
struct WorldPlanBuilder<'world> {
    parent: &'world InferenceWorldState,
    transaction: &'world WorldTransaction,
    term_map: Vec<Option<SolverTermID>>,
    variable_map: Vec<Option<ExistentialVariableID>>,
    visiting_terms: Vec<bool>,
    visiting_variables: Vec<bool>,
    new_terms: Vec<Option<SolverTerm>>,
}

impl<'world> WorldPlanBuilder<'world> {
    fn new(parent: &'world InferenceWorldState, transaction: &'world WorldTransaction) -> Self {
        let term_count = transaction.child.terms.len();
        let variable_count = transaction.child.variables.len();
        Self {
            parent,
            transaction,
            term_map: vec![None; term_count],
            variable_map: vec![None; variable_count],
            visiting_terms: vec![false; term_count],
            visiting_variables: vec![false; variable_count],
            new_terms: Vec::new(),
        }
    }

    fn build(mut self, types: &TypeStore) -> Result<WorldApplyPlan, SolverError> {
        let baseline = &self.transaction.baseline;
        self.parent.validate_structure()?;
        self.transaction.child.validate_structure()?;
        if self.parent.terms.len() != baseline.term_count
            || self.parent.variables.len() != baseline.variable_count
            || self.parent.scopes.len() != baseline.scope_count
            || self.parent.diagnostics.len() != baseline.diagnostic_count
        {
            return Err(SolverError::StaleWorldTransaction {
                expected_revision: baseline.parent_revision,
                actual_revision: self.parent.revision,
            });
        }

        let exported = self.exported_articulation_indexes()?;
        self.validate_controlled_scope_insertions(&exported)?;
        self.preassign_articulation_ids(&exported)?;

        let mut new_variables = Vec::with_capacity(exported.len());
        for index in &exported {
            new_variables.push(self.materialize_articulation_variable(types, *index)?);
        }

        let changed_indexes = (0..baseline.variable_count)
            .filter(|index| self.transaction.child.variables[*index] != baseline.variables[*index])
            .collect::<Vec<_>>();
        let mut variable_patches = Vec::with_capacity(changed_indexes.len());
        for index in changed_indexes {
            let patch = self.materialize_parent_variable(types, index)?;
            variable_patches.push((index, patch));
        }
        let scope_order_patches = self.materialize_scope_order_patches()?;
        let diagnostics = self.transaction.child.diagnostics[baseline.diagnostic_count..].to_vec();
        let plan = WorldApplyPlan {
            new_terms: std::mem::take(&mut self.new_terms)
                .into_iter()
                .map(|term| term.ok_or(SolverError::ChildWorldModifiedParentState))
                .collect::<Result<_, _>>()?,
            new_variables,
            variable_patches,
            scope_order_patches,
            diagnostics,
        };
        self.validate_plan(types, &plan)?;
        Ok(plan)
    }

    /// Independently reconstructs the transitive articulation export set.
    fn exported_articulation_indexes(&self) -> Result<Vec<usize>, SolverError> {
        let baseline = &self.transaction.baseline;
        let child = &self.transaction.child;
        let mut exported = Vec::new();
        for index in baseline.variable_count..child.variables.len() {
            let variable = &child.variables[index];
            let ExistentialPlacement::ArticulatedBefore { target } = variable.placement else {
                continue;
            };
            child.validate_scope(variable.scope)?;
            child.validate_variable(target)?;
            let target_crosses_boundary =
                target.index < baseline.variable_count || exported.contains(&target.index);
            if !target_crosses_boundary {
                continue;
            }
            if variable.scope.index >= baseline.scope_count
                || child.variable(target)?.scope != variable.scope
                || !baseline.scopes[variable.scope.index].open
                || !child.scopes[variable.scope.index].open
                || !child.active_scopes.contains(&variable.scope)
                || !baseline
                    .parent_active_scopes
                    .iter()
                    .any(|scope| scope.index == variable.scope.index)
                || !self.parent.scopes[variable.scope.index].open
                || !self
                    .parent
                    .active_scopes
                    .iter()
                    .any(|scope| scope.index == variable.scope.index)
            {
                return Err(SolverError::ChildWorldModifiedParentScopes);
            }
            exported.push(index);
        }
        Ok(exported)
    }

    /// Proves that inherited order differs only by replaying exported inserts.
    fn validate_controlled_scope_insertions(&self, exported: &[usize]) -> Result<(), SolverError> {
        let baseline = &self.transaction.baseline;
        let child = &self.transaction.child;
        if child.scopes.len() < baseline.scope_count {
            return Err(SolverError::ChildWorldModifiedParentScopes);
        }
        let mut expected = baseline.scopes.clone();
        for index in exported {
            let variable_id = ExistentialVariableID {
                owner: child.owner,
                index: *index,
            };
            let variable = child.variable(variable_id)?;
            let ExistentialPlacement::ArticulatedBefore { target } = variable.placement else {
                return Err(SolverError::ChildWorldModifiedParentState);
            };
            let order = &mut expected[variable.scope.index].variables;
            let position = order
                .iter()
                .position(|candidate| *candidate == target)
                .ok_or(SolverError::ChildWorldModifiedParentScopes)?;
            order.insert(position, variable_id);
        }
        if child.scopes[..baseline.scope_count] != expected {
            return Err(SolverError::ChildWorldModifiedParentScopes);
        }
        Ok(())
    }

    /// Reserves all exported variable and occurrence IDs before remapping any
    /// edge.  Dependent declarations can consequently refer to an earlier
    /// articulation without making recursive allocation order observable.
    fn preassign_articulation_ids(&mut self, exported: &[usize]) -> Result<(), SolverError> {
        let child = &self.transaction.child;
        for (offset, index) in exported.iter().copied().enumerate() {
            let child_id = ExistentialVariableID {
                owner: child.owner,
                index,
            };
            let variable = child.variable(child_id)?;
            let occurrence = child.term(variable.term)?;
            if occurrence.kind != SolverTermKind::Existential(child_id)
                || occurrence.checked_type != variable.declared_type
            {
                return Err(SolverError::ChildWorldModifiedParentState);
            }
            let parent_id = ExistentialVariableID {
                owner: self.parent.owner,
                index: self.parent.variables.len() + offset,
            };
            let parent_term = SolverTermID {
                owner: self.parent.owner,
                index: self.parent.terms.len() + self.new_terms.len(),
            };
            self.variable_map[index] = Some(parent_id);
            self.term_map[variable.term.index] = Some(parent_term);
            self.new_terms.push(None);
        }
        Ok(())
    }

    fn materialize_articulation_variable(
        &mut self,
        types: &TypeStore,
        index: usize,
    ) -> Result<ExistentialVariable, SolverError> {
        let child_id = ExistentialVariableID {
            owner: self.transaction.child.owner,
            index,
        };
        let variable = self.transaction.child.variable(child_id)?.clone();
        let parent_id =
            self.variable_map[index].ok_or(SolverError::ChildWorldModifiedParentState)?;
        let parent_term =
            self.term_map[variable.term.index].ok_or(SolverError::ChildWorldModifiedParentState)?;
        let declared_type = self.materialize_type_term(types, variable.declared_type)?;
        let slot = parent_term.index - self.parent.terms.len();
        self.new_terms[slot] = Some(SolverTerm {
            kind: SolverTermKind::Existential(parent_id),
            checked_type: declared_type,
        });

        Ok(ExistentialVariable {
            scope: self.materialize_scope_id(variable.scope)?,
            term: parent_term,
            placement: match variable.placement {
                ExistentialPlacement::ArticulatedBefore { target } => {
                    ExistentialPlacement::ArticulatedBefore {
                        target: self.materialize_variable_id(target)?,
                    }
                }
                ExistentialPlacement::ScopeEdge => {
                    return Err(SolverError::ChildWorldModifiedParentState);
                }
            },
            declared_type,
            preference: variable.preference,
            origin: variable.origin,
            bounds: self.materialize_bounds(types, &variable.bounds)?,
            state: match variable.state {
                ExistentialState::Unsolved => ExistentialState::Unsolved,
                ExistentialState::Solved(solution) => {
                    ExistentialState::Solved(self.materialize_term(types, solution)?)
                }
                ExistentialState::Poisoned => {
                    return Err(SolverError::PoisonedChildVariable { variable: child_id });
                }
            },
        })
    }

    fn materialize_scope_order_patches(
        &self,
    ) -> Result<Vec<(usize, Vec<ExistentialVariableID>)>, SolverError> {
        let baseline = &self.transaction.baseline;
        let child = &self.transaction.child;
        let mut patches = Vec::new();
        for index in 0..baseline.scope_count {
            if child.scopes[index].variables == baseline.scopes[index].variables {
                continue;
            }
            let variables = child.scopes[index]
                .variables
                .iter()
                .copied()
                .map(|variable| self.materialize_variable_id(variable))
                .collect::<Result<_, _>>()?;
            patches.push((index, variables));
        }
        Ok(patches)
    }

    fn materialize_parent_variable(
        &mut self,
        types: &TypeStore,
        index: usize,
    ) -> Result<ExistentialVariable, SolverError> {
        let variable = self.transaction.child.variables[index].clone();
        let parent_id = ExistentialVariableID {
            owner: self.parent.owner,
            index,
        };
        let bounds = self.materialize_bounds(types, &variable.bounds)?;
        let materialized = ExistentialVariable {
            scope: self.materialize_scope_id(variable.scope)?,
            term: self.materialize_term(types, variable.term)?,
            placement: match variable.placement {
                ExistentialPlacement::ScopeEdge => ExistentialPlacement::ScopeEdge,
                ExistentialPlacement::ArticulatedBefore { target } => {
                    ExistentialPlacement::ArticulatedBefore {
                        target: self.materialize_variable_id(target)?,
                    }
                }
            },
            declared_type: self.materialize_type_term(types, variable.declared_type)?,
            preference: variable.preference,
            origin: variable.origin,
            bounds,
            state: match variable.state {
                ExistentialState::Unsolved => ExistentialState::Unsolved,
                ExistentialState::Solved(solution) => {
                    ExistentialState::Solved(self.materialize_term(types, solution)?)
                }
                ExistentialState::Poisoned => ExistentialState::Poisoned,
            },
        };
        let parent = &self.parent.variables[index];
        if materialized.scope != parent.scope
            || materialized.term != parent.term
            || materialized.placement != parent.placement
            || materialized.declared_type != parent.declared_type
            || materialized.preference != parent.preference
            || materialized.origin != parent.origin
            || parent_id.index != index
        {
            return Err(SolverError::ChildWorldModifiedParentState);
        }
        Ok(materialized)
    }

    fn materialize_bounds(
        &mut self,
        types: &TypeStore,
        bounds: &ExistentialBounds,
    ) -> Result<ExistentialBounds, SolverError> {
        Ok(ExistentialBounds {
            value_equalities: bounds
                .value_equalities
                .iter()
                .map(|bound| self.materialize_bound(types, bound))
                .collect::<Result<_, _>>()?,
            type_identities: bounds
                .type_identities
                .iter()
                .map(|bound| self.materialize_bound(types, bound))
                .collect::<Result<_, _>>()?,
            true_subtyping: self.materialize_directed(types, &bounds.true_subtyping)?,
            convertibility: self.materialize_directed(types, &bounds.convertibility)?,
            conformances: bounds
                .conformances
                .iter()
                .map(|goal| {
                    Ok(ConformanceGoal {
                        subject: self.materialize_variable_id(goal.subject)?,
                        interface_term: self.materialize_term(types, goal.interface_term)?,
                        origin: goal.origin,
                    })
                })
                .collect::<Result<_, SolverError>>()?,
        })
    }

    fn materialize_bound(
        &mut self,
        types: &TypeStore,
        bound: &Bound<SolverTermID>,
    ) -> Result<Bound<SolverTermID>, SolverError> {
        Ok(Bound {
            endpoint: self.materialize_term(types, bound.endpoint)?,
            origin: bound.origin,
        })
    }

    fn materialize_directed(
        &mut self,
        types: &TypeStore,
        bounds: &DirectedBounds<SolverTermID>,
    ) -> Result<DirectedBounds<SolverTermID>, SolverError> {
        Ok(DirectedBounds {
            lower: bounds
                .lower
                .iter()
                .map(|bound| self.materialize_bound(types, bound))
                .collect::<Result<_, _>>()?,
            upper: bounds
                .upper
                .iter()
                .map(|bound| self.materialize_bound(types, bound))
                .collect::<Result<_, _>>()?,
        })
    }

    fn materialize_term(
        &mut self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<SolverTermID, SolverError> {
        let child = &self.transaction.child;
        child.validate_term(term)?;
        if term.index < self.transaction.baseline.term_count {
            return Ok(SolverTermID {
                owner: self.parent.owner,
                index: term.index,
            });
        }
        if let Some(materialized) = self.term_map[term.index] {
            return Ok(materialized);
        }
        if self.visiting_terms[term.index] {
            return Err(SolverError::EscapingChildVariable {
                variable: ExistentialVariableID {
                    owner: child.owner,
                    index: self.transaction.baseline.variable_count,
                },
            });
        }
        self.visiting_terms[term.index] = true;
        let data = child.terms[term.index].clone();
        let materialized = match data.kind {
            SolverTermKind::Existential(variable) => {
                child.validate_variable(variable)?;
                if self.variable_map[variable.index].is_some() {
                    return Err(SolverError::ChildWorldModifiedParentState);
                }
                if variable.index >= self.transaction.baseline.variable_count {
                    self.materialize_local_variable_term(types, variable)?
                } else {
                    self.parent.variables[variable.index].term
                }
            }
            kind => {
                let kind = match kind {
                    SolverTermKind::Ground(term) => SolverTermKind::Ground(term),
                    SolverTermKind::Compound(SolverCompoundTerm::Application {
                        callee,
                        arguments,
                    }) => SolverTermKind::Compound(SolverCompoundTerm::Application {
                        callee: self.materialize_term(types, callee)?,
                        arguments: arguments
                            .iter()
                            .copied()
                            .map(|argument| self.materialize_term(types, argument))
                            .collect::<Result<Vec<_>, _>>()?
                            .into_boxed_slice(),
                    }),
                    SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                        intrinsic,
                        arguments,
                    }) => {
                        let expected = intrinsic.arity();
                        let actual = arguments.len();
                        if actual != expected {
                            return Err(SolverError::WrongIntrinsicArity {
                                intrinsic,
                                expected,
                                actual,
                            });
                        }
                        SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                            intrinsic,
                            arguments: arguments
                                .iter()
                                .copied()
                                .map(|argument| self.materialize_term(types, argument))
                                .collect::<Result<Vec<_>, _>>()?
                                .into_boxed_slice(),
                        })
                    }
                    SolverTermKind::Poisoned => SolverTermKind::Poisoned,
                    SolverTermKind::Existential(_) => unreachable!(),
                };
                let checked_type = self.materialize_type_term(types, data.checked_type)?;
                self.push_term(SolverTerm { kind, checked_type })
            }
        };
        self.visiting_terms[term.index] = false;
        self.term_map[term.index] = Some(materialized);
        Ok(materialized)
    }

    fn materialize_local_variable_term(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
    ) -> Result<SolverTermID, SolverError> {
        if self.visiting_variables[variable.index] {
            return Err(SolverError::EscapingChildVariable { variable });
        }
        self.visiting_variables[variable.index] = true;
        let record = self.transaction.child.variables[variable.index].clone();
        let result = match record.state {
            ExistentialState::Solved(solution) => self.materialize_term(types, solution),
            ExistentialState::Poisoned => Err(SolverError::PoisonedChildVariable { variable }),
            ExistentialState::Unsolved => Err(SolverError::EscapingChildVariable { variable }),
        };
        self.visiting_variables[variable.index] = false;
        result
    }

    fn materialize_type_term(
        &mut self,
        types: &TypeStore,
        type_term: SolverTypeTerm,
    ) -> Result<SolverTypeTerm, SolverError> {
        match type_term {
            SolverTypeTerm::Ground(term) => Ok(SolverTypeTerm::Ground(term)),
            SolverTypeTerm::Poisoned => Ok(SolverTypeTerm::Poisoned),
            SolverTypeTerm::Compound(term) => Ok(SolverTypeTerm::Compound(
                self.materialize_term(types, term)?,
            )),
            SolverTypeTerm::Existential(variable) => {
                self.transaction.child.validate_variable(variable)?;
                if variable.index < self.transaction.baseline.variable_count {
                    return Ok(SolverTypeTerm::Existential(ExistentialVariableID {
                        owner: self.parent.owner,
                        index: variable.index,
                    }));
                }
                if let Some(materialized) = self.variable_map[variable.index] {
                    return Ok(SolverTypeTerm::Existential(materialized));
                }
                if self.visiting_variables[variable.index] {
                    return Err(SolverError::EscapingChildVariable { variable });
                }
                let record = self.transaction.child.variables[variable.index].clone();
                match record.state {
                    ExistentialState::Solved(solution) => {
                        let projected =
                            self.transaction.child.project_type_term(types, solution)?;
                        self.materialize_type_term(types, projected)
                    }
                    ExistentialState::Poisoned => {
                        Err(SolverError::PoisonedChildVariable { variable })
                    }
                    ExistentialState::Unsolved => {
                        Err(SolverError::EscapingChildVariable { variable })
                    }
                }
            }
        }
    }

    fn materialize_variable_id(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<ExistentialVariableID, SolverError> {
        self.transaction.child.validate_variable(variable)?;
        if variable.index < self.transaction.baseline.variable_count {
            return Ok(ExistentialVariableID {
                owner: self.parent.owner,
                index: variable.index,
            });
        }
        self.variable_map[variable.index].ok_or(SolverError::EscapingChildVariable { variable })
    }

    fn materialize_scope_id(&self, scope: SolverScopeID) -> Result<SolverScopeID, SolverError> {
        self.transaction.child.validate_scope(scope)?;
        if scope.index >= self.transaction.baseline.scope_count {
            return Err(SolverError::ChildWorldModifiedParentScopes);
        }
        Ok(SolverScopeID {
            owner: self.parent.owner,
            index: scope.index,
        })
    }

    fn push_term(&mut self, term: SolverTerm) -> SolverTermID {
        let id = SolverTermID {
            owner: self.parent.owner,
            index: self.parent.terms.len() + self.new_terms.len(),
        };
        self.new_terms.push(Some(term));
        id
    }

    fn validate_plan(&self, types: &TypeStore, plan: &WorldApplyPlan) -> Result<(), SolverError> {
        let mut prospective = self.parent.clone();
        prospective.terms.extend(plan.new_terms.iter().cloned());
        let first_new_variable = prospective.variables.len();
        prospective
            .variables
            .extend(plan.new_variables.iter().cloned());
        for (index, patch) in &plan.variable_patches {
            prospective.variables[*index] = patch.clone();
        }
        for (index, variables) in &plan.scope_order_patches {
            prospective.scopes[*index].variables = variables.clone();
        }
        prospective.validate_structure()?;

        let changed_variables = plan
            .variable_patches
            .iter()
            .map(|(index, _)| *index)
            .chain(first_new_variable..prospective.variables.len())
            .collect::<Vec<_>>();
        let mut occurrence_terms = Vec::new();
        for index in changed_variables {
            let variable = ExistentialVariableID {
                owner: prospective.owner,
                index,
            };
            let record = prospective.variable(variable)?.clone();
            prospective.validate_scope(record.scope)?;
            prospective.validate_variable_declared_type_visibility(variable)?;

            if index >= first_new_variable {
                if occurrence_terms.contains(&record.term) {
                    return Err(SolverError::ChildWorldModifiedParentState);
                }
                occurrence_terms.push(record.term);
                let occurrence = prospective.term(record.term)?;
                if occurrence.kind != SolverTermKind::Existential(variable)
                    || occurrence.checked_type != record.declared_type
                {
                    return Err(SolverError::ChildWorldModifiedParentState);
                }
                let ExistentialPlacement::ArticulatedBefore { target } = record.placement else {
                    return Err(SolverError::ChildWorldModifiedParentState);
                };
                if prospective.variable(target)?.scope != record.scope
                    || !prospective.variable_is_visible_to(variable, target)?
                {
                    return Err(SolverError::ChildWorldModifiedParentScopes);
                }
            }

            for endpoint in record
                .bounds
                .value_equalities
                .iter()
                .chain(&record.bounds.type_identities)
                .chain(&record.bounds.true_subtyping.lower)
                .chain(&record.bounds.true_subtyping.upper)
                .chain(&record.bounds.convertibility.lower)
                .chain(&record.bounds.convertibility.upper)
                .map(|bound| bound.endpoint)
                .chain(
                    record
                        .bounds
                        .conformances
                        .iter()
                        .map(|goal| goal.interface_term),
                )
                .chain(match record.state {
                    ExistentialState::Solved(solution) => Some(solution),
                    ExistentialState::Unsolved | ExistentialState::Poisoned => None,
                })
            {
                let references = prospective.term_references(endpoint)?;
                if references.contains(&variable) {
                    return Err(SolverError::OccursCheck { variable });
                }
                for referenced in references {
                    if !prospective.variable_is_visible_to(referenced, variable)? {
                        return Err(SolverError::InvisibleVariable {
                            variable,
                            referenced,
                        });
                    }
                }
            }
            if let ExistentialState::Solved(solution) = record.state {
                let actual = prospective.checked_type(solution)?;
                if !prospective.solution_types_match(types, record.declared_type, actual)? {
                    return Err(SolverError::SolutionTypeMismatch {
                        variable,
                        expected: Box::new(record.declared_type),
                        actual: Box::new(actual),
                    });
                }
            }
        }
        prospective.validate_world_candidate(
            types,
            &self.parent.active_scopes,
            prospective.variables.len(),
        )?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use lace_diagnostics::{Diagnostic, Label, Severity};
    use lace_source::SourceManager;

    use super::*;
    use crate::{CompileTimeIntrinsic, CompileTimeTerm, SemanticProgramID, UniverseLevel};

    use super::super::{InferenceIsland, InferenceOrigin, RelationEnforcement, SolutionPreference};

    fn types() -> TypeStore {
        TypeStore::new(SemanticProgramID::fresh())
    }

    fn origin() -> InferenceOrigin {
        InferenceOrigin::synthetic()
    }

    fn diagnostic(message: &str) -> Diagnostic {
        let mut sources = SourceManager::new();
        let source = sources.add_source("world-test.lace", message);
        let span = sources
            .span(source, 0.into(), message.len().into())
            .expect("the diagnostic span is valid");
        Diagnostic::new(Severity::Error, message, Label::new(span, message))
    }

    #[test]
    fn successful_world_is_inert_until_commit_and_diagnostics_transfer_once() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the parent scope opens");
        let classifier = parent
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let variable = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .expect("T is well formed");
        let (endpoint, _) = parent
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        let mut child = parent.child_world();
        let child_variable = child.parent_variable(variable).expect("T is visible");
        let child_endpoint = child.parent_term(endpoint).expect("Int is visible");
        child
            .require_type_identity(&types, child_variable, child_endpoint, origin())
            .expect("the child records its patch");
        let expected_diagnostic = diagnostic("candidate detail");
        child.emit_diagnostic(expected_diagnostic.clone());
        let mut transaction = child.finish(&types).expect("the child is committable");

        assert!(parent.variable(variable).unwrap().bounds.is_empty());
        assert!(parent.diagnostics.is_empty());
        parent
            .commit_world(&types, &mut transaction)
            .expect("the transaction commits");
        assert_eq!(
            parent
                .variable(variable)
                .unwrap()
                .bounds
                .type_identities
                .len(),
            1
        );
        assert_eq!(parent.diagnostics, vec![expected_diagnostic]);
        let revision = parent.revision;
        assert_eq!(
            parent.commit_world(&types, &mut transaction),
            Err(SolverError::WorldTransactionAlreadyCommitted)
        );
        assert_eq!(parent.revision, revision);
        assert_eq!(parent.diagnostics.len(), 1);

        parent.poison(variable).expect("inspection recovery");
        parent.close_scope(&types, scope).expect("the scope closes");
    }

    #[test]
    fn local_variables_are_eliminated_and_only_reachable_terms_commit() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let parent_scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the parent scope opens");
        let int32_type = parent
            .ground_type(&types, types.int32())
            .expect("Int32 is owned");
        let outer = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .expect("N is well formed");
        let baseline_terms = parent.terms.len();
        let baseline_variables = parent.variables.len();
        let baseline_scopes = parent.scopes.len();

        let mut child = parent.child_world();
        let child_outer = child.parent_variable(outer).expect("N is visible");
        let kept = child
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(7)),
                types.int32(),
            )
            .expect("7 is child-local");
        let discarded = child
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(8)),
                types.int32(),
            )
            .expect("8 is child-local");
        child
            .require_value_equality(&types, child_outer, kept, origin())
            .expect("the reachable local term constrains N");
        let local_scope = child
            .open_scope(&types, InferenceIsland::Candidate)
            .expect("the candidate scope opens");
        let local = child
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .expect("the candidate-local variable is well formed");
        child
            .require_value_equality(&types, local, discarded, origin())
            .expect("the local variable has a ground answer");
        child
            .close_scope(&types, local_scope)
            .expect("the local variable solves before child exit");
        let mut transaction = child.finish(&types).expect("the child is committable");
        parent
            .commit_world(&types, &mut transaction)
            .expect("the compacted delta commits");

        assert_eq!(parent.variables.len(), baseline_variables);
        assert_eq!(parent.scopes.len(), baseline_scopes);
        assert_eq!(parent.terms.len(), baseline_terms + 1);
        let endpoint = parent.variable(outer).unwrap().bounds.value_equalities[0].endpoint;
        assert_eq!(endpoint.owner, parent.owner);
        assert_eq!(
            parent.finalize_term(&types, endpoint).unwrap(),
            CompileTimeTerm::Concrete(types.int32_value(7))
        );

        parent.poison(outer).expect("inspection recovery");
        parent
            .close_scope(&types, parent_scope)
            .expect("the parent scope closes");
    }

    #[test]
    fn inherited_solution_to_child_ground_knowledge_is_isolated_remapped_and_finalizable() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let variable = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let variable_term = parent.existential_term(variable).unwrap();
        let baseline_terms = parent.terms.len();

        let mut child = parent.child_world();
        let child_variable = child.parent_variable(variable).unwrap();
        let child_solution = child
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(42)),
                types.int32(),
            )
            .unwrap();
        child
            .solve(&types, child_variable, child_solution)
            .expect("the inherited variable accepts tentative local knowledge");
        assert_eq!(
            child.variable(child_variable).unwrap().state,
            ExistentialState::Solved(child_solution)
        );
        assert_eq!(
            parent.variable(variable).unwrap().state,
            ExistentialState::Unsolved
        );
        assert!(matches!(
            parent.finalize_term(&types, variable_term),
            Err(SolverError::UnresolvedVariable { .. })
        ));

        let mut transaction = child.finish(&types).unwrap();
        assert_eq!(
            parent.variable(variable).unwrap().state,
            ExistentialState::Unsolved
        );
        parent.commit_world(&types, &mut transaction).unwrap();

        let ExistentialState::Solved(parent_solution) = parent.variable(variable).unwrap().state
        else {
            panic!("commit must publish the tentative solution");
        };
        assert_eq!(parent_solution.owner, parent.owner);
        assert_ne!(parent_solution, child_solution);
        assert_eq!(parent.terms.len(), baseline_terms + 1);
        assert_eq!(
            parent.finalize_term(&types, variable_term).unwrap(),
            CompileTimeTerm::Concrete(types.int32_value(42))
        );

        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn reachable_compounds_are_remapped_once_and_preserve_repeated_aliases() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let variable = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let baseline_terms = parent.terms.len();

        let mut child = parent.child_world();
        let child_variable = child.parent_variable(variable).unwrap();
        let leaf = child
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(3)),
                types.int32(),
            )
            .unwrap();
        let compound = child
            .application(leaf, [leaf, leaf], int32_type)
            .expect("the child-local compound is well formed");
        for _ in 0..2 {
            child
                .require_value_equality(&types, child_variable, compound, origin())
                .expect("both constraints share one compound endpoint");
        }
        let mut transaction = child.finish(&types).unwrap();
        parent.commit_world(&types, &mut transaction).unwrap();

        assert_eq!(parent.terms.len(), baseline_terms + 2);
        let bounds = &parent.variable(variable).unwrap().bounds.value_equalities;
        assert_eq!(bounds[0].endpoint, bounds[1].endpoint);
        let SolverTermKind::Compound(SolverCompoundTerm::Application { callee, arguments }) =
            &parent.term(bounds[0].endpoint).unwrap().kind
        else {
            panic!("the reachable compound must be promoted");
        };
        assert_eq!(arguments.as_ref(), &[*callee, *callee]);
        assert_eq!(callee.owner, parent.owner);

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn poisoned_local_existentials_make_the_child_nonviable() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let parent_scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let mut child = parent.child_world();
        let local_scope = child
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let local = child
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        child.poison(local).expect("candidate recovery is local");
        child
            .close_scope(&types, local_scope)
            .expect("poison structurally closes the local scope");
        assert!(matches!(
            child.finish(&types),
            Err(SolverError::PoisonedChildVariable { .. })
        ));
        assert!(parent.variables.is_empty());
        assert!(parent.diagnostics.is_empty());

        parent.close_scope(&types, parent_scope).unwrap();
    }

    #[test]
    fn solved_local_recovery_answers_are_rejected_transitively() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let parent_scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let inherited = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();

        let mut direct = parent.child_world();
        let local_scope = direct
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let local = direct
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let poisoned = direct.poisoned_term(int32_type).unwrap();
        direct.solve(&types, local, poisoned).unwrap();
        direct.close_scope(&types, local_scope).unwrap();
        assert!(matches!(
            direct.finish(&types),
            Err(SolverError::PoisonedChildVariable { .. })
        ));

        let mut nested = parent.child_world();
        let local_scope = nested
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let local = nested
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let ground = nested
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .unwrap();
        let poisoned = nested.poisoned_term(int32_type).unwrap();
        let compound = nested.application(ground, [poisoned], int32_type).unwrap();
        nested.solve(&types, local, compound).unwrap();
        nested.close_scope(&types, local_scope).unwrap();
        assert!(matches!(
            nested.finish(&types),
            Err(SolverError::PoisonedChildVariable { .. })
        ));

        let mut inherited_recovery = parent.child_world();
        let child_inherited = inherited_recovery.parent_variable(inherited).unwrap();
        let poisoned = inherited_recovery.poisoned_term(int32_type).unwrap();
        inherited_recovery
            .require_value_equality(&types, child_inherited, poisoned, origin())
            .unwrap();
        let local_scope = inherited_recovery
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let local = inherited_recovery
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let inherited_term = inherited_recovery
            .existential_term(child_inherited)
            .unwrap();
        inherited_recovery
            .solve(&types, local, inherited_term)
            .unwrap();
        inherited_recovery.close_scope(&types, local_scope).unwrap();
        assert!(matches!(
            inherited_recovery.finish(&types),
            Err(SolverError::PoisonedChildVariable { .. })
        ));

        assert!(parent.variable(inherited).unwrap().bounds.is_empty());
        assert_eq!(
            parent.variable(inherited).unwrap().state,
            ExistentialState::Unsolved
        );
        parent.poison(inherited).unwrap();
        parent.close_scope(&types, parent_scope).unwrap();
    }

    #[test]
    fn direct_and_compound_local_occurrences_cannot_escape_to_parent_patches() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let parent_scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let inherited = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let baseline_terms = parent.terms.len();
        let baseline_revision = parent.revision;

        let mut child = parent.child_world();
        let child_inherited = child.parent_variable(inherited).unwrap();
        let local_scope = child
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let local = child
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let local_term = child.existential_term(local).unwrap();
        assert!(matches!(
            child.require_value_equality(&types, child_inherited, local_term, origin()),
            Err(SolverError::InvisibleVariable { .. })
        ));
        let compound = child
            .application(local_term, [local_term], int32_type)
            .unwrap();
        assert!(matches!(
            child.require_value_equality(&types, child_inherited, compound, origin()),
            Err(SolverError::InvisibleVariable { .. })
        ));
        assert!(child.variable(child_inherited).unwrap().bounds.is_empty());

        let answer = child
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(9)),
                types.int32(),
            )
            .unwrap();
        child.solve(&types, local, answer).unwrap();
        child.close_scope(&types, local_scope).unwrap();
        let mut transaction = child.finish(&types).unwrap();
        parent.commit_world(&types, &mut transaction).unwrap();
        assert!(parent.variable(inherited).unwrap().bounds.is_empty());
        assert_eq!(
            parent.variable(inherited).unwrap().state,
            ExistentialState::Unsolved
        );
        assert_eq!(parent.terms.len(), baseline_terms);
        assert_eq!(parent.revision, baseline_revision);

        parent.poison(inherited).unwrap();
        parent.close_scope(&types, parent_scope).unwrap();
    }

    #[test]
    fn earlier_tentative_answers_validate_unchanged_later_variables_atomically() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let earlier = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let earlier_term = parent.existential_term(earlier).unwrap();
        let dependent_type = parent.project_type_term(&types, earlier_term).unwrap();
        let later = parent
            .introduce_existential(dependent_type, SolutionPreference::Least, origin())
            .unwrap();
        let (int, _) = parent.ground_type_value(&types, types.int()).unwrap();
        let (int32, _) = parent.ground_type_value(&types, types.int32()).unwrap();
        parent
            .require_value_equality(&types, later, earlier_term, origin())
            .unwrap();
        parent
            .require_value_equality(&types, later, int32, origin())
            .unwrap();
        let baseline_revision = parent.revision;
        let baseline_later = parent.variable(later).unwrap().clone();

        let make_candidate = |parent: &InferenceWorldState| {
            let mut child = parent.child_world();
            let child_earlier = child.parent_variable(earlier).unwrap();
            let child_int = child.parent_term(int).unwrap();
            child
                .require_type_identity(&types, child_earlier, child_int, origin())
                .unwrap();
            child
        };

        let rejected_at_finish = make_candidate(&parent);
        assert!(matches!(
            rejected_at_finish.finish(&types),
            Err(SolverError::ContradictoryBounds(_))
        ));
        assert_eq!(parent.revision, baseline_revision);
        assert!(parent.variable(earlier).unwrap().bounds.is_empty());
        assert_eq!(parent.variable(later).unwrap(), &baseline_later);

        // A finished transaction cannot normally bypass the same validation.
        // Construct one internally to prove commit planning remains independently
        // atomic if its opaque invariant is ever violated by future code.
        let commit_candidate = make_candidate(&parent);
        let mut transaction = WorldTransaction {
            child: commit_candidate.solver,
            baseline: commit_candidate.baseline,
            committed: false,
        };
        assert!(matches!(
            parent.commit_world(&types, &mut transaction),
            Err(SolverError::ContradictoryBounds(_))
        ));
        assert!(!transaction.committed);
        assert_eq!(parent.revision, baseline_revision);
        assert!(parent.variable(earlier).unwrap().bounds.is_empty());
        assert_eq!(parent.variable(later).unwrap(), &baseline_later);
        assert!(matches!(
            parent.commit_world(&types, &mut transaction),
            Err(SolverError::ContradictoryBounds(_))
        ));

        parent.poison(earlier).unwrap();
        parent.poison(later).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn sibling_handles_never_alias_and_dropped_work_is_inert() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let variable = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();

        let mut first = parent.child_world();
        let _first_scope = first
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let first_variable = first
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let first_term = first
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(5)),
                types.int32(),
            )
            .unwrap();
        let mut sibling = parent.child_world();
        let sibling_variable = sibling.parent_variable(variable).unwrap();
        assert_ne!(first.owner, sibling.owner);
        assert!(matches!(
            sibling.require_value_equality(&types, sibling_variable, first_term, origin()),
            Err(SolverError::ForeignSolverTerm { .. })
        ));
        assert!(matches!(
            sibling.existential_term(first_variable),
            Err(SolverError::ForeignExistential { .. })
        ));
        drop(sibling);
        drop(first);

        {
            let mut dropped = parent.child_world();
            let child_variable = dropped.parent_variable(variable).unwrap();
            let endpoint = dropped
                .ground_term(
                    &types,
                    CompileTimeTerm::Concrete(types.int32_value(6)),
                    types.int32(),
                )
                .unwrap();
            dropped
                .require_value_equality(&types, child_variable, endpoint, origin())
                .unwrap();
            dropped.emit_diagnostic(diagnostic("discarded candidate"));
        }
        assert!(parent.variable(variable).unwrap().bounds.is_empty());
        assert!(parent.diagnostics.is_empty());

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn nested_worlds_transfer_state_only_through_each_explicit_commit() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let universe_two = parent
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .unwrap();
        let variable = parent
            .introduce_existential(universe_two, SolutionPreference::Least, origin())
            .unwrap();
        let (endpoint, _) = parent
            .ground_type_value(&types, types.type_classifier())
            .unwrap();

        let mut outer = parent.child_world();
        outer.emit_diagnostic(diagnostic("outer-before"));
        let outer_variable = outer.parent_variable(variable).unwrap();
        let outer_endpoint = outer.parent_term(endpoint).unwrap();
        let mut inner = outer.child_world();
        let inner_variable = inner.parent_variable(outer_variable).unwrap();
        let inner_endpoint = inner.parent_term(outer_endpoint).unwrap();
        inner
            .require_true_subtype_lower_bound(&types, inner_variable, inner_endpoint, origin())
            .unwrap();
        inner.emit_diagnostic(diagnostic("inner"));
        let mut inner_transaction = inner.finish(&types).unwrap();
        outer
            .commit_world(&types, &mut inner_transaction)
            .expect("inner commits only to outer");
        outer.emit_diagnostic(diagnostic("outer-after"));
        assert!(parent.variable(variable).unwrap().bounds.is_empty());
        assert!(parent.diagnostics.is_empty());

        let mut outer_transaction = outer.finish(&types).unwrap();
        parent.commit_world(&types, &mut outer_transaction).unwrap();
        assert_eq!(
            parent
                .variable(variable)
                .unwrap()
                .bounds
                .true_subtyping
                .lower
                .len(),
            1
        );
        assert_eq!(
            parent
                .diagnostics
                .iter()
                .map(|diagnostic| diagnostic.message())
                .collect::<Vec<_>>(),
            vec!["outer-before", "inner", "outer-after"]
        );

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn type_shape_articulation_is_isolated_and_commits_in_context_order() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let later = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let (callee, _) = parent.ground_type_value(&types, types.int()).unwrap();
        let baseline_revision = parent.revision();

        {
            let mut rejected = parent.child_world();
            let child_target = rejected.parent_variable(target).unwrap();
            rejected
                .introduce_articulation_before(
                    child_target,
                    classifier,
                    SolutionPreference::Least,
                    origin(),
                )
                .unwrap();
        }
        assert_eq!(parent.variables.len(), 2);
        assert_eq!(parent.scopes[scope.index].variables, vec![target, later]);
        assert_eq!(parent.revision(), baseline_revision);

        let mut child = parent.child_world();
        let child_target = child.parent_variable(target).unwrap();
        let child_later = child.parent_variable(later).unwrap();
        let child_target_term = child.existential_term(child_target).unwrap();
        let child_later_term = child.existential_term(child_later).unwrap();
        let child_callee = child.parent_term(callee).unwrap();
        let articulation = child
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let articulation_term = child.existential_term(articulation).unwrap();
        let shape = child
            .application(child_callee, [articulation_term], classifier)
            .unwrap();
        assert!(matches!(
            child
                .enforce_type_identity(&types, child_target_term, shape, origin())
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));
        assert!(matches!(
            child
                .enforce_type_identity(&types, child_later_term, articulation_term, origin())
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));
        let mut transaction = child.finish(&types).unwrap();

        assert_eq!(parent.variables.len(), 2);
        assert_eq!(parent.scopes[scope.index].variables, vec![target, later]);
        parent.commit_world(&types, &mut transaction).unwrap();

        assert_eq!(parent.variables.len(), 3);
        let articulated = parent.scopes[scope.index].variables[0];
        assert_eq!(
            parent.scopes[scope.index].variables,
            vec![articulated, target, later]
        );
        assert!(articulated.index > later.index);
        assert_eq!(
            parent.variable(articulated).unwrap().placement,
            ExistentialPlacement::ArticulatedBefore { target }
        );
        let target_bounds = &parent.variable(target).unwrap().bounds.type_identities;
        let SolverTermKind::Compound(SolverCompoundTerm::Application { arguments, .. }) =
            &parent.term(target_bounds[0].endpoint).unwrap().kind
        else {
            panic!("the target retains its articulated application shape");
        };
        assert_eq!(
            parent.term(arguments[0]).unwrap().kind,
            SolverTermKind::Existential(articulated)
        );
        assert_eq!(
            parent.variable(later).unwrap().bounds.type_identities.len(),
            1
        );

        for variable in [articulated, target, later] {
            parent.poison(variable).unwrap();
        }
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn value_shape_articulation_uses_the_same_transaction_path() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let target = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let later = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let one = parent
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .unwrap();

        let mut child = parent.child_world();
        let child_target = child.parent_variable(target).unwrap();
        let child_later = child.parent_variable(later).unwrap();
        let child_target_term = child.existential_term(child_target).unwrap();
        let child_later_term = child.existential_term(child_later).unwrap();
        let child_one = child.parent_term(one).unwrap();
        let articulation = child
            .introduce_articulation_before(
                child_target,
                int32_type,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let articulation_term = child.existential_term(articulation).unwrap();
        let sum = child
            .intrinsic_application(
                CompileTimeIntrinsic::IntegerAdd,
                [articulation_term, child_one],
                int32_type,
            )
            .unwrap();
        assert!(matches!(
            child
                .enforce_term_identity(&types, child_target_term, sum, origin())
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));
        assert!(matches!(
            child
                .enforce_term_identity(&types, child_later_term, articulation_term, origin())
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));
        let mut transaction = child.finish(&types).unwrap();
        parent.commit_world(&types, &mut transaction).unwrap();

        let articulated = parent.scopes[scope.index].variables[0];
        let target_bound = parent.variable(target).unwrap().bounds.value_equalities[0].endpoint;
        assert!(matches!(
            &parent.term(target_bound).unwrap().kind,
            SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                arguments,
            }) if parent.term(arguments[0]).unwrap().kind
                == SolverTermKind::Existential(articulated)
        ));

        for variable in [articulated, target, later] {
            parent.poison(variable).unwrap();
        }
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn exported_articulation_survives_candidate_local_elimination() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let baseline_terms = parent.terms.len();

        let mut child = parent.child_world();
        let child_target = child.parent_variable(target).unwrap();
        let local_scope = child
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let local_before = child
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let exported = child
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let local_target = child
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let local_articulation = child
            .introduce_articulation_before(
                local_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let local_after = child
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let (answer, _) = child.ground_type_value(&types, types.int()).unwrap();
        for local in [local_before, local_articulation, local_target, local_after] {
            child.solve(&types, local, answer).unwrap();
        }
        child.close_scope(&types, local_scope).unwrap();
        let mut transaction = child.finish(&types).unwrap();
        parent.commit_world(&types, &mut transaction).unwrap();

        assert_eq!(parent.variables.len(), 2);
        assert_eq!(parent.scopes.len(), 1);
        let articulated = parent.scopes[scope.index].variables[0];
        assert_eq!(articulated.index, 1);
        assert!(exported.index > articulated.index);
        assert_eq!(
            parent.scopes[scope.index].variables,
            vec![articulated, target]
        );
        assert_eq!(parent.terms.len(), baseline_terms + 1);
        let occurrence = parent.variable(articulated).unwrap().term;
        assert_eq!(occurrence.owner, parent.owner);
        assert_eq!(occurrence.index, baseline_terms);
        assert_eq!(
            parent.term(occurrence).unwrap().kind,
            SolverTermKind::Existential(articulated)
        );
        assert_eq!(
            parent
                .terms
                .iter()
                .filter(|term| term.kind == SolverTermKind::Existential(articulated))
                .count(),
            1
        );

        parent.poison(articulated).unwrap();
        parent.poison(target).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn nested_articulations_preserve_provenance_and_dependent_order() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let later = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();

        let mut outer = parent.child_world();
        let outer_target = outer.parent_variable(target).unwrap();
        let first = outer
            .introduce_articulation_before(
                outer_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let mut inner = outer.child_world();
        let inner_target = inner.parent_variable(outer_target).unwrap();
        let inner_first = inner.parent_variable(first).unwrap();
        let inner_first_type = inner
            .project_type_term(&types, inner.existential_term(inner_first).unwrap())
            .unwrap();
        inner
            .introduce_articulation_before(
                inner_first,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .expect("an inner world can articulate before a pending outer articulation");
        let second = inner
            .introduce_articulation_before(
                inner_target,
                inner_first_type,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        assert_eq!(
            inner.variable(second).unwrap().declared_type,
            SolverTypeTerm::Existential(inner_first)
        );
        let mut inner_transaction = inner.finish(&types).unwrap();
        outer.commit_world(&types, &mut inner_transaction).unwrap();
        let mut outer_transaction = outer.finish(&types).unwrap();
        parent.commit_world(&types, &mut outer_transaction).unwrap();

        let order = parent.scopes[scope.index].variables.clone();
        assert_eq!(order.len(), 5);
        assert_eq!(&order[3..], &[target, later]);
        assert_eq!(
            parent.variable(order[2]).unwrap().declared_type,
            SolverTypeTerm::Existential(order[1])
        );
        for variable in order {
            parent.poison(variable).unwrap();
        }
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn same_child_articulations_export_their_transitive_placement_chain() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();

        let mut child = parent.child_world();
        let child_target = child.parent_variable(target).unwrap();
        let first = child
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let second = child
            .introduce_articulation_before(first, classifier, SolutionPreference::Least, origin())
            .unwrap();
        let mut transaction = child.finish(&types).unwrap();
        parent.commit_world(&types, &mut transaction).unwrap();

        let order = parent.scopes[scope.index].variables.clone();
        assert_eq!(order.len(), 3);
        assert_eq!(order[2], target);
        assert_eq!(order[0].index, second.index);
        assert_eq!(order[1].index, first.index);
        assert_eq!(
            parent.variable(order[0]).unwrap().placement,
            ExistentialPlacement::ArticulatedBefore { target: order[1] }
        );
        assert_eq!(
            parent.variable(order[1]).unwrap().placement,
            ExistentialPlacement::ArticulatedBefore { target }
        );

        for variable in order {
            parent.poison(variable).unwrap();
        }
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn malformed_occurrences_visibility_and_resolutions_fail_before_oracles() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let later = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let baseline_revision = parent.revision();
        let baseline_terms = parent.terms.clone();
        let baseline_variables = parent.variables.clone();

        let mut malformed_occurrence = parent.child_world();
        let child_target = malformed_occurrence.parent_variable(target).unwrap();
        let articulation = malformed_occurrence
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let occurrence = malformed_occurrence.existential_term(articulation).unwrap();
        malformed_occurrence.solver.terms[occurrence.index].checked_type = SolverTypeTerm::Poisoned;
        assert!(matches!(
            malformed_occurrence.finish(&types),
            Err(SolverError::MalformedExistentialOccurrence { .. })
        ));

        let mut invisible_declared_type = parent.child_world();
        let child_target = invisible_declared_type.parent_variable(target).unwrap();
        let child_later = invisible_declared_type.parent_variable(later).unwrap();
        let articulation = invisible_declared_type
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let occurrence = invisible_declared_type
            .existential_term(articulation)
            .unwrap();
        let malformed_type = SolverTypeTerm::Existential(child_later);
        invisible_declared_type.solver.variables[articulation.index].declared_type = malformed_type;
        invisible_declared_type.solver.terms[occurrence.index].checked_type = malformed_type;
        assert!(matches!(
            invisible_declared_type.finish(&types),
            Err(SolverError::InvisibleDeclaredTypeVariable {
                scope: error_scope,
                referenced,
            }) if error_scope == SolverScopeID {
                owner: child_target.owner,
                index: scope.index,
            } && referenced == child_later
        ));

        let mut self_cycle = parent.child_world();
        let child_target = self_cycle.parent_variable(target).unwrap();
        let articulation = self_cycle
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let occurrence = self_cycle.existential_term(articulation).unwrap();
        self_cycle.solver.variables[articulation.index].state =
            ExistentialState::Solved(occurrence);
        assert!(matches!(
            self_cycle.finish(&types),
            Err(SolverError::OccursCheck { variable }) if variable == articulation
        ));

        let mut inconsistent_solution = parent.child_world();
        let child_target = inconsistent_solution.parent_variable(target).unwrap();
        let articulation = inconsistent_solution
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let (int, _) = inconsistent_solution
            .ground_type_value(&types, types.int())
            .unwrap();
        let (int32, _) = inconsistent_solution
            .ground_type_value(&types, types.int32())
            .unwrap();
        inconsistent_solution
            .require_type_identity(&types, articulation, int, origin())
            .unwrap();
        inconsistent_solution.solver.variables[articulation.index].state =
            ExistentialState::Solved(int32);
        assert!(matches!(
            inconsistent_solution.finish(&types),
            Err(SolverError::ResolvedVariableViolatesConstraints { variable })
                if variable == articulation
        ));

        assert_eq!(parent.revision(), baseline_revision);
        assert_eq!(parent.terms, baseline_terms);
        assert_eq!(parent.variables, baseline_variables);
        parent.poison(target).unwrap();
        parent.poison(later).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn malformed_conformance_subject_is_a_structured_non_panicking_error() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let subject = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let other = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let (interface_term, _) = parent.ground_type_value(&types, types.int()).unwrap();

        let mut child = parent.child_world();
        let child_subject = child.parent_variable(subject).unwrap();
        let child_other = child.parent_variable(other).unwrap();
        let child_interface_term = child.parent_term(interface_term).unwrap();
        child
            .require_conformance(&types, child_subject, child_interface_term, origin())
            .unwrap();
        child.solver.variables[child_subject.index]
            .bounds
            .conformances[0]
            .subject = child_other;
        assert!(matches!(
            child.finish(&types),
            Err(SolverError::ConformanceSubjectMismatch { variable, subject })
                if variable == child_subject && subject == child_other
        ));

        parent.poison(subject).unwrap();
        parent.poison(other).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn malformed_intrinsics_fail_finish_and_opaque_commit_atomically() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = parent.ground_type(&types, types.int32()).unwrap();
        let variable = parent
            .introduce_existential(int32_type, SolutionPreference::Least, origin())
            .unwrap();
        let one = parent
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .unwrap();
        let baseline_revision = parent.revision();
        let baseline_terms = parent.terms.clone();
        let baseline_variables = parent.variables.clone();

        let make_malformed_child = |parent: &InferenceWorldState| {
            let mut child = parent.child_world();
            let child_one = child.parent_term(one).unwrap();
            let application = child
                .intrinsic_application(
                    CompileTimeIntrinsic::IntegerAdd,
                    [child_one, child_one],
                    int32_type,
                )
                .unwrap();
            let SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                arguments,
                ..
            }) = &mut child.solver.terms[application.index].kind
            else {
                unreachable!()
            };
            *arguments = vec![child_one].into_boxed_slice();
            child
        };

        assert!(matches!(
            make_malformed_child(&parent).finish(&types),
            Err(SolverError::WrongIntrinsicArity {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                expected: 2,
                actual: 1,
            })
        ));

        let child = make_malformed_child(&parent);
        let mut transaction = WorldTransaction {
            child: child.solver,
            baseline: child.baseline,
            committed: false,
        };
        for _ in 0..2 {
            assert!(matches!(
                parent.commit_world(&types, &mut transaction),
                Err(SolverError::WrongIntrinsicArity {
                    intrinsic: CompileTimeIntrinsic::IntegerAdd,
                    expected: 2,
                    actual: 1,
                })
            ));
            assert!(!transaction.committed);
            assert_eq!(parent.revision(), baseline_revision);
            assert_eq!(parent.terms, baseline_terms);
            assert_eq!(parent.variables, baseline_variables);
        }

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn articulation_cannot_export_through_a_closed_inherited_scope() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let baseline_revision = parent.revision();
        let baseline_terms = parent.terms.clone();
        let baseline_variables = parent.variables.clone();

        let make_closed_child = |parent: &InferenceWorldState| {
            let mut child = parent.child_world();
            let child_target = child.parent_variable(target).unwrap();
            child
                .introduce_articulation_before(
                    child_target,
                    classifier,
                    SolutionPreference::Least,
                    origin(),
                )
                .unwrap();
            child.solver.scopes[scope.index].open = false;
            child.solver.active_scopes.clear();
            child
        };

        assert_eq!(
            make_closed_child(&parent).finish(&types).unwrap_err(),
            SolverError::ChildWorldModifiedParentScopes
        );

        let child = make_closed_child(&parent);
        let mut transaction = WorldTransaction {
            child: child.solver,
            baseline: child.baseline,
            committed: false,
        };
        for _ in 0..2 {
            assert_eq!(
                parent.commit_world(&types, &mut transaction).unwrap_err(),
                SolverError::ChildWorldModifiedParentScopes
            );
            assert!(!transaction.committed);
            assert_eq!(parent.revision(), baseline_revision);
            assert_eq!(parent.terms, baseline_terms);
            assert_eq!(parent.variables, baseline_variables);
        }

        parent.poison(target).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn contradictory_exported_articulation_is_rejected_atomically() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let baseline_revision = parent.revision();
        let baseline_terms = parent.terms.len();

        let mut child = parent.child_world();
        let child_target = child.parent_variable(target).unwrap();
        let articulation = child
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let articulation_term = child.existential_term(articulation).unwrap();
        let (int, _) = child.ground_type_value(&types, types.int()).unwrap();
        let (int32, _) = child.ground_type_value(&types, types.int32()).unwrap();
        assert!(matches!(
            child
                .enforce_type_identity(&types, articulation_term, int, origin())
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));
        assert!(matches!(
            child
                .enforce_type_identity(&types, articulation_term, int32, origin())
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));
        let result = child.finish(&types);
        assert!(
            matches!(result, Err(SolverError::ContradictoryBounds(_))),
            "{result:?}"
        );

        assert_eq!(parent.revision(), baseline_revision);
        assert_eq!(parent.terms.len(), baseline_terms);
        assert_eq!(parent.variables.len(), 1);
        assert_eq!(parent.scopes[scope.index].variables, vec![target]);
        parent.poison(target).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn articulation_staleness_and_malformed_scope_edits_are_atomic() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let target = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();

        let mut stale = parent.child_world();
        let stale_target = stale.parent_variable(target).unwrap();
        stale
            .introduce_articulation_before(
                stale_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        let mut stale_transaction = stale.finish(&types).unwrap();
        parent.ground_type_value(&types, types.int()).unwrap();
        let baseline_terms = parent.terms.len();
        let baseline_variables = parent.variables.clone();
        let baseline_order = parent.scopes[scope.index].variables.clone();
        for _ in 0..2 {
            assert!(matches!(
                parent.commit_world(&types, &mut stale_transaction),
                Err(SolverError::StaleWorldTransaction { .. })
            ));
            assert_eq!(parent.terms.len(), baseline_terms);
            assert_eq!(parent.variables, baseline_variables);
            assert_eq!(parent.scopes[scope.index].variables, baseline_order);
        }

        let mut malformed = parent.child_world();
        let malformed_target = malformed.parent_variable(target).unwrap();
        let malformed_variable = malformed
            .introduce_articulation_before(
                malformed_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        malformed.solver.variables[malformed_variable.index].placement =
            ExistentialPlacement::ScopeEdge;
        assert!(matches!(
            malformed.finish(&types),
            Err(SolverError::MalformedScopeOrder { .. })
        ));
        assert_eq!(parent.variables, baseline_variables);
        assert_eq!(parent.scopes[scope.index].variables, baseline_order);

        let mut malformed = parent.child_world();
        let malformed_target = malformed.parent_variable(target).unwrap();
        let malformed_variable = malformed
            .introduce_articulation_before(
                malformed_target,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        malformed.solver.variables[malformed_variable.index].placement =
            ExistentialPlacement::ScopeEdge;
        let mut malformed_transaction = WorldTransaction {
            child: malformed.solver,
            baseline: malformed.baseline,
            committed: false,
        };
        for _ in 0..2 {
            assert!(matches!(
                parent.commit_world(&types, &mut malformed_transaction),
                Err(SolverError::MalformedScopeOrder { .. })
            ));
        }
        assert_eq!(parent.variables, baseline_variables);
        assert_eq!(parent.scopes[scope.index].variables, baseline_order);

        let mut malformed_local = parent.child_world();
        let local_scope = malformed_local
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        let first_local = malformed_local
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let second_local = malformed_local
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let (answer, _) = malformed_local
            .ground_type_value(&types, types.int())
            .unwrap();
        malformed_local.solve(&types, first_local, answer).unwrap();
        malformed_local.solve(&types, second_local, answer).unwrap();
        malformed_local.close_scope(&types, local_scope).unwrap();
        malformed_local.solver.scopes[local_scope.index]
            .variables
            .swap(0, 1);
        assert!(matches!(
            malformed_local.finish(&types),
            Err(SolverError::MalformedScopeOrder { .. })
        ));
        assert_eq!(parent.variables, baseline_variables);
        assert_eq!(parent.scopes[scope.index].variables, baseline_order);

        parent.poison(target).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn contradiction_open_locals_wrong_parent_and_staleness_are_atomic() {
        let types = types();
        let mut parent = InferenceWorldState::new(&types);
        let scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let classifier = parent.ground_type(&types, types.type_classifier()).unwrap();
        let variable = parent
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .unwrap();
        let (int, _) = parent.ground_type_value(&types, types.int()).unwrap();
        let (int32, _) = parent.ground_type_value(&types, types.int32()).unwrap();

        let mut contradiction = parent.child_world();
        let child_variable = contradiction.parent_variable(variable).unwrap();
        let child_int = contradiction.parent_term(int).unwrap();
        let child_int32 = contradiction.parent_term(int32).unwrap();
        contradiction
            .require_type_identity(&types, child_variable, child_int, origin())
            .unwrap();
        contradiction
            .require_type_identity(&types, child_variable, child_int32, origin())
            .unwrap();
        contradiction.emit_diagnostic(diagnostic("rejected contradiction"));
        assert!(matches!(
            contradiction.finish(&types),
            Err(SolverError::ContradictoryBounds(_))
        ));
        assert!(parent.variable(variable).unwrap().bounds.is_empty());
        assert!(parent.diagnostics.is_empty());

        let mut open_local = parent.child_world();
        let local_scope = open_local
            .open_scope(&types, InferenceIsland::Candidate)
            .unwrap();
        open_local
            .introduce_existential(classifier, SolutionPreference::Least, origin())
            .expect("the local existential is well formed");
        assert!(matches!(
            open_local.close_scope(&types, local_scope),
            Err(SolverError::UnsolvedExistentials { .. })
        ));
        assert!(matches!(
            open_local.finish(&types),
            Err(SolverError::ChildWorldHasOpenLocalScopes)
        ));

        let mut nonempty = parent.child_world();
        let child_variable = nonempty.parent_variable(variable).unwrap();
        let child_int = nonempty.parent_term(int).unwrap();
        nonempty
            .require_type_identity(&types, child_variable, child_int, origin())
            .unwrap();
        nonempty
            .introduce_articulation_before(
                child_variable,
                classifier,
                SolutionPreference::Least,
                origin(),
            )
            .unwrap();
        nonempty.emit_diagnostic(diagnostic("selected candidate"));
        let mut nonempty_transaction = nonempty.finish(&types).unwrap();
        let mut wrong_parent = InferenceWorldState::new(&types);
        let wrong_revision = wrong_parent.revision();
        let wrong_terms = wrong_parent.terms.clone();
        let wrong_variables = wrong_parent.variables.clone();
        let wrong_scopes = wrong_parent.scopes.clone();
        let wrong_diagnostics = wrong_parent.diagnostics.clone();
        for _ in 0..2 {
            assert_eq!(
                wrong_parent.commit_world(&types, &mut nonempty_transaction),
                Err(SolverError::WrongWorldTransactionParent)
            );
            assert!(!nonempty_transaction.committed);
            assert_eq!(wrong_parent.revision(), wrong_revision);
            assert_eq!(wrong_parent.terms, wrong_terms);
            assert_eq!(wrong_parent.variables, wrong_variables);
            assert_eq!(wrong_parent.scopes, wrong_scopes);
            assert_eq!(wrong_parent.diagnostics, wrong_diagnostics);
        }
        parent
            .commit_world(&types, &mut nonempty_transaction)
            .expect("wrong-parent rejection leaves a rich transaction reusable");

        let expected_bounds = parent.variable(variable).unwrap().bounds.clone();
        let child = parent.child_world();
        let mut transaction = child.finish(&types).unwrap();
        let mut wrong_parent = InferenceWorldState::new(&types);
        assert_eq!(
            wrong_parent.commit_world(&types, &mut transaction),
            Err(SolverError::WrongWorldTransactionParent)
        );
        let nested_parent_scope = parent
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the active parent scope changes");
        assert_eq!(
            parent.commit_world(&types, &mut transaction),
            Err(SolverError::WorldTransactionParentScopesChanged)
        );
        parent
            .close_scope(&types, nested_parent_scope)
            .expect("the empty nested parent scope closes");
        assert!(matches!(
            parent.commit_world(&types, &mut transaction),
            Err(SolverError::StaleWorldTransaction { .. })
        ));

        let child = parent.child_world();
        let mut allocation_transaction = child.finish(&types).unwrap();
        let revision = parent.revision;
        parent
            .ground_type_value(&types, types.type_classifier())
            .expect("a parent allocation makes the snapshot stale");
        assert_eq!(parent.revision, revision + 1);
        let terms = parent.terms.len();
        assert!(matches!(
            parent.commit_world(&types, &mut allocation_transaction),
            Err(SolverError::StaleWorldTransaction { .. })
        ));
        assert_eq!(parent.terms.len(), terms);
        assert_eq!(parent.variable(variable).unwrap().bounds, expected_bounds);

        for variable in parent.scopes[scope.index].variables.clone() {
            parent.poison(variable).unwrap();
        }
        parent.close_scope(&types, scope).unwrap();
    }
}
