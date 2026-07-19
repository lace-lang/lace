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
//! of those variables while compacting reachable terms. The plan validates the
//! exact parent world, active scope stack, and revision and builds a complete
//! prospective parent before performing any mutation. Once that validation
//! succeeds, applying the plan consists only of infallible vector appends and
//! indexed replacements.

use std::ops::{Deref, DerefMut};

use lace_diagnostics::Diagnostic;

use crate::TypeStore;

use super::solving::{Bound, ConformanceGoal, DirectedBounds, ExistentialBounds};
use super::{
    ExistentialState, ExistentialVariable, ExistentialVariableID, Solver, SolverCompoundTerm,
    SolverError, SolverOwnerID, SolverScope, SolverScopeID, SolverTerm, SolverTermID,
    SolverTermKind, SolverTypeTerm,
};

/// One speculative world with a uniquely owned view of its immediate parent.
///
/// Dropping this value rejects the speculative work: the parent is never
/// borrowed mutably and no rollback is required. [`ChildSolverWorld::finish`]
/// consumes the child and returns the only object that can request a commit.
#[derive(Debug)]
pub(super) struct ChildSolverWorld {
    solver: Solver,
    baseline: ChildBaseline,
}

/// Parent facts captured at child creation and used to derive a minimal delta.
#[derive(Clone, Debug)]
struct ChildBaseline {
    parent_owner: SolverOwnerID,
    parent_revision: u64,
    parent_active_scopes: Vec<SolverScopeID>,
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
    child: Solver,
    baseline: ChildBaseline,
    committed: bool,
}

/// A fully validated parent mutation with no remaining fallible operation.
#[derive(Debug)]
struct WorldApplyPlan {
    new_terms: Vec<SolverTerm>,
    variable_patches: Vec<(usize, ExistentialVariable)>,
    diagnostics: Vec<Diagnostic>,
}

impl WorldApplyPlan {
    fn changes_parent(&self) -> bool {
        !self.new_terms.is_empty()
            || !self.variable_patches.is_empty()
            || !self.diagnostics.is_empty()
    }
}

impl Solver {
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
        if self.active_scopes != transaction.baseline.parent_active_scopes {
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
        for (index, patch) in plan.variable_patches {
            self.variables[index] = patch;
        }
        self.diagnostics.extend(plan.diagnostics);
        if let Some(revision) = committed_revision {
            self.revision = revision;
        }
        transaction.committed = true;
        Ok(())
    }
}

impl ChildSolverWorld {
    fn from_parent(parent: &Solver) -> Self {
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
        let baseline = ChildBaseline {
            parent_owner: parent.owner,
            parent_revision: parent.revision,
            parent_active_scopes: parent.active_scopes.clone(),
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
            solver: Solver {
                owner: child_owner,
                semantic_owner: parent.semantic_owner,
                revision: 0,
                terms,
                variables,
                scopes,
                active_scopes,
                diagnostics: parent.diagnostics.clone(),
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

    /// Validates local closure and parent-patch viability without mutation.
    pub(super) fn finish(self, types: &TypeStore) -> Result<WorldTransaction, SolverError> {
        self.solver.validate_semantic_owner(types)?;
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
        if self.solver.scopes.len() < self.baseline.scope_count
            || self.solver.scopes[..self.baseline.scope_count] != self.baseline.scopes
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
        for (local_index, variable) in self.solver.variables[self.baseline.variable_count..]
            .iter()
            .enumerate()
        {
            let variable_id = ExistentialVariableID {
                owner: self.solver.owner,
                index: self.baseline.variable_count + local_index,
            };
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

        Ok(WorldTransaction {
            child: self.solver,
            baseline: self.baseline,
            committed: false,
        })
    }
}

impl Deref for ChildSolverWorld {
    type Target = Solver;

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
                    protocol: self.term_id(goal.protocol),
                    origin: goal.origin,
                })
                .collect(),
        }
    }

    fn variable(&self, variable: &ExistentialVariable) -> ExistentialVariable {
        ExistentialVariable {
            scope: self.scope_id(variable.scope),
            term: self.term_id(variable.term),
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
    parent: &'world Solver,
    transaction: &'world WorldTransaction,
    term_map: Vec<Option<SolverTermID>>,
    visiting_terms: Vec<bool>,
    visiting_variables: Vec<bool>,
    new_terms: Vec<SolverTerm>,
}

impl<'world> WorldPlanBuilder<'world> {
    fn new(parent: &'world Solver, transaction: &'world WorldTransaction) -> Self {
        let term_count = transaction.child.terms.len();
        let variable_count = transaction.child.variables.len();
        Self {
            parent,
            transaction,
            term_map: vec![None; term_count],
            visiting_terms: vec![false; term_count],
            visiting_variables: vec![false; variable_count],
            new_terms: Vec::new(),
        }
    }

    fn build(mut self, types: &TypeStore) -> Result<WorldApplyPlan, SolverError> {
        let baseline = &self.transaction.baseline;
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

        let changed_indexes = (0..baseline.variable_count)
            .filter(|index| self.transaction.child.variables[*index] != baseline.variables[*index])
            .collect::<Vec<_>>();
        let mut variable_patches = Vec::with_capacity(changed_indexes.len());
        for index in changed_indexes {
            let patch = self.materialize_parent_variable(types, index)?;
            variable_patches.push((index, patch));
        }
        let diagnostics = self.transaction.child.diagnostics[baseline.diagnostic_count..].to_vec();
        let plan = WorldApplyPlan {
            new_terms: std::mem::take(&mut self.new_terms),
            variable_patches,
            diagnostics,
        };
        self.validate_plan(types, &plan)?;
        Ok(plan)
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
        let bounds = ExistentialBounds {
            value_equalities: variable
                .bounds
                .value_equalities
                .iter()
                .map(|bound| self.materialize_bound(types, bound))
                .collect::<Result<_, _>>()?,
            type_identities: variable
                .bounds
                .type_identities
                .iter()
                .map(|bound| self.materialize_bound(types, bound))
                .collect::<Result<_, _>>()?,
            true_subtyping: self.materialize_directed(types, &variable.bounds.true_subtyping)?,
            convertibility: self.materialize_directed(types, &variable.bounds.convertibility)?,
            conformances: variable
                .bounds
                .conformances
                .iter()
                .map(|goal| {
                    Ok(ConformanceGoal {
                        subject: self.materialize_variable_id(goal.subject)?,
                        protocol: self.materialize_term(types, goal.protocol)?,
                        origin: goal.origin,
                    })
                })
                .collect::<Result<_, SolverError>>()?,
        };
        let materialized = ExistentialVariable {
            scope: self.materialize_scope_id(variable.scope)?,
            term: self.materialize_term(types, variable.term)?,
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
            || materialized.declared_type != parent.declared_type
            || materialized.preference != parent.preference
            || materialized.origin != parent.origin
            || parent_id.index != index
        {
            return Err(SolverError::ChildWorldModifiedParentState);
        }
        Ok(materialized)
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
            SolverTermKind::Existential(variable)
                if variable.index >= self.transaction.baseline.variable_count =>
            {
                self.materialize_local_variable_term(types, variable)?
            }
            SolverTermKind::Existential(variable) => self.parent.variables[variable.index].term,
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
            SolverTypeTerm::Existential(variable)
                if variable.index < self.transaction.baseline.variable_count =>
            {
                Ok(SolverTypeTerm::Existential(ExistentialVariableID {
                    owner: self.parent.owner,
                    index: variable.index,
                }))
            }
            SolverTypeTerm::Existential(variable) => {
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
        if variable.index >= self.transaction.baseline.variable_count {
            return Err(SolverError::EscapingChildVariable { variable });
        }
        Ok(ExistentialVariableID {
            owner: self.parent.owner,
            index: variable.index,
        })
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
        self.new_terms.push(term);
        id
    }

    fn validate_plan(&self, types: &TypeStore, plan: &WorldApplyPlan) -> Result<(), SolverError> {
        let mut prospective = self.parent.clone();
        prospective.terms.extend(plan.new_terms.iter().cloned());
        for (index, patch) in &plan.variable_patches {
            prospective.variables[*index] = patch.clone();
        }
        for (index, _) in &plan.variable_patches {
            let variable = ExistentialVariableID {
                owner: prospective.owner,
                index: *index,
            };
            let record = prospective.variable(variable)?.clone();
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
                .chain(record.bounds.conformances.iter().map(|goal| goal.protocol))
                .chain(match record.state {
                    ExistentialState::Solved(solution) => Some(solution),
                    ExistentialState::Unsolved | ExistentialState::Poisoned => None,
                })
            {
                for referenced in prospective.term_references(endpoint)? {
                    if !prospective.variable_is_visible_to(referenced, variable)? {
                        return Err(SolverError::InvisibleVariable {
                            variable,
                            referenced,
                        });
                    }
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
    use crate::{CompileTimeTerm, SemanticProgramID, UniverseLevel};

    use super::super::{InferenceIsland, InferenceOrigin, SolutionPreference};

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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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

        let make_candidate = |parent: &Solver| {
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
        let mut parent = Solver::new(&types);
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
        let mut parent = Solver::new(&types);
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
    fn contradiction_open_locals_wrong_parent_and_staleness_are_atomic() {
        let types = types();
        let mut parent = Solver::new(&types);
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

        let child = parent.child_world();
        let mut transaction = child.finish(&types).unwrap();
        let mut wrong_parent = Solver::new(&types);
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
        assert!(parent.variable(variable).unwrap().bounds.is_empty());

        parent.poison(variable).unwrap();
        parent.close_scope(&types, scope).unwrap();
    }
}
