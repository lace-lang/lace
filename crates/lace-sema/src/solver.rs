//! Ephemeral terms and ordered scopes used while semantic inference is open.
//!
//! Durable semantic representations describe knowledge that checking has
//! already established. [`CompileTimeTerm`] therefore contains concrete and
//! rigid compile-time values, while [`CheckedTypeTerm`] proves that one such
//! value denotes a type. An inference variable is neither kind of knowledge:
//! it is a question whose answer may differ between speculative choices.
//!
//! This module gives those questions a separate owner and lifetime. A
//! [`SolverTerm`] can contain flexible variables, but it cannot be embedded in
//! HIR, a semantic query fact, or the program-owned type store. Every variable
//! records a [`SolverTypeTerm`], so `T : Type`, `N : Int`, and `value : T` use
//! the same representation without pretending that every variable is a type
//! variable.
//!
//! Scopes are ordered explicitly. A variable may mention variables in ancestor
//! scopes and variables to its left in the same scope. Arena allocation order
//! is deliberately not the source of that rule: later articulation must be
//! able to allocate a fresh variable and insert it immediately before an
//! earlier one. Closing a scope is an explicit validation boundary; unresolved
//! variables cannot silently escape through `Drop`.

#![allow(
    dead_code,
    reason = "later implementation establishes the solver kernel before later implementation integrates it into elaboration"
)]

use std::error::Error;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use lace_source::Span;

use crate::{
    CheckedTypeTerm, CompileTimeTerm, TrueSubtypeRelation, TypeID, TypeStore, TypeStoreError,
};

static NEXT_SOLVER_OWNER_ID: AtomicU64 = AtomicU64::new(1);

/// Identifies one mutable inference session within the compiler process.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct SolverOwnerID(u64);

impl SolverOwnerID {
    fn fresh() -> Self {
        Self(NEXT_SOLVER_OWNER_ID.fetch_add(1, Ordering::Relaxed))
    }
}

/// Identifies one solver-local term.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct SolverTermID {
    owner: SolverOwnerID,
    index: usize,
}

/// Identifies one flexible compile-time variable.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct ExistentialVariableID {
    owner: SolverOwnerID,
    index: usize,
}

/// Identifies one ordered inference scope.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct SolverScopeID {
    owner: SolverOwnerID,
    index: usize,
}

/// A solver-local term proven to denote a type.
///
/// Construction remains private to this module because the distinction between
/// a term and a type term is proof-relevant. In particular, an existential can
/// enter this representation only after its declared type is known to classify
/// type values.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum SolverTypeTerm {
    /// A type already established in the durable semantic model.
    Ground(CheckedTypeTerm),
    /// A type-valued existential from this solver.
    Existential(ExistentialVariableID),
    /// A compound solver term whose checked type classifies type values.
    Compound(SolverTermID),
    /// Recovery knowledge propagated after an earlier diagnostic.
    Poisoned,
}

/// Ephemeral compile-time term data.
#[derive(Clone, Debug, Eq, PartialEq)]
struct SolverTerm {
    kind: SolverTermKind,
    checked_type: SolverTypeTerm,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum SolverTermKind {
    /// Compile-time knowledge from the durable semantic model.
    Ground(CompileTimeTerm),
    /// The value to be chosen for one solver variable.
    Existential(ExistentialVariableID),
    /// Structured meaning that may contain flexible children.
    Compound(SolverCompoundTerm),
    /// Recovery knowledge propagated after an earlier diagnostic.
    Poisoned,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum SolverCompoundTerm {
    /// Application in the solver-local compile-time language.
    Application {
        callee: SolverTermID,
        arguments: Box<[SolverTermID]>,
    },
}

impl SolverCompoundTerm {
    fn children(&self) -> impl Iterator<Item = SolverTermID> + '_ {
        match self {
            Self::Application { callee, arguments } => {
                std::iter::once(*callee).chain(arguments.iter().copied())
            }
        }
    }
}

/// Whether scope-exit solving should choose the least or greatest admissible
/// answer when constraints leave more than one ordered possibility.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SolutionPreference {
    Least,
    Greatest,
}

/// Semantic role that caused an inference question to be introduced.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InferenceRole {
    Declaration,
    Statement,
    Candidate,
    Synthetic,
}

/// Durable source context for a solver-local question.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct InferenceOrigin {
    role: InferenceRole,
    span: Option<Span>,
}

impl InferenceOrigin {
    fn synthetic() -> Self {
        Self {
            role: InferenceRole::Synthetic,
            span: None,
        }
    }
}

/// Boundary at which every local inference question must be answered.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InferenceIsland {
    Declaration(Span),
    Statement(Span),
    Candidate,
    Synthetic,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ExistentialVariable {
    scope: SolverScopeID,
    term: SolverTermID,
    declared_type: SolverTypeTerm,
    preference: SolutionPreference,
    origin: InferenceOrigin,
    state: ExistentialState,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExistentialState {
    Unsolved,
    Solved(SolverTermID),
    Poisoned,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SolverScope {
    parent: Option<SolverScopeID>,
    island: InferenceIsland,
    variables: Vec<ExistentialVariableID>,
    open: bool,
}

/// Mutable owner of all ephemeral inference state for one checking request.
#[derive(Debug)]
struct Solver {
    owner: SolverOwnerID,
    semantic_owner: TypeID,
    terms: Vec<SolverTerm>,
    variables: Vec<ExistentialVariable>,
    scopes: Vec<SolverScope>,
    active_scopes: Vec<SolverScopeID>,
}

impl Solver {
    /// Creates an inference owner tied to one program-owned semantic model.
    fn new(types: &TypeStore) -> Self {
        Self {
            owner: SolverOwnerID::fresh(),
            semantic_owner: types.type_classifier().type_id(),
            terms: Vec::new(),
            variables: Vec::new(),
            scopes: Vec::new(),
            active_scopes: Vec::new(),
        }
    }

    /// Opens a scope nested beneath the current active scope.
    fn open_scope(
        &mut self,
        types: &TypeStore,
        island: InferenceIsland,
    ) -> Result<SolverScopeID, SolverError> {
        self.validate_semantic_owner(types)?;

        let scope = SolverScopeID {
            owner: self.owner,
            index: self.scopes.len(),
        };
        self.scopes.push(SolverScope {
            parent: self.active_scopes.last().copied(),
            island,
            variables: Vec::new(),
            open: true,
        });
        self.active_scopes.push(scope);

        Ok(scope)
    }

    /// Imports a durable type as a solver type term.
    fn ground_type(
        &self,
        types: &TypeStore,
        checked_type: CheckedTypeTerm,
    ) -> Result<SolverTypeTerm, SolverError> {
        self.validate_semantic_owner(types)?;
        types.most_specific_type_of(checked_type)?;

        Ok(SolverTypeTerm::Ground(checked_type))
    }

    /// Imports durable compile-time knowledge into the solver-local arena.
    fn ground_term(
        &mut self,
        types: &TypeStore,
        term: CompileTimeTerm,
        checked_type: CheckedTypeTerm,
    ) -> Result<SolverTermID, SolverError> {
        let checked_type = self.ground_type(types, checked_type)?;
        self.validate_ground_term_type(types, term, checked_type)?;

        Ok(self.allocate_term(SolverTerm {
            kind: SolverTermKind::Ground(term),
            checked_type,
        }))
    }

    /// Imports a durable type value as both a term and a proven type term.
    fn ground_type_value(
        &mut self,
        types: &TypeStore,
        checked_type: CheckedTypeTerm,
    ) -> Result<(SolverTermID, SolverTypeTerm), SolverError> {
        self.validate_semantic_owner(types)?;
        let classifier = types.most_specific_type_of(checked_type)?;
        let term = self.allocate_term(SolverTerm {
            kind: SolverTermKind::Ground(checked_type.as_compile_time_term()),
            checked_type: SolverTypeTerm::Ground(classifier),
        });

        Ok((term, SolverTypeTerm::Ground(checked_type)))
    }

    /// Allocates a typed compound only after all referenced terms are known.
    fn application(
        &mut self,
        callee: SolverTermID,
        arguments: impl IntoIterator<Item = SolverTermID>,
        checked_type: SolverTypeTerm,
    ) -> Result<SolverTermID, SolverError> {
        let arguments = arguments.into_iter().collect::<Vec<_>>();
        self.validate_type_term(checked_type)?;
        self.validate_term(callee)?;
        for argument in &arguments {
            self.validate_term(*argument)?;
        }

        Ok(self.allocate_term(SolverTerm {
            kind: SolverTermKind::Compound(SolverCompoundTerm::Application {
                callee,
                arguments: arguments.into_boxed_slice(),
            }),
            checked_type,
        }))
    }

    /// Allocates poisoned solver knowledge without treating it as a solution.
    fn poisoned_term(&mut self, checked_type: SolverTypeTerm) -> Result<SolverTermID, SolverError> {
        self.validate_type_term(checked_type)?;
        Ok(self.allocate_term(SolverTerm {
            kind: SolverTermKind::Poisoned,
            checked_type,
        }))
    }

    /// Introduces one existential at the right edge of the active scope.
    fn introduce_existential(
        &mut self,
        declared_type: SolverTypeTerm,
        preference: SolutionPreference,
        origin: InferenceOrigin,
    ) -> Result<ExistentialVariableID, SolverError> {
        let scope = self
            .active_scopes
            .last()
            .copied()
            .ok_or(SolverError::NoActiveScope)?;
        self.validate_type_term(declared_type)?;
        self.validate_declared_type_visibility(scope, declared_type)?;

        let variable = ExistentialVariableID {
            owner: self.owner,
            index: self.variables.len(),
        };
        let term = SolverTermID {
            owner: self.owner,
            index: self.terms.len(),
        };

        self.variables.push(ExistentialVariable {
            scope,
            term,
            declared_type,
            preference,
            origin,
            state: ExistentialState::Unsolved,
        });
        self.terms.push(SolverTerm {
            kind: SolverTermKind::Existential(variable),
            checked_type: declared_type,
        });
        self.scopes[scope.index].variables.push(variable);

        Ok(variable)
    }

    /// Returns the occurrence term owned by an existential declaration.
    fn existential_term(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<SolverTermID, SolverError> {
        Ok(self.variable(variable)?.term)
    }

    /// Returns the checked solver type recorded for a term.
    fn checked_type(&self, term: SolverTermID) -> Result<SolverTypeTerm, SolverError> {
        Ok(self.term(term)?.checked_type)
    }

    /// Returns the declaration metadata that guides later scope-exit solving.
    fn variable_metadata(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<(SolverTypeTerm, SolutionPreference, InferenceOrigin), SolverError> {
        let variable = self.variable(variable)?;
        Ok((variable.declared_type, variable.preference, variable.origin))
    }

    /// Projects a solver term into the type-valued category.
    fn project_type_term(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<SolverTypeTerm, SolverError> {
        self.validate_semantic_owner(types)?;
        let data = self.term(term)?;

        match &data.kind {
            SolverTermKind::Ground(ground) => types
                .project_type_term(*ground)
                .map(SolverTypeTerm::Ground)
                .map_err(|_| SolverError::NotTypeValued { term }),
            SolverTermKind::Existential(variable) => {
                match self.variable(*variable)?.state {
                    ExistentialState::Solved(solution) => {
                        return self.project_type_term(types, solution);
                    }
                    ExistentialState::Poisoned => return Ok(SolverTypeTerm::Poisoned),
                    ExistentialState::Unsolved => {}
                }
                let declared_type = self.finalize_type_term(types, data.checked_type);
                match declared_type {
                    Ok(classifier) => match types
                        .classify_true_subtyping(classifier, types.type_classifier())?
                    {
                        TrueSubtypeRelation::Identity(_)
                        | TrueSubtypeRelation::ProperSubtype(_) => {
                            Ok(SolverTypeTerm::Existential(*variable))
                        }
                        TrueSubtypeRelation::Unrelated => Err(SolverError::NotTypeValued { term }),
                        TrueSubtypeRelation::Poisoned => Ok(SolverTypeTerm::Poisoned),
                    },
                    Err(SolverError::UnresolvedVariable { .. }) => {
                        Err(SolverError::TypeValueIndeterminate { term })
                    }
                    Err(error) => Err(error),
                }
            }
            SolverTermKind::Compound(_) => {
                let classifier = self.finalize_type_term(types, data.checked_type);
                match classifier {
                    Ok(classifier) => match types
                        .classify_true_subtyping(classifier, types.type_classifier())?
                    {
                        TrueSubtypeRelation::Identity(_)
                        | TrueSubtypeRelation::ProperSubtype(_) => {
                            Ok(SolverTypeTerm::Compound(term))
                        }
                        TrueSubtypeRelation::Unrelated => Err(SolverError::NotTypeValued { term }),
                        TrueSubtypeRelation::Poisoned => Ok(SolverTypeTerm::Poisoned),
                    },
                    Err(SolverError::UnresolvedVariable { .. }) => {
                        Err(SolverError::TypeValueIndeterminate { term })
                    }
                    Err(error) => Err(error),
                }
            }
            SolverTermKind::Poisoned => Ok(SolverTypeTerm::Poisoned),
        }
    }

    /// Records an explicit answer after validating type and ordered visibility.
    //
    // later implementation replaces callers' need to select answers directly with
    // relation-specific bounds and scope-exit solving. Keeping this primitive
    // strict makes it a useful mutation boundary for both that solver and the
    // transaction layer.
    fn solve(
        &mut self,
        types: &TypeStore,
        variable: ExistentialVariableID,
        solution: SolverTermID,
    ) -> Result<(), SolverError> {
        self.validate_semantic_owner(types)?;
        self.validate_variable(variable)?;
        self.validate_term(solution)?;

        let record = &self.variables[variable.index];
        if record.state != ExistentialState::Unsolved {
            return Err(SolverError::VariableAlreadyResolved { variable });
        }

        let actual_type = self.term(solution)?.checked_type;
        if !self.solution_types_match(types, record.declared_type, actual_type)? {
            return Err(SolverError::SolutionTypeMismatch {
                variable,
                expected: Box::new(record.declared_type),
                actual: Box::new(actual_type),
            });
        }

        let references = self.term_references(solution)?;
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

        self.variables[variable.index].state = ExistentialState::Solved(solution);
        Ok(())
    }

    /// Decides solution compatibility after applying earlier answers.
    ///
    /// Structural equality is sufficient while both sides mention the same
    /// unresolved variables. Otherwise the ordered context permits the
    /// expected type to depend on an earlier variable, so both sides are
    /// finalized before their canonical type identities are compared.
    fn solution_types_match(
        &self,
        types: &TypeStore,
        expected: SolverTypeTerm,
        actual: SolverTypeTerm,
    ) -> Result<bool, SolverError> {
        if expected == actual {
            return Ok(true);
        }

        let expected = self.finalize_type_term(types, expected);
        let actual = self.finalize_type_term(types, actual);
        match (expected, actual) {
            (Ok(expected), Ok(actual)) => Ok(expected.type_id() == actual.type_id()),
            (Err(SolverError::UnresolvedVariable { .. }), _)
            | (_, Err(SolverError::UnresolvedVariable { .. })) => Ok(false),
            (Err(error), _) | (_, Err(error)) => Err(error),
        }
    }

    /// Marks a variable as poisoned after an earlier source diagnostic.
    fn poison(&mut self, variable: ExistentialVariableID) -> Result<(), SolverError> {
        self.validate_variable(variable)?;
        let record = &mut self.variables[variable.index];
        if record.state != ExistentialState::Unsolved {
            return Err(SolverError::VariableAlreadyResolved { variable });
        }
        record.state = ExistentialState::Poisoned;
        Ok(())
    }

    /// Closes the innermost scope only when all of its variables are resolved.
    fn close_scope(&mut self, scope: SolverScopeID) -> Result<(), SolverError> {
        self.validate_scope(scope)?;
        let Some(active) = self.active_scopes.last().copied() else {
            return Err(SolverError::ScopeNotActive { scope });
        };
        if active != scope {
            return Err(SolverError::ScopeNotInnermost {
                requested: scope,
                innermost: active,
            });
        }

        let unresolved = self.scopes[scope.index]
            .variables
            .iter()
            .copied()
            .filter(|variable| self.variables[variable.index].state == ExistentialState::Unsolved)
            .map(|variable| UnsolvedExistential {
                variable,
                origin: self.variables[variable.index].origin,
            })
            .collect::<Vec<_>>();
        if !unresolved.is_empty() {
            return Err(SolverError::UnsolvedExistentials { scope, unresolved });
        }

        self.scopes[scope.index].open = false;
        self.active_scopes.pop();
        Ok(())
    }

    /// Finalizes a type term only after every flexible component is ground.
    fn finalize_type_term(
        &self,
        types: &TypeStore,
        type_term: SolverTypeTerm,
    ) -> Result<CheckedTypeTerm, SolverError> {
        self.validate_semantic_owner(types)?;
        match type_term {
            SolverTypeTerm::Ground(type_term) => {
                types.most_specific_type_of(type_term)?;
                Ok(type_term)
            }
            SolverTypeTerm::Existential(variable) => {
                let term = self.finalize_term(types, self.existential_term(variable)?)?;
                types
                    .project_type_term(term)
                    .map_err(|_| SolverError::NotTypeValued {
                        term: self.variables[variable.index].term,
                    })
            }
            SolverTypeTerm::Compound(term) => {
                let ground = self.finalize_term(types, term)?;
                types
                    .project_type_term(ground)
                    .map_err(|_| SolverError::NotTypeValued { term })
            }
            SolverTypeTerm::Poisoned => Err(SolverError::PoisonedTerm),
        }
    }

    /// Finalizes a term to durable compile-time knowledge.
    fn finalize_term(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<CompileTimeTerm, SolverError> {
        self.validate_semantic_owner(types)?;
        match &self.term(term)?.kind {
            SolverTermKind::Ground(term) => Ok(*term),
            SolverTermKind::Existential(variable) => {
                let record = self.variable(*variable)?;
                match record.state {
                    ExistentialState::Unsolved => Err(SolverError::UnresolvedVariable {
                        variable: *variable,
                        origin: record.origin,
                    }),
                    ExistentialState::Solved(solution) => self.finalize_term(types, solution),
                    ExistentialState::Poisoned => Err(SolverError::PoisonedTerm),
                }
            }
            SolverTermKind::Compound(compound) => {
                // Traverse first so an unresolved flexible child is reported at
                // the ownership boundary instead of being hidden behind the
                // current lack of solver-to-compile-time compound reification.
                for child in compound.children() {
                    self.finalize_term(types, child)?;
                }
                Err(SolverError::CompoundTermNotReified { term })
            }
            SolverTermKind::Poisoned => Err(SolverError::PoisonedTerm),
        }
    }

    fn allocate_term(&mut self, term: SolverTerm) -> SolverTermID {
        let id = SolverTermID {
            owner: self.owner,
            index: self.terms.len(),
        };
        self.terms.push(term);
        id
    }

    fn validate_semantic_owner(&self, types: &TypeStore) -> Result<(), SolverError> {
        if types.owns(self.semantic_owner) {
            Ok(())
        } else {
            Err(SolverError::ForeignSemanticProgram)
        }
    }

    /// Validates the owner and checked type of one durable term before import.
    ///
    /// Concrete values and type-valued rigid parameters carry enough durable
    /// evidence for this kernel to validate them. General rigid values and
    /// compound compile-time terms require a proof from their declaration or
    /// term store, so this narrow constructor rejects them until a later
    /// integration API can accept that proof explicitly.
    fn validate_ground_term_type(
        &self,
        types: &TypeStore,
        term: CompileTimeTerm,
        checked_type: SolverTypeTerm,
    ) -> Result<(), SolverError> {
        let SolverTypeTerm::Ground(claimed_type) = checked_type else {
            unreachable!("ground-term import always receives a ground checked type")
        };

        let actual_type_id = match term {
            CompileTimeTerm::Concrete(value) => {
                if value.as_type_value().is_some() {
                    let denoted_type = types
                        .project_type_term(term)
                        .map_err(|_| SolverError::ForeignGroundTerm)?;
                    types.most_specific_type_of(denoted_type)?.type_id()
                } else if let Some((type_id, _, _)) = value.as_signed_integer() {
                    if !types.owns(type_id) || types.data(type_id).is_none() {
                        return Err(SolverError::ForeignGroundTerm);
                    }
                    type_id
                } else {
                    unreachable!("every concrete-value case exposes its semantic type")
                }
            }
            CompileTimeTerm::RigidParameter(_) => {
                let Ok(denoted_type) = types.project_type_term(term) else {
                    return Err(SolverError::GroundTermRequiresProof);
                };
                types.most_specific_type_of(denoted_type)?.type_id()
            }
            CompileTimeTerm::Compound(_) => return Err(SolverError::GroundTermRequiresProof),
            CompileTimeTerm::Error { type_id } => {
                if !types.owns(type_id) || types.data(type_id).is_none() {
                    return Err(SolverError::ForeignGroundTerm);
                }
                type_id
            }
        };

        if actual_type_id != claimed_type.type_id() {
            return Err(SolverError::GroundTermTypeMismatch {
                claimed: claimed_type.type_id(),
                actual: actual_type_id,
            });
        }

        Ok(())
    }

    fn validate_term(&self, term: SolverTermID) -> Result<(), SolverError> {
        if term.owner != self.owner {
            return Err(SolverError::ForeignSolverTerm { term });
        }
        if term.index >= self.terms.len() {
            return Err(SolverError::UnknownSolverTerm { term });
        }
        Ok(())
    }

    fn term(&self, term: SolverTermID) -> Result<&SolverTerm, SolverError> {
        self.validate_term(term)?;
        Ok(&self.terms[term.index])
    }

    fn validate_variable(&self, variable: ExistentialVariableID) -> Result<(), SolverError> {
        if variable.owner != self.owner {
            return Err(SolverError::ForeignExistential { variable });
        }
        if variable.index >= self.variables.len() {
            return Err(SolverError::UnknownExistential { variable });
        }
        Ok(())
    }

    fn variable(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<&ExistentialVariable, SolverError> {
        self.validate_variable(variable)?;
        Ok(&self.variables[variable.index])
    }

    fn validate_scope(&self, scope: SolverScopeID) -> Result<(), SolverError> {
        if scope.owner != self.owner {
            return Err(SolverError::ForeignSolverScope { scope });
        }
        if scope.index >= self.scopes.len() {
            return Err(SolverError::UnknownSolverScope { scope });
        }
        Ok(())
    }

    fn validate_type_term(&self, type_term: SolverTypeTerm) -> Result<(), SolverError> {
        match type_term {
            SolverTypeTerm::Ground(type_term) => {
                if type_term.type_id().shares_program_with(self.semantic_owner) {
                    Ok(())
                } else {
                    Err(SolverError::ForeignGroundType)
                }
            }
            SolverTypeTerm::Poisoned => Ok(()),
            SolverTypeTerm::Existential(variable) => self.validate_variable(variable),
            SolverTypeTerm::Compound(term) => self.validate_term(term),
        }
    }

    fn validate_declared_type_visibility(
        &self,
        scope: SolverScopeID,
        declared_type: SolverTypeTerm,
    ) -> Result<(), SolverError> {
        for referenced in self.type_term_references(declared_type)? {
            if !self.variable_is_visible_at_scope_edge(referenced, scope)? {
                return Err(SolverError::InvisibleDeclaredTypeVariable { scope, referenced });
            }
        }
        Ok(())
    }

    fn variable_is_visible_at_scope_edge(
        &self,
        referenced: ExistentialVariableID,
        target_scope: SolverScopeID,
    ) -> Result<bool, SolverError> {
        let referenced_scope = self.variable(referenced)?.scope;
        if referenced_scope == target_scope {
            return Ok(self.scopes[target_scope.index]
                .variables
                .contains(&referenced));
        }
        self.scope_is_ancestor(referenced_scope, target_scope)
    }

    fn variable_is_visible_to(
        &self,
        referenced: ExistentialVariableID,
        target: ExistentialVariableID,
    ) -> Result<bool, SolverError> {
        let referenced_scope = self.variable(referenced)?.scope;
        let target_scope = self.variable(target)?.scope;
        if referenced_scope == target_scope {
            let order = &self.scopes[target_scope.index].variables;
            let referenced_position = order
                .iter()
                .position(|candidate| *candidate == referenced)
                .expect("a variable must occur in its owning scope order");
            let target_position = order
                .iter()
                .position(|candidate| *candidate == target)
                .expect("a variable must occur in its owning scope order");
            return Ok(referenced_position < target_position);
        }
        self.scope_is_ancestor(referenced_scope, target_scope)
    }

    fn scope_is_ancestor(
        &self,
        possible_ancestor: SolverScopeID,
        mut scope: SolverScopeID,
    ) -> Result<bool, SolverError> {
        self.validate_scope(possible_ancestor)?;
        self.validate_scope(scope)?;
        while let Some(parent) = self.scopes[scope.index].parent {
            if parent == possible_ancestor {
                return Ok(true);
            }
            scope = parent;
        }
        Ok(false)
    }

    fn term_references(
        &self,
        term: SolverTermID,
    ) -> Result<Vec<ExistentialVariableID>, SolverError> {
        let mut references = Vec::new();
        self.collect_term_references(term, &mut references)?;
        references.sort_by_key(|variable| variable.index);
        references.dedup();
        Ok(references)
    }

    fn type_term_references(
        &self,
        type_term: SolverTypeTerm,
    ) -> Result<Vec<ExistentialVariableID>, SolverError> {
        let mut references = Vec::new();
        self.collect_type_term_references(type_term, &mut references)?;
        references.sort_by_key(|variable| variable.index);
        references.dedup();
        Ok(references)
    }

    fn collect_term_references(
        &self,
        term: SolverTermID,
        output: &mut Vec<ExistentialVariableID>,
    ) -> Result<(), SolverError> {
        let data = self.term(term)?;
        self.collect_type_term_references(data.checked_type, output)?;
        match &data.kind {
            SolverTermKind::Ground(_) | SolverTermKind::Poisoned => {}
            SolverTermKind::Existential(variable) => output.push(*variable),
            SolverTermKind::Compound(compound) => {
                for child in compound.children() {
                    self.collect_term_references(child, output)?;
                }
            }
        }
        Ok(())
    }

    fn collect_type_term_references(
        &self,
        type_term: SolverTypeTerm,
        output: &mut Vec<ExistentialVariableID>,
    ) -> Result<(), SolverError> {
        match type_term {
            SolverTypeTerm::Ground(_) | SolverTypeTerm::Poisoned => {}
            SolverTypeTerm::Existential(variable) => {
                self.validate_variable(variable)?;
                output.push(variable);
            }
            SolverTypeTerm::Compound(term) => self.collect_term_references(term, output)?,
        }
        Ok(())
    }
}

/// One unresolved variable reported in explicit context order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct UnsolvedExistential {
    variable: ExistentialVariableID,
    origin: InferenceOrigin,
}

/// Structured failure at a solver ownership or scope boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
enum SolverError {
    ForeignSemanticProgram,
    ForeignGroundType,
    ForeignGroundTerm,
    GroundTermRequiresProof,
    GroundTermTypeMismatch {
        claimed: TypeID,
        actual: TypeID,
    },
    ForeignSolverTerm {
        term: SolverTermID,
    },
    UnknownSolverTerm {
        term: SolverTermID,
    },
    ForeignExistential {
        variable: ExistentialVariableID,
    },
    UnknownExistential {
        variable: ExistentialVariableID,
    },
    ForeignSolverScope {
        scope: SolverScopeID,
    },
    UnknownSolverScope {
        scope: SolverScopeID,
    },
    NoActiveScope,
    ScopeNotActive {
        scope: SolverScopeID,
    },
    ScopeNotInnermost {
        requested: SolverScopeID,
        innermost: SolverScopeID,
    },
    InvisibleDeclaredTypeVariable {
        scope: SolverScopeID,
        referenced: ExistentialVariableID,
    },
    OccursCheck {
        variable: ExistentialVariableID,
    },
    InvisibleVariable {
        variable: ExistentialVariableID,
        referenced: ExistentialVariableID,
    },
    SolutionTypeMismatch {
        variable: ExistentialVariableID,
        expected: Box<SolverTypeTerm>,
        actual: Box<SolverTypeTerm>,
    },
    VariableAlreadyResolved {
        variable: ExistentialVariableID,
    },
    NotTypeValued {
        term: SolverTermID,
    },
    TypeValueIndeterminate {
        term: SolverTermID,
    },
    UnresolvedVariable {
        variable: ExistentialVariableID,
        origin: InferenceOrigin,
    },
    UnsolvedExistentials {
        scope: SolverScopeID,
        unresolved: Vec<UnsolvedExistential>,
    },
    CompoundTermNotReified {
        term: SolverTermID,
    },
    PoisonedTerm,
    TypeStore(TypeStoreError),
}

impl fmt::Display for SolverError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignSemanticProgram => {
                formatter.write_str("type store belongs to another semantic program")
            }
            Self::ForeignGroundType => {
                formatter.write_str("ground solver type belongs to another semantic program")
            }
            Self::ForeignGroundTerm => {
                formatter.write_str("ground term belongs to another semantic program")
            }
            Self::GroundTermRequiresProof => formatter
                .write_str("ground term requires declaration or term-store typing evidence"),
            Self::GroundTermTypeMismatch { .. } => {
                formatter.write_str("ground term does not have its claimed checked type")
            }
            Self::ForeignSolverTerm { .. } => {
                formatter.write_str("solver term belongs to another inference owner")
            }
            Self::UnknownSolverTerm { .. } => {
                formatter.write_str("solver term does not resolve in its inference owner")
            }
            Self::ForeignExistential { .. } => {
                formatter.write_str("existential belongs to another inference owner")
            }
            Self::UnknownExistential { .. } => {
                formatter.write_str("existential does not resolve in its inference owner")
            }
            Self::ForeignSolverScope { .. } => {
                formatter.write_str("solver scope belongs to another inference owner")
            }
            Self::UnknownSolverScope { .. } => {
                formatter.write_str("solver scope does not resolve in its inference owner")
            }
            Self::NoActiveScope => formatter.write_str("no inference scope is active"),
            Self::ScopeNotActive { .. } => formatter.write_str("solver scope is not active"),
            Self::ScopeNotInnermost { .. } => {
                formatter.write_str("only the innermost inference scope may close")
            }
            Self::InvisibleDeclaredTypeVariable { .. } => {
                formatter.write_str("declared type references an invisible existential")
            }
            Self::OccursCheck { .. } => {
                formatter.write_str("an existential solution contains the variable itself")
            }
            Self::InvisibleVariable { .. } => formatter
                .write_str("an existential solution references a variable outside its visibility"),
            Self::SolutionTypeMismatch { .. } => {
                formatter.write_str("existential solution has the wrong solver type")
            }
            Self::VariableAlreadyResolved { .. } => {
                formatter.write_str("existential variable is already resolved")
            }
            Self::NotTypeValued { .. } => formatter.write_str("solver term does not denote a type"),
            Self::TypeValueIndeterminate { .. } => {
                formatter.write_str("solver cannot yet determine whether the term denotes a type")
            }
            Self::UnresolvedVariable { .. } => {
                formatter.write_str("solver term contains an unresolved existential")
            }
            Self::UnsolvedExistentials { .. } => {
                formatter.write_str("inference scope contains unresolved existentials")
            }
            Self::CompoundTermNotReified { .. } => {
                formatter.write_str("compound solver term has not been reified")
            }
            Self::PoisonedTerm => formatter.write_str("solver term is poisoned"),
            Self::TypeStore(error) => error.fmt(formatter),
        }
    }
}

impl Error for SolverError {}

impl From<TypeStoreError> for SolverError {
    fn from(error: TypeStoreError) -> Self {
        Self::TypeStore(error)
    }
}

#[cfg(test)]
mod tests {
    use lace_source::SourceManager;

    use super::*;
    use crate::SemanticProgramID;

    fn type_store() -> TypeStore {
        TypeStore::new(SemanticProgramID::fresh())
    }

    fn test_span(text: &str) -> Span {
        let mut sources = SourceManager::new();
        let source = sources.add_source("solver-test.lace", text);
        sources
            .span(source, 0.into(), text.len().into())
            .expect("the span is inside the test source")
    }

    fn synthetic_origin() -> InferenceOrigin {
        InferenceOrigin::synthetic()
    }

    #[test]
    fn typed_existentials_distinguish_type_and_value_terms() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the semantic owner matches");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type belongs to the solver semantic owner");
        let int_type = solver
            .ground_type(&types, types.int())
            .expect("Int belongs to the solver semantic owner");

        let type_variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T : Type is well formed");
        let value_variable = solver
            .introduce_existential(int_type, SolutionPreference::Greatest, synthetic_origin())
            .expect("N : Int uses the same existential representation");

        assert_eq!(
            solver
                .project_type_term(
                    &types,
                    solver
                        .existential_term(type_variable)
                        .expect("T has an occurrence term")
                )
                .expect("T : Type denotes a flexible type"),
            SolverTypeTerm::Existential(type_variable)
        );
        assert!(matches!(
            solver.project_type_term(
                &types,
                solver
                    .existential_term(value_variable)
                    .expect("N has an occurrence term")
            ),
            Err(SolverError::NotTypeValued { .. })
        ));

        solver.poison(type_variable).expect("T is unresolved");
        assert_eq!(
            solver
                .project_type_term(
                    &types,
                    solver
                        .existential_term(type_variable)
                        .expect("T has an occurrence term")
                )
                .expect("poison remains valid recovery knowledge"),
            SolverTypeTerm::Poisoned
        );
        solver.poison(value_variable).expect("N is unresolved");
        solver.close_scope(scope).expect("poison is resolved state");
    }

    #[test]
    fn dependent_declared_type_can_name_a_leftward_type_existential() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the semantic owner matches");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let type_variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T : Type is well formed");
        let type_term = solver
            .project_type_term(
                &types,
                solver
                    .existential_term(type_variable)
                    .expect("T has an occurrence term"),
            )
            .expect("T is type-valued");
        let value_variable = solver
            .introduce_existential(type_term, SolutionPreference::Least, synthetic_origin())
            .expect("value : T may refer leftward");

        assert_eq!(
            solver
                .variable_metadata(value_variable)
                .expect("the variable is owned")
                .0,
            SolverTypeTerm::Existential(type_variable)
        );
        assert!(matches!(
            solver.project_type_term(
                &types,
                solver
                    .existential_term(value_variable)
                    .expect("value has an occurrence term")
            ),
            Err(SolverError::TypeValueIndeterminate { .. })
        ));

        let (int32_type, _) = solver
            .ground_type_value(&types, types.int32())
            .expect("Int32 is a type value");
        solver
            .solve(&types, type_variable, int32_type)
            .expect("the earlier type variable solves first");
        let value = CompileTimeTerm::Concrete(types.int32_value(17));
        let value_term = solver
            .ground_term(&types, value, types.int32())
            .expect("the value carries its owned Int32 type");
        solver
            .solve(&types, value_variable, value_term)
            .expect("the dependent declared type zonks to Int32");
        assert_eq!(
            solver
                .finalize_term(
                    &types,
                    solver
                        .existential_term(value_variable)
                        .expect("value has an occurrence term")
                )
                .expect("the dependent solution is ground"),
            value
        );
        solver
            .close_scope(scope)
            .expect("all variables are resolved");
    }

    #[test]
    fn explicit_solutions_enforce_occurs_type_and_left_visibility() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the semantic owner matches");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let first = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("first variable is well formed");
        let second = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("second variable is well formed");
        let first_term = solver
            .existential_term(first)
            .expect("first has an occurrence term");
        let second_term = solver
            .existential_term(second)
            .expect("second has an occurrence term");

        assert_eq!(
            solver.solve(&types, first, first_term),
            Err(SolverError::OccursCheck { variable: first })
        );
        assert_eq!(
            solver.solve(&types, first, second_term),
            Err(SolverError::InvisibleVariable {
                variable: first,
                referenced: second,
            })
        );
        assert_eq!(
            solver.variable(first).expect("first remains owned").state,
            ExistentialState::Unsolved
        );

        solver
            .solve(&types, second, first_term)
            .expect("a later variable may name an earlier variable");
        let int_value = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .expect("the concrete value is owned");
        assert!(matches!(
            solver.solve(&types, first, int_value),
            Err(SolverError::SolutionTypeMismatch { variable, .. }) if variable == first
        ));

        let (int_term, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        solver.solve(&types, first, int_term).expect("Int : Type");
        solver
            .close_scope(scope)
            .expect("both variables are solved");
    }

    #[test]
    fn nested_scopes_enforce_ancestor_only_visibility() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let outer = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the outer scope opens");
        let classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let outer_variable = solver
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .expect("outer variable is well formed");
        let inner = solver
            .open_scope(&types, InferenceIsland::Candidate)
            .expect("the inner scope opens");
        let inner_variable = solver
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .expect("inner variable is well formed");

        solver
            .solve(
                &types,
                inner_variable,
                solver
                    .existential_term(outer_variable)
                    .expect("outer occurrence exists"),
            )
            .expect("an ancestor variable is visible in a child scope");
        assert_eq!(
            solver.close_scope(outer),
            Err(SolverError::ScopeNotInnermost {
                requested: outer,
                innermost: inner,
            })
        );
        assert_eq!(
            solver.solve(
                &types,
                outer_variable,
                solver
                    .existential_term(inner_variable)
                    .expect("inner occurrence exists")
            ),
            Err(SolverError::InvisibleVariable {
                variable: outer_variable,
                referenced: inner_variable,
            })
        );

        solver.close_scope(inner).expect("inner is solved");
        let (int_term, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        solver
            .solve(&types, outer_variable, int_term)
            .expect("outer can solve independently");
        solver.close_scope(outer).expect("outer is solved");
    }

    #[test]
    fn foreign_solver_and_program_owners_are_rejected_atomically() {
        let local_types = type_store();
        let foreign_types = type_store();
        let mut local = Solver::new(&local_types);
        let mut foreign = Solver::new(&local_types);
        let local_scope = local
            .open_scope(&local_types, InferenceIsland::Synthetic)
            .expect("local scope opens");
        let foreign_scope = foreign
            .open_scope(&local_types, InferenceIsland::Synthetic)
            .expect("foreign solver uses the same semantic program");
        let classifier = local
            .ground_type(&local_types, local_types.type_classifier())
            .expect("Type is local");
        let local_variable = local
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .expect("local variable is well formed");
        let foreign_classifier = foreign
            .ground_type(&local_types, local_types.type_classifier())
            .expect("Type is in the shared semantic program");
        let foreign_variable = foreign
            .introduce_existential(
                foreign_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("foreign variable is well formed");
        let foreign_term = foreign
            .existential_term(foreign_variable)
            .expect("foreign occurrence exists");

        assert!(matches!(
            local.solve(&local_types, local_variable, foreign_term),
            Err(SolverError::ForeignSolverTerm { .. })
        ));
        assert_eq!(
            local
                .variable(local_variable)
                .expect("local variable remains owned")
                .state,
            ExistentialState::Unsolved
        );
        assert_eq!(
            local.ground_type(&foreign_types, foreign_types.type_classifier()),
            Err(SolverError::ForeignSemanticProgram)
        );
        assert!(matches!(
            local.close_scope(foreign_scope),
            Err(SolverError::ForeignSolverScope { .. })
        ));

        local.poison(local_variable).expect("local is unresolved");
        local.close_scope(local_scope).expect("local scope closes");
        foreign
            .poison(foreign_variable)
            .expect("foreign is unresolved");
        foreign
            .close_scope(foreign_scope)
            .expect("foreign scope closes");
    }

    #[test]
    fn ground_import_validates_term_owner_type_and_solver_type_atomically() {
        let local_types = type_store();
        let foreign_types = type_store();
        let mut solver = Solver::new(&local_types);
        let scope = solver
            .open_scope(&local_types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let term_count = solver.terms.len();

        assert_eq!(
            solver.ground_term(
                &local_types,
                CompileTimeTerm::Concrete(foreign_types.int32_value(1)),
                local_types.int32(),
            ),
            Err(SolverError::ForeignGroundTerm)
        );
        assert_eq!(
            solver.ground_term(
                &local_types,
                CompileTimeTerm::Concrete(local_types.int32_value(1)),
                local_types.int(),
            ),
            Err(SolverError::GroundTermTypeMismatch {
                claimed: local_types.int().type_id(),
                actual: local_types.int32().type_id(),
            })
        );
        assert_eq!(solver.terms.len(), term_count);

        let variable_count = solver.variables.len();
        assert_eq!(
            solver.introduce_existential(
                SolverTypeTerm::Ground(foreign_types.int()),
                SolutionPreference::Least,
                synthetic_origin(),
            ),
            Err(SolverError::ForeignGroundType)
        );
        assert_eq!(solver.variables.len(), variable_count);

        let local_value = solver
            .ground_term(
                &local_types,
                CompileTimeTerm::Concrete(local_types.int32_value(1)),
                local_types.int32(),
            )
            .expect("a correctly typed local value imports");
        assert_eq!(
            solver.checked_type(local_value).expect("the term is owned"),
            SolverTypeTerm::Ground(local_types.int32())
        );
        solver.close_scope(scope).expect("the empty scope closes");
    }

    #[test]
    fn scope_close_reports_unresolved_variables_in_context_order() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let span = test_span("let _ = []");
        let scope = solver
            .open_scope(&types, InferenceIsland::Statement(span))
            .expect("the statement island opens");
        let int_type = solver
            .ground_type(&types, types.int())
            .expect("Int is owned");
        let first_origin = InferenceOrigin {
            role: InferenceRole::Statement,
            span: Some(span),
        };
        let first = solver
            .introduce_existential(int_type, SolutionPreference::Least, first_origin)
            .expect("first variable is well formed");
        let second = solver
            .introduce_existential(int_type, SolutionPreference::Greatest, synthetic_origin())
            .expect("second variable is well formed");

        let Err(SolverError::UnsolvedExistentials { unresolved, .. }) = solver.close_scope(scope)
        else {
            panic!("the unsolved statement must fail its inference boundary");
        };
        assert_eq!(
            unresolved,
            vec![
                UnsolvedExistential {
                    variable: first,
                    origin: first_origin,
                },
                UnsolvedExistential {
                    variable: second,
                    origin: synthetic_origin(),
                },
            ]
        );
        assert!(solver.scopes[scope.index].open);

        solver.poison(first).expect("first remains unresolved");
        solver.poison(second).expect("second remains unresolved");
        solver
            .close_scope(scope)
            .expect("the repaired scope closes");
    }

    #[test]
    fn ground_finalization_rejects_nested_solver_identity() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let int_type = solver
            .ground_type(&types, types.int())
            .expect("Int is owned");
        let variable = solver
            .introduce_existential(int_type, SolutionPreference::Least, synthetic_origin())
            .expect("N : Int is well formed");
        let callee = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(0)),
                types.int32(),
            )
            .expect("ground callee is owned");
        let compound = solver
            .application(
                callee,
                [solver
                    .existential_term(variable)
                    .expect("N has an occurrence term")],
                int_type,
            )
            .expect("the compound is owned and acyclic");

        assert_eq!(
            solver.finalize_term(&types, compound),
            Err(SolverError::UnresolvedVariable {
                variable,
                origin: synthetic_origin(),
            })
        );
        solver.poison(variable).expect("N remains unresolved");
        solver.close_scope(scope).expect("the scope closes");
    }

    #[test]
    fn solution_preference_and_origin_are_preserved() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let span = test_span("value");
        let scope = solver
            .open_scope(&types, InferenceIsland::Declaration(span))
            .expect("declaration island opens");
        let int_type = solver
            .ground_type(&types, types.int())
            .expect("Int is owned");
        let least_origin = InferenceOrigin {
            role: InferenceRole::Declaration,
            span: Some(span),
        };
        let least = solver
            .introduce_existential(int_type, SolutionPreference::Least, least_origin)
            .expect("least variable is well formed");
        let greatest = solver
            .introduce_existential(int_type, SolutionPreference::Greatest, synthetic_origin())
            .expect("greatest variable is well formed");

        assert_eq!(
            solver.variable_metadata(least).expect("least is owned"),
            (int_type, SolutionPreference::Least, least_origin)
        );
        assert_eq!(
            solver
                .variable_metadata(greatest)
                .expect("greatest is owned"),
            (int_type, SolutionPreference::Greatest, synthetic_origin(),)
        );

        solver.poison(least).expect("least is unresolved");
        solver.poison(greatest).expect("greatest is unresolved");
        solver.close_scope(scope).expect("the scope closes");
    }
}
