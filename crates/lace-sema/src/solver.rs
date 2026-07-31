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
    reason = "the prototype exposes a focused inference-island façade while solver tests exercise the complete kernel"
)]

mod relations;
mod solving;
mod world;

use std::error::Error;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use lace_diagnostics::Diagnostic;
use lace_source::Span;

use crate::compile_time::CheckedTypeNormalizationError;
use crate::{
    CheckedTypeTerm, CompileTimeIntrinsic, CompileTimeNormalizer, CompileTimeTerm, DeclContentKind,
    DeclRef, DeclarationIndex, GenericParameterSignature, NormalizationEnvironment,
    TrueSubtypeRelation, TypeConvertibilityClassification, TypeConvertibilityWitness, TypeID,
    TypeStore, TypeStoreError,
};

use self::solving::{BoundContradiction, ExistentialBounds};

pub(super) use self::relations::{RelationEnforcement, TypeConvertibilityEvidence};

static NEXT_SOLVER_OWNER_ID: AtomicU64 = AtomicU64::new(1);

/// Identifies one root or speculative solver world within the compiler process.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct SolverOwnerID(u64);

impl SolverOwnerID {
    fn fresh() -> Self {
        Self(NEXT_SOLVER_OWNER_ID.fetch_add(1, Ordering::Relaxed))
    }
}

/// Identifies one solver-local term.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct SolverTermID {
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
    /// A compiler-known operation with compile-time semantics.
    ///
    /// Intrinsics are named operations, not values in the term language.  A
    /// dedicated case prevents shape inference from inventing a fictitious
    /// first-class callee for an operation such as integer addition.
    IntrinsicApplication {
        intrinsic: CompileTimeIntrinsic,
        arguments: Box<[SolverTermID]>,
    },
}

impl SolverCompoundTerm {
    fn children(&self) -> impl Iterator<Item = SolverTermID> + '_ {
        let (callee, arguments) = match self {
            Self::Application { callee, arguments } => (Some(*callee), arguments.as_ref()),
            Self::IntrinsicApplication { arguments, .. } => (None, arguments.as_ref()),
        };
        callee.into_iter().chain(arguments.iter().copied())
    }
}

/// Whether scope-exit solving should choose the least or greatest admissible
/// answer when constraints leave more than one ordered possibility.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SolutionPreference {
    Least,
    Greatest,
}

/// Semantic role that caused an inference question to be introduced.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InferenceRole {
    Declaration,
    Statement,
    EmptyArrayElement,
    Candidate,
    Synthetic,
}

/// Durable source context for a solver-local question.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct InferenceOrigin {
    role: InferenceRole,
    span: Option<Span>,
}

impl InferenceOrigin {
    /// Attributes an inference question to a declaration boundary.
    pub(super) fn declaration(span: Span) -> Self {
        Self {
            role: InferenceRole::Declaration,
            span: Some(span),
        }
    }

    /// Attributes an inference question to a source statement.
    pub(super) fn statement(span: Span) -> Self {
        Self {
            role: InferenceRole::Statement,
            span: Some(span),
        }
    }

    /// Attributes a type question to an empty array literal without context.
    pub(super) fn empty_array_element(span: Span) -> Self {
        Self {
            role: InferenceRole::EmptyArrayElement,
            span: Some(span),
        }
    }

    /// Attributes an inference question to one overload candidate.
    pub(super) fn candidate(span: Option<Span>) -> Self {
        Self {
            role: InferenceRole::Candidate,
            span,
        }
    }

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

/// Source boundary that owns one complete, independently solved inference root.
///
/// Candidate speculation is intentionally absent. A candidate is a child of an
/// open root, while declarations and statements suspend any outer root and
/// receive a structurally foreign arena of their own.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum InferenceRootBoundary {
    Declaration(Span),
    Statement(Span),
    Synthetic,
}

/// An opaque solver-local compile-time term used by semantic elaboration.
///
/// The raw arena handle remains an implementation detail of this module.
/// Semantic checking can retain this wrapper in a private draft, but neither
/// HIR nor a semantic query fact has a field capable of storing it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct InferenceTerm(SolverTermID);

/// An opaque solver-local term proven to inhabit the type-valued category.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct InferenceTypeTerm {
    owner: SolverOwnerID,
    term: SolverTypeTerm,
}

/// Opaque root identity attached to drafts until their post-solve handoff.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct InferenceDraftOwner(SolverOwnerID);

/// A convertibility result whose solver evidence still belongs to an open root.
///
/// Positive and deferred results retain both endpoints and the exact evidence
/// installed by enforcement. The package can become a HIR witness only by
/// zonking through the matching solved-root capability.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PendingTypeConvertibility {
    source: SolverTermID,
    destination: SolverTermID,
    evidence: PendingTypeConvertibilityEvidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PendingTypeConvertibilityEvidence {
    Proven(TypeConvertibilityEvidence),
    Deferred(relations::TypeConvertibilityObligation),
}

/// Result of enforcing convertibility inside one open inference root.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum InferenceTypeConvertibility {
    Proven(PendingTypeConvertibility),
    Deferred(PendingTypeConvertibility),
    Refuted,
    Indeterminate,
    Poisoned,
}

/// Solver-identity-free explanation for closing a root that could not solve.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum InferenceRootClosureReason {
    /// One or more questions had no ground answer at their ownership boundary.
    Unsolved { origins: Box<[InferenceOrigin]> },
    /// The accumulated requirements admit no consistent answer.
    Contradictory,
    /// Recovery knowledge prevented a durable answer from being produced.
    Poisoned,
    /// A compiler-side solver invariant failed while closing the root.
    InvalidState,
}

/// Diagnostics and failure classification extracted from a consumed root.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct FailedInferenceRoot {
    diagnostics: Vec<Diagnostic>,
    reason: InferenceRootClosureReason,
}

/// Capability-bound evidence that solving one particular root failed.
#[derive(Debug)]
pub(super) struct InferenceRootSolveFailure {
    owner: SolverOwnerID,
    scope: SolverScopeID,
    revision: Option<u64>,
    error: Box<SolverError>,
}

#[cfg(test)]
impl InferenceRootSolveFailure {
    fn error(&self) -> &SolverError {
        &self.error
    }
}

impl FailedInferenceRoot {
    /// Separates buffered source diagnostics from the ID-free closure reason.
    pub(super) fn into_parts(self) -> (Vec<Diagnostic>, InferenceRootClosureReason) {
        (self.diagnostics, self.reason)
    }
}

impl InferenceRootClosureReason {
    fn from_solver_error(error: &SolverError) -> Self {
        match error {
            SolverError::UnsolvedExistentials { unresolved, .. } => Self::Unsolved {
                origins: unresolved
                    .iter()
                    .map(|unresolved| unresolved.origin)
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
            },
            SolverError::ContradictoryBounds(_)
            | SolverError::ResolvedVariableViolatesConstraints { .. } => Self::Contradictory,
            SolverError::PoisonedTerm | SolverError::PoisonedChildVariable { .. } => Self::Poisoned,
            _ => Self::InvalidState,
        }
    }

    /// Returns the literal span when only an empty-array element is unsolved.
    pub(super) fn unsolved_empty_array_span(&self) -> Option<Span> {
        let Self::Unsolved { origins } = self else {
            return None;
        };
        let [origin] = origins.as_ref() else {
            return None;
        };
        (origin.role == InferenceRole::EmptyArrayElement)
            .then_some(origin.span)
            .flatten()
    }

    /// Returns the first source span retained by an unsolved origin.
    pub(super) fn first_origin_span(&self) -> Option<Span> {
        let Self::Unsolved { origins } = self else {
            return None;
        };
        origins.iter().find_map(|origin| origin.span)
    }
}

impl InferenceRootBoundary {
    fn scope_island(self) -> InferenceIsland {
        match self {
            Self::Declaration(span) => InferenceIsland::Declaration(span),
            Self::Statement(span) => InferenceIsland::Statement(span),
            Self::Synthetic => InferenceIsland::Synthetic,
        }
    }
}

/// How one existential enters its owning scope's explicit context order.
///
/// Arena indexes remain append-only handles.  This separate placement record
/// explains intentional non-append ordering to world transactions, including
/// when an articulation introduced in a nested probe must later cross another
/// parent boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExistentialPlacement {
    ScopeEdge,
    ArticulatedBefore { target: ExistentialVariableID },
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ExistentialVariable {
    scope: SolverScopeID,
    term: SolverTermID,
    placement: ExistentialPlacement,
    declared_type: SolverTypeTerm,
    preference: SolutionPreference,
    origin: InferenceOrigin,
    bounds: ExistentialBounds,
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

/// Lifecycle phase of the root scope retained in one world state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InferenceRootPhase {
    Open,
    Solved,
}

/// Internal evidence that a world is governed by the root lifecycle.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct InferenceRootRecord {
    scope: SolverScopeID,
    boundary: InferenceRootBoundary,
    phase: InferenceRootPhase,
}

/// Complete movable state of one root or speculative inference world.
///
/// This type is deliberately distinct from [`Solver`]. Child worlds clone and
/// remap only this payload; they can never acquire the controller's suspended
/// roots or its authority to change which root is active.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct InferenceWorldState {
    owner: SolverOwnerID,
    semantic_owner: TypeID,
    revision: u64,
    terms: Vec<SolverTerm>,
    variables: Vec<ExistentialVariable>,
    scopes: Vec<SolverScope>,
    active_scopes: Vec<SolverScopeID>,
    diagnostics: Vec<Diagnostic>,
    root: Option<InferenceRootRecord>,
}

impl InferenceWorldState {
    /// Creates an inference owner tied to one program-owned semantic model.
    pub(super) fn new(types: &TypeStore) -> Self {
        Self {
            owner: SolverOwnerID::fresh(),
            semantic_owner: types.type_classifier().type_id(),
            revision: 0,
            terms: Vec::new(),
            variables: Vec::new(),
            scopes: Vec::new(),
            active_scopes: Vec::new(),
            diagnostics: Vec::new(),
            root: None,
        }
    }

    /// Returns the current mutation revision of this inference owner.
    pub(super) fn revision(&self) -> u64 {
        self.revision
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
        self.bump_revision();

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

    /// Imports a rigid parameter whose checked signature proves its value type.
    fn ground_rigid_parameter(
        &mut self,
        types: &TypeStore,
        declaration: DeclRef,
        checked_type: CheckedTypeTerm,
    ) -> Result<SolverTermID, SolverError> {
        let checked_type = self.ground_type(types, checked_type)?;
        Ok(self.allocate_term(SolverTerm {
            kind: SolverTermKind::Ground(CompileTimeTerm::RigidParameter(declaration)),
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

    /// Allocates a typed compiler-known operation after validating its shape.
    fn intrinsic_application(
        &mut self,
        intrinsic: CompileTimeIntrinsic,
        arguments: impl IntoIterator<Item = SolverTermID>,
        checked_type: SolverTypeTerm,
    ) -> Result<SolverTermID, SolverError> {
        let arguments = arguments.into_iter().collect::<Vec<_>>();
        let expected = intrinsic.arity();
        let actual = arguments.len();
        if actual != expected {
            return Err(SolverError::WrongIntrinsicArity {
                intrinsic,
                expected,
                actual,
            });
        }
        self.validate_type_term(checked_type)?;
        for argument in &arguments {
            self.validate_term(*argument)?;
        }

        Ok(self.allocate_term(SolverTerm {
            kind: SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                intrinsic,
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
            placement: ExistentialPlacement::ScopeEdge,
            declared_type,
            preference,
            origin,
            bounds: ExistentialBounds::default(),
            state: ExistentialState::Unsolved,
        });
        self.terms.push(SolverTerm {
            kind: SolverTermKind::Existential(variable),
            checked_type: declared_type,
        });
        self.scopes[scope.index].variables.push(variable);
        self.bump_revision();

        Ok(variable)
    }

    /// Introduces a fresh variable immediately before an existing question.
    ///
    /// Allocation remains append-only, while the scope vector records the
    /// ordered context used by visibility and solving.  Repeated calls before
    /// one target therefore form a telescope in call order: introducing `U`
    /// and then `V : U` yields `U, V, target` even though both fresh handles
    /// have arena indexes greater than the target's.
    fn introduce_articulation_before(
        &mut self,
        target: ExistentialVariableID,
        declared_type: SolverTypeTerm,
        preference: SolutionPreference,
        origin: InferenceOrigin,
    ) -> Result<ExistentialVariableID, SolverError> {
        self.validate_variable(target)?;
        self.validate_type_term(declared_type)?;
        let target_record = self.variable(target)?;
        if target_record.state != ExistentialState::Unsolved {
            return Err(SolverError::VariableAlreadyResolved { variable: target });
        }
        let scope = target_record.scope;
        self.validate_scope(scope)?;
        if !self.scopes[scope.index].open || !self.active_scopes.contains(&scope) {
            return Err(SolverError::ScopeNotActive { scope });
        }
        for referenced in self.type_term_references(declared_type)? {
            if !self.variable_is_visible_to(referenced, target)? {
                return Err(SolverError::InvisibleDeclaredTypeVariable { scope, referenced });
            }
        }

        let position = self.scopes[scope.index]
            .variables
            .iter()
            .position(|variable| *variable == target)
            .ok_or(SolverError::VariableMissingFromScopeOrder {
                variable: target,
                scope,
            })?;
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
            placement: ExistentialPlacement::ArticulatedBefore { target },
            declared_type,
            preference,
            origin,
            bounds: ExistentialBounds::default(),
            state: ExistentialState::Unsolved,
        });
        self.terms.push(SolverTerm {
            kind: SolverTermKind::Existential(variable),
            checked_type: declared_type,
        });
        self.scopes[scope.index]
            .variables
            .insert(position, variable);
        self.bump_revision();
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
        if !record.bounds.is_empty() {
            return Err(SolverError::VariableHasConstraints { variable });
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
        self.bump_revision();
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
        self.bump_revision();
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

    /// Finalizes a solver term and proves that its value denotes a type.
    fn finalize_type_value(
        &self,
        types: &TypeStore,
        term: SolverTermID,
    ) -> Result<CheckedTypeTerm, SolverError> {
        let ground = self.finalize_term(types, term)?;
        types
            .project_type_term(ground)
            .map_err(|_| SolverError::NotTypeValued { term })
    }

    fn allocate_term(&mut self, term: SolverTerm) -> SolverTermID {
        let id = SolverTermID {
            owner: self.owner,
            index: self.terms.len(),
        };
        self.terms.push(term);
        self.bump_revision();
        id
    }

    /// Buffers one diagnostic in this world until its owning transaction commits.
    fn emit_diagnostic(&mut self, diagnostic: Diagnostic) {
        self.diagnostics.push(diagnostic);
        self.bump_revision();
    }

    fn bump_revision(&mut self) {
        self.revision = self
            .revision
            .checked_add(1)
            .expect("a solver world revision cannot overflow in one compiler request");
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
    /// Type values, integer values, and type-valued rigid parameters carry
    /// enough durable evidence for this kernel to validate them. Protocol
    /// constructors and conformance witnesses require their `ProtocolStore`;
    /// general rigid values and compound compile-time terms likewise require
    /// evidence from their declaration or term store. This narrow constructor
    /// rejects all such terms until a later integration API can accept that
    /// evidence explicitly.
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
                    return Err(SolverError::GroundTermRequiresProof);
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

    /// Revalidates one declaration against its final position in the context.
    fn validate_variable_declared_type_visibility(
        &self,
        variable: ExistentialVariableID,
    ) -> Result<(), SolverError> {
        let record = self.variable(variable)?;
        self.validate_scope(record.scope)?;
        for referenced in self.type_term_references(record.declared_type)? {
            if !self.variable_is_visible_to(referenced, variable)? {
                return Err(SolverError::InvisibleDeclaredTypeVariable {
                    scope: record.scope,
                    referenced,
                });
            }
        }
        Ok(())
    }

    /// Proves that every arena edge is safe before semantic recursion begins.
    ///
    /// Inference worlds are mutable implementation objects, and a transaction is
    /// deliberately opaque rather than trusted.  Validation at that boundary
    /// must therefore establish the graph invariants on which normalization,
    /// prospective solving, and reference collection rely.  Keeping this pass
    /// structural is important: it cannot itself follow existential answers or
    /// ask a semantic oracle, so a malformed self-cycle is reported instead of
    /// overflowing while trying to diagnose it.
    fn validate_structure(&self) -> Result<(), SolverError> {
        self.validate_scope_structure()?;

        let mut term_states = vec![TermVisitState::Unvisited; self.terms.len()];
        for index in 0..self.terms.len() {
            self.validate_term_graph(
                SolverTermID {
                    owner: self.owner,
                    index,
                },
                &mut term_states,
            )?;
        }

        let mut memberships = vec![0usize; self.variables.len()];
        for (scope_index, scope) in self.scopes.iter().enumerate() {
            let scope_id = SolverScopeID {
                owner: self.owner,
                index: scope_index,
            };
            for variable in &scope.variables {
                self.validate_variable(*variable)?;
                let record = self.variable(*variable)?;
                if record.scope != scope_id {
                    return Err(SolverError::VariableMissingFromScopeOrder {
                        variable: *variable,
                        scope: record.scope,
                    });
                }
                memberships[variable.index] = memberships[variable.index].checked_add(1).ok_or(
                    SolverError::VariableMissingFromScopeOrder {
                        variable: *variable,
                        scope: scope_id,
                    },
                )?;
            }
        }
        self.validate_scope_order_replay()?;

        for (index, membership_count) in memberships.iter().copied().enumerate() {
            let variable = ExistentialVariableID {
                owner: self.owner,
                index,
            };
            let record = self.variable(variable)?;
            self.validate_scope(record.scope)?;
            if membership_count != 1 {
                return Err(SolverError::VariableMissingFromScopeOrder {
                    variable,
                    scope: record.scope,
                });
            }

            let occurrence = self.term(record.term)?;
            if occurrence.kind != SolverTermKind::Existential(variable)
                || occurrence.checked_type != record.declared_type
            {
                return Err(SolverError::MalformedExistentialOccurrence {
                    variable,
                    term: record.term,
                });
            }
            self.validate_variable_declared_type_visibility(variable)?;
            self.validate_placement(variable)?;
            self.validate_variable_edges(variable)?;
        }

        // A variable owns exactly one occurrence.  Checking the reverse edge
        // catches a duplicate occurrence that is not named by `variable.term`.
        for (index, term) in self.terms.iter().enumerate() {
            if let SolverTermKind::Existential(variable) = term.kind {
                self.validate_variable(variable)?;
                let term_id = SolverTermID {
                    owner: self.owner,
                    index,
                };
                if self.variable(variable)?.term != term_id {
                    return Err(SolverError::MalformedExistentialOccurrence {
                        variable,
                        term: term_id,
                    });
                }
            }
        }
        Ok(())
    }

    /// Validates the lifecycle record in addition to ordinary arena structure.
    fn validate_root_structure(
        &self,
        expected_phase: InferenceRootPhase,
    ) -> Result<(), SolverError> {
        self.validate_structure()?;
        let root = self.root.ok_or(SolverError::MalformedInferenceRootState)?;
        self.validate_scope(root.scope)?;
        let scope = &self.scopes[root.scope.index];
        if root.phase != expected_phase
            || scope.parent.is_some()
            || scope.island != root.boundary.scope_island()
        {
            return Err(SolverError::MalformedInferenceRootState);
        }
        match expected_phase {
            InferenceRootPhase::Open
                if !scope.open || self.active_scopes.first() != Some(&root.scope) =>
            {
                Err(SolverError::MalformedInferenceRootState)
            }
            InferenceRootPhase::Solved if scope.open || !self.active_scopes.is_empty() => {
                Err(SolverError::MalformedInferenceRootState)
            }
            _ => Ok(()),
        }
    }

    /// Reconstructs context order solely from persistent placement metadata.
    ///
    /// This is stronger than proving that an articulation is somewhere to an
    /// anchor's left. The allocation-time log must explain the exact immediate
    /// insertion, including in closed candidate-local scopes that will be
    /// compacted away rather than exported.
    fn validate_scope_order_replay(&self) -> Result<(), SolverError> {
        let mut replayed = vec![Vec::new(); self.scopes.len()];
        for index in 0..self.variables.len() {
            let variable = ExistentialVariableID {
                owner: self.owner,
                index,
            };
            let record = self.variable(variable)?;
            self.validate_scope(record.scope)?;
            let order = &mut replayed[record.scope.index];
            match record.placement {
                ExistentialPlacement::ScopeEdge => order.push(variable),
                ExistentialPlacement::ArticulatedBefore { target } => {
                    self.validate_variable(target)?;
                    if self.variable(target)?.scope != record.scope {
                        return Err(SolverError::InvalidExistentialPlacement { variable, target });
                    }
                    let position = order
                        .iter()
                        .position(|candidate| *candidate == target)
                        .ok_or(SolverError::InvalidExistentialPlacement { variable, target })?;
                    order.insert(position, variable);
                }
            }
        }
        for (index, replayed) in replayed.into_iter().enumerate() {
            if self.scopes[index].variables != replayed {
                return Err(SolverError::MalformedScopeOrder {
                    scope: SolverScopeID {
                        owner: self.owner,
                        index,
                    },
                });
            }
        }
        Ok(())
    }

    fn validate_scope_structure(&self) -> Result<(), SolverError> {
        for (index, scope) in self.scopes.iter().enumerate() {
            if let Some(parent) = scope.parent {
                self.validate_scope(parent)?;
                let mut cursor = Some(parent);
                let mut remaining = self.scopes.len();
                while let Some(ancestor) = cursor {
                    self.validate_scope(ancestor)?;
                    if ancestor.index == index || remaining == 0 {
                        return Err(SolverError::CyclicSolverScope {
                            scope: SolverScopeID {
                                owner: self.owner,
                                index,
                            },
                        });
                    }
                    remaining -= 1;
                    cursor = self.scopes[ancestor.index].parent;
                }
            }
        }

        for (position, scope) in self.active_scopes.iter().copied().enumerate() {
            self.validate_scope(scope)?;
            if !self.scopes[scope.index].open {
                return Err(SolverError::ScopeNotActive { scope });
            }
            let expected_parent = position
                .checked_sub(1)
                .map(|parent| self.active_scopes[parent]);
            if self.scopes[scope.index].parent != expected_parent {
                return Err(SolverError::MalformedActiveScopeStack { scope });
            }
        }
        for (index, scope) in self.scopes.iter().enumerate() {
            let scope_id = SolverScopeID {
                owner: self.owner,
                index,
            };
            let active_count = self
                .active_scopes
                .iter()
                .filter(|active| **active == scope_id)
                .count();
            if scope.open != (active_count == 1) {
                return Err(SolverError::MalformedScopeActivity { scope: scope_id });
            }
        }
        Ok(())
    }

    fn validate_term_graph(
        &self,
        term: SolverTermID,
        states: &mut [TermVisitState],
    ) -> Result<(), SolverError> {
        self.validate_term(term)?;
        match states[term.index] {
            TermVisitState::Visited => return Ok(()),
            TermVisitState::Visiting => return Err(SolverError::CyclicSolverTerm { term }),
            TermVisitState::Unvisited => states[term.index] = TermVisitState::Visiting,
        }

        let data = self.term(term)?;
        self.validate_type_term_graph(data.checked_type, states)?;
        match &data.kind {
            SolverTermKind::Ground(_) | SolverTermKind::Poisoned => {}
            SolverTermKind::Existential(variable) => self.validate_variable(*variable)?,
            SolverTermKind::Compound(compound) => {
                if let SolverCompoundTerm::IntrinsicApplication {
                    intrinsic,
                    arguments,
                } = compound
                {
                    let expected = intrinsic.arity();
                    let actual = arguments.len();
                    if actual != expected {
                        return Err(SolverError::WrongIntrinsicArity {
                            intrinsic: *intrinsic,
                            expected,
                            actual,
                        });
                    }
                }
                for child in compound.children() {
                    self.validate_term_graph(child, states)?;
                }
            }
        }
        states[term.index] = TermVisitState::Visited;
        Ok(())
    }

    fn validate_type_term_graph(
        &self,
        type_term: SolverTypeTerm,
        states: &mut [TermVisitState],
    ) -> Result<(), SolverError> {
        match type_term {
            SolverTypeTerm::Ground(_) | SolverTypeTerm::Poisoned => {
                self.validate_type_term(type_term)
            }
            SolverTypeTerm::Existential(variable) => self.validate_variable(variable),
            SolverTypeTerm::Compound(term) => self.validate_term_graph(term, states),
        }
    }

    fn validate_placement(&self, variable: ExistentialVariableID) -> Result<(), SolverError> {
        let record = self.variable(variable)?;
        let ExistentialPlacement::ArticulatedBefore { target } = record.placement else {
            return Ok(());
        };
        self.validate_variable(target)?;
        if self.variable(target)?.scope != record.scope
            || !self.variable_is_visible_to(variable, target)?
        {
            return Err(SolverError::InvalidExistentialPlacement { variable, target });
        }
        Ok(())
    }

    fn validate_variable_edges(&self, variable: ExistentialVariableID) -> Result<(), SolverError> {
        let record = self.variable(variable)?;
        for goal in &record.bounds.conformances {
            if goal.subject != variable {
                return Err(SolverError::ConformanceSubjectMismatch {
                    variable,
                    subject: goal.subject,
                });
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
        }
        Ok(())
    }

    fn variable_is_visible_at_scope_edge(
        &self,
        referenced: ExistentialVariableID,
        target_scope: SolverScopeID,
    ) -> Result<bool, SolverError> {
        let referenced_scope = self.variable(referenced)?.scope;
        self.validate_scope(referenced_scope)?;
        self.validate_scope(target_scope)?;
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
        self.validate_scope(referenced_scope)?;
        self.validate_scope(target_scope)?;
        if referenced_scope == target_scope {
            let order = &self.scopes[target_scope.index].variables;
            let referenced_position = order
                .iter()
                .position(|candidate| *candidate == referenced)
                .ok_or(SolverError::VariableMissingFromScopeOrder {
                    variable: referenced,
                    scope: referenced_scope,
                })?;
            let target_position = order
                .iter()
                .position(|candidate| *candidate == target)
                .ok_or(SolverError::VariableMissingFromScopeOrder {
                    variable: target,
                    scope: target_scope,
                })?;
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

/// Persistent controller for declaration- and statement-local inference.
///
/// At most one root is active. Beginning a nested root moves the complete outer
/// state onto `suspended_roots`; finishing or abandoning restores that exact
/// value without remapping handles or advancing its revision. The controller is
/// intentionally not cloneable, because lifecycle authority must have a single
/// owner.
#[derive(Debug)]
pub(super) struct Solver {
    semantic_owner: TypeID,
    active_root: Option<InferenceWorldState>,
    suspended_roots: Vec<InferenceWorldState>,
    #[cfg(test)]
    started_root_count: usize,
}

/// Opaque permission to mutate and eventually solve one open inference root.
#[derive(Debug)]
pub(super) struct ActiveInferenceRoot {
    owner: SolverOwnerID,
    scope: SolverScopeID,
    consumed: bool,
}

/// Opaque permission to read and finish one solved inference root.
#[derive(Debug)]
pub(super) struct SolvedInferenceRoot {
    owner: SolverOwnerID,
    scope: SolverScopeID,
    consumed: bool,
}

/// An isolated overload-candidate view of one open inference root.
///
/// The child owns freshly remapped solver handles and an explicit candidate
/// scope. Semantic checking can ask the narrow operations exposed below, but it
/// cannot reach the raw child world or its transaction. Dropping this value is
/// rejection: the enclosing root has never been borrowed mutably and therefore
/// needs no rollback.
pub(super) struct CandidateInferenceWorld {
    child: world::ChildSolverWorld,
    scope: SolverScopeID,
}

/// One candidate-owned compile-time term that may still contain local questions.
///
/// This handle is intentionally distinct from [`InferenceTerm`]. A candidate
/// world is not the active root, and importing its handle into ordinary
/// elaboration would bypass the child transaction that owns every constraint
/// attached to it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CandidateInferenceTerm(SolverTermID);

/// Candidate-owned evidence that one solver term denotes a type.
///
/// A ground type proof is portable because it contains only durable semantic
/// identity. Flexible and compound proofs retain their world owner, and every
/// operation that accepts this wrapper validates that owner before mutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CandidateInferenceTypeTerm(SolverTypeTerm);

/// One checked type imported under a candidate-local telescope overlay.
#[derive(Clone, Copy)]
pub(super) struct CandidateImportedTypeValue {
    pub(super) term: CandidateInferenceTerm,
    pub(super) flexible: bool,
}

/// Why a checked type could not cross into a candidate solver world.
#[derive(Debug)]
pub(super) enum CandidateTypeImportFailure {
    /// The current façade cannot structurally import this normal-form shape.
    Unsupported,
    /// Earlier recovery poisoned the checked type.
    Poisoned,
    /// Normalization rejected foreign, unknown, or malformed durable identity.
    Normalization(Box<CheckedTypeNormalizationError>),
    /// The solver rejected a foreign, unknown, or ill-typed candidate handle.
    Solver(Box<SolverError>),
}

/// Result of adding one speculative requirement to a candidate world.
pub(super) enum CandidateConstraintOutcome {
    /// The requirement is proved or has installed an isolated obligation.
    Accepted,
    /// Ground knowledge proves that the requirement cannot hold.
    Refuted,
    /// The current solver vocabulary cannot express a decisive requirement.
    Indeterminate,
    /// Recovery knowledge prevents this requirement from carrying meaning.
    Poisoned,
}

/// Result of adding one exact requirement to the active inference root.
///
/// Unlike candidate outcomes, an accepted requirement mutates the root that
/// will eventually authorize checked HIR publication. The four-way result
/// keeps contextual constructs from treating an unsupported or poisoned
/// relation as if it had solved their source question.
pub(super) enum InferenceConstraintOutcome {
    /// The requirement is proved or retained as an obligation for root solving.
    Accepted,
    /// Ground knowledge proves that the requirement cannot hold.
    Refuted,
    /// The current solver vocabulary cannot express a decisive requirement.
    Indeterminate,
    /// Recovery knowledge prevents this requirement from carrying meaning.
    Poisoned,
}

/// Whether one candidate-owned term was constructed with its required type.
///
/// This is a representation check, not a relation request: an API boundary
/// must not add constraints merely to make an ill-typed semantic request look
/// well formed. Flexible and dependent expected types are nevertheless
/// supported because both sides retain their exact child-world identities.
pub(super) enum CandidateTermTypeValidation {
    Matches,
    Mismatch,
    Poisoned,
}

/// A candidate whose local scope has closed and whose delta is validated.
///
/// The contained transaction has already passed child-world finish planning.
/// Candidate answers may therefore be zonked without risking that a malformed
/// or escaping local variable later invalidates the transaction paired with
/// them.
pub(super) struct SolvedCandidateInferenceWorld {
    transaction: world::WorldTransaction,
}

/// Candidate-local closure before ordinary ground applicability checking.
pub(super) enum CandidateLocalInferenceClosure {
    /// Every requested telescope argument is candidate-ground.
    Solved {
        world: Box<SolvedCandidateInferenceWorld>,
        inferred_arguments: Box<[CompileTimeTerm]>,
    },
    /// These requested arguments still name unsolved local variables.
    Unsolved { argument_indexes: Box<[usize]> },
    /// The candidate's accumulated requirements are contradictory.
    Refuted,
    /// Recovery knowledge prevents the candidate from carrying meaning.
    Poisoned,
}

/// Candidate state used only after every generic-local question has closed.
///
/// Ordinary and explicitly specialized declarations need no local telescope,
/// so they retain an open empty scope until ground applicability is complete.
/// Inferred generics enter through [`Self::Solved`], whose transaction is
/// already sealed. Both variants expose exactly the same ground classifier;
/// inference itself never fabricates a conversion witness or ranking quality.
pub(super) enum GroundCandidateInferenceWorld {
    Open(CandidateInferenceWorld),
    Solved(SolvedCandidateInferenceWorld),
}

/// Opaque authority to apply one successfully closed candidate to its parent.
///
/// Prepared overload meaning remains separate from this value. The overload
/// layer compares every candidate before presenting exactly one transaction for
/// commit, while the solver independently verifies the parent owner and
/// revision.
pub(super) struct CandidateInferenceTransaction {
    transaction: world::WorldTransaction,
}

/// Solver-level result of closing one candidate-local inference scope.
pub(super) enum CandidateInferenceClosure {
    /// Every local question was solved and the delta may be selected.
    Viable(Box<CandidateInferenceTransaction>),
    /// The candidate's requirements contradict already-known information.
    Refuted,
    /// The candidate needs information this inference island cannot yet supply.
    Indeterminate,
    /// Earlier error recovery prevents this candidate from carrying meaning.
    Poisoned,
}

/// Ground convertibility knowledge observed inside one candidate world.
///
/// The positive case carries durable evidence only. Solver-local obligations
/// remain sealed inside the candidate and cannot accidentally enter HIR.
pub(super) enum CandidateTypeConvertibility {
    Proven(TypeConvertibilityWitness),
    Refuted,
    Indeterminate,
    Poisoned,
}

impl CandidateInferenceWorld {
    /// Maps one immediate-parent term into this isolated candidate owner.
    ///
    /// The child snapshot already contains every term that was visible when the
    /// candidate forked. This proof-bearing projection preserves the term's
    /// arena position while changing only its solver owner, so constraints can
    /// flow back to inherited variables through the eventual transaction.
    pub(super) fn import_parent_term(
        &self,
        term: InferenceTerm,
    ) -> Result<CandidateInferenceTerm, SolverError> {
        self.child.parent_term(term.0).map(CandidateInferenceTerm)
    }

    /// Checks the recorded type of a term against one expected type value.
    ///
    /// The expected term may be an earlier argument in a dependent telescope.
    /// Projecting it in this exact child makes that dependency explicit while
    /// keeping the parent world immutable. Different solver type identities
    /// are a malformed request; this operation intentionally does not install
    /// an equality constraint to repair one.
    pub(super) fn validate_term_type(
        &self,
        types: &TypeStore,
        term: CandidateInferenceTerm,
        expected_type: CandidateInferenceTerm,
    ) -> Result<CandidateTermTypeValidation, SolverError> {
        let actual = self.child.checked_type(term.0)?;
        let expected = self.child.project_type_term(types, expected_type.0)?;
        if matches!(actual, SolverTypeTerm::Poisoned)
            || matches!(expected, SolverTypeTerm::Poisoned)
        {
            Ok(CandidateTermTypeValidation::Poisoned)
        } else if actual == expected {
            Ok(CandidateTermTypeValidation::Matches)
        } else {
            Ok(CandidateTermTypeValidation::Mismatch)
        }
    }

    /// Imports a rigid value using its immutable generic-signature proof.
    ///
    /// General rigid values cannot prove their type through [`TypeStore`]
    /// alone. The declaration inventory proves that the requested reference is
    /// the parameter described by `signature`, while the signature supplies
    /// the checked value type established during telescope checking.
    pub(super) fn import_rigid_parameter(
        &mut self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
        declaration: DeclRef,
        signature: GenericParameterSignature,
    ) -> Result<CandidateInferenceTerm, SolverError> {
        if !declarations.contains_reference(declaration)
            || signature.declaration().content() != declaration.content()
            || signature.binding()
                != declarations
                    .content(declaration.content())
                    .filter(|content| {
                        matches!(content.kind(), DeclContentKind::GenericParameter(_))
                    })
                    .map(|content| content.binding())
                    .ok_or(SolverError::GroundTermRequiresProof)?
        {
            return Err(SolverError::GroundTermRequiresProof);
        }

        self.child
            .ground_rigid_parameter(types, declaration, signature.declared_type())
            .map(CandidateInferenceTerm)
    }

    /// Imports a checked type under an ordered candidate-telescope overlay.
    ///
    /// `overlay` pairs exact template or contextual parameter references with
    /// the candidate terms introduced for earlier telescope slots. A direct
    /// reference to one of those slots remains flexible; outer rigid and
    /// concrete type values remain durable. Compound type structure is kept
    /// outside this initial façade until its normal-form DAG can be imported
    /// without erasing solver ownership.
    pub(super) fn import_candidate_type_value(
        &mut self,
        types: &TypeStore,
        normalizer: &CompileTimeNormalizer<'_>,
        base_environment: &NormalizationEnvironment,
        overlay: &[(DeclRef, CandidateInferenceTerm)],
        checked_type: CheckedTypeTerm,
    ) -> Result<CandidateImportedTypeValue, CandidateTypeImportFailure> {
        let checked_type = normalizer
            .normalize_checked_type(checked_type, base_environment)
            .map_err(|source| match source {
                CheckedTypeNormalizationError::UnsupportedNormalForm { .. } => {
                    CandidateTypeImportFailure::Unsupported
                }
                source => CandidateTypeImportFailure::Normalization(Box::new(source)),
            })?;
        if checked_type.contains_error() {
            return Err(CandidateTypeImportFailure::Poisoned);
        }

        if let CompileTimeTerm::RigidParameter(parameter) = checked_type.as_compile_time_term() {
            if let Some((_, term)) = overlay
                .iter()
                .find(|(candidate, _)| *candidate == parameter)
            {
                self.validate_overlay_type_value(types, *term)?;
                return Ok(CandidateImportedTypeValue {
                    term: *term,
                    flexible: true,
                });
            }
        }
        if matches!(
            checked_type.as_compile_time_term(),
            CompileTimeTerm::Compound(_)
        ) {
            return Err(CandidateTypeImportFailure::Unsupported);
        }

        let term = self
            .import_type_value(types, checked_type)
            .map_err(|source| CandidateTypeImportFailure::Solver(Box::new(source)))?;
        Ok(CandidateImportedTypeValue {
            term,
            flexible: false,
        })
    }

    /// Validates that one overlay handle is a type value in this exact child.
    fn validate_overlay_type_value(
        &self,
        types: &TypeStore,
        term: CandidateInferenceTerm,
    ) -> Result<(), CandidateTypeImportFailure> {
        self.project_type(types, term)
            .map(|_| ())
            .map_err(|source| CandidateTypeImportFailure::Solver(Box::new(source)))
    }

    /// Imports one durable checked type as a candidate-local type value.
    pub(super) fn import_type_value(
        &mut self,
        types: &TypeStore,
        checked_type: CheckedTypeTerm,
    ) -> Result<CandidateInferenceTerm, SolverError> {
        self.child
            .ground_type_value(types, checked_type)
            .map(|(term, _)| CandidateInferenceTerm(term))
    }

    /// Imports one durable compile-time term with its already-checked type.
    pub(super) fn import_compile_time_term(
        &mut self,
        types: &TypeStore,
        term: CompileTimeTerm,
        checked_type: CheckedTypeTerm,
    ) -> Result<CandidateInferenceTerm, SolverError> {
        self.child
            .ground_term(types, term, checked_type)
            .map(CandidateInferenceTerm)
    }

    /// Imports a durable type for use as an existential's declared type.
    pub(super) fn import_checked_type(
        &self,
        types: &TypeStore,
        checked_type: CheckedTypeTerm,
    ) -> Result<CandidateInferenceTypeTerm, SolverError> {
        self.child
            .ground_type(types, checked_type)
            .map(CandidateInferenceTypeTerm)
    }

    /// Proves that a candidate-owned term may itself be used as a type.
    pub(super) fn project_type(
        &self,
        types: &TypeStore,
        term: CandidateInferenceTerm,
    ) -> Result<CandidateInferenceTypeTerm, SolverError> {
        self.child
            .project_type_term(types, term.0)
            .map(CandidateInferenceTypeTerm)
    }

    /// Introduces one typed telescope question at the candidate scope edge.
    pub(super) fn introduce_existential(
        &mut self,
        declared_type: CandidateInferenceTypeTerm,
        preference: SolutionPreference,
        origin: InferenceOrigin,
    ) -> Result<CandidateInferenceTerm, SolverError> {
        let variable = self
            .child
            .introduce_existential(declared_type.0, preference, origin)?;
        self.child
            .existential_term(variable)
            .map(CandidateInferenceTerm)
    }

    /// Constrains two candidate terms to denote the same compile-time value.
    ///
    /// This relation is intentionally category-general. Source generic-call
    /// inference currently uses directional type convertibility, while
    /// indexed value structure can later use this exact lane without adding a
    /// second kind of generic parameter.
    pub(super) fn enforce_term_identity(
        &mut self,
        types: &TypeStore,
        left: CandidateInferenceTerm,
        right: CandidateInferenceTerm,
        origin: InferenceOrigin,
    ) -> Result<CandidateConstraintOutcome, SolverError> {
        let enforcement = self
            .child
            .enforce_term_identity(types, left.0, right.0, origin)?;
        Ok(Self::constraint_outcome(enforcement))
    }

    /// Constrains one candidate-local type value to convert to another.
    pub(super) fn enforce_type_convertibility(
        &mut self,
        types: &TypeStore,
        source: CandidateInferenceTerm,
        destination: CandidateInferenceTerm,
        origin: InferenceOrigin,
    ) -> Result<CandidateConstraintOutcome, SolverError> {
        let enforcement =
            self.child
                .enforce_type_convertibility(types, source.0, destination.0, origin)?;
        Ok(Self::constraint_outcome(enforcement))
    }

    fn constraint_outcome<Proven, Deferred>(
        enforcement: RelationEnforcement<Proven, Deferred>,
    ) -> CandidateConstraintOutcome {
        match enforcement {
            RelationEnforcement::Proven(_) | RelationEnforcement::Deferred(_) => {
                CandidateConstraintOutcome::Accepted
            }
            RelationEnforcement::Refuted => CandidateConstraintOutcome::Refuted,
            RelationEnforcement::Indeterminate => CandidateConstraintOutcome::Indeterminate,
            RelationEnforcement::Poisoned => CandidateConstraintOutcome::Poisoned,
        }
    }

    /// Classifies one already-checked argument against a parameter type.
    ///
    /// Both endpoints are durable ground types. Classification still runs
    /// through the candidate-owned relation lane, which keeps applicability
    /// effects isolated without exposing raw solver terms to overload policy.
    pub(super) fn prepare_checked_type_convertibility(
        &self,
        types: &TypeStore,
        source: CheckedTypeTerm,
        destination: CheckedTypeTerm,
    ) -> Result<CandidateTypeConvertibility, SolverError> {
        let enforcement =
            self.child
                .enforce_checked_type_convertibility(types, source, destination)?;

        Ok(match enforcement {
            RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(witness)) => {
                CandidateTypeConvertibility::Proven(witness)
            }
            RelationEnforcement::Proven(TypeConvertibilityEvidence::Reflexive) => {
                unreachable!("checked ground endpoints produce durable relation evidence")
            }
            RelationEnforcement::Deferred(_) => {
                unreachable!("checked ground endpoints cannot install a deferred obligation")
            }
            RelationEnforcement::Refuted => CandidateTypeConvertibility::Refuted,
            RelationEnforcement::Indeterminate => CandidateTypeConvertibility::Indeterminate,
            RelationEnforcement::Poisoned => CandidateTypeConvertibility::Poisoned,
        })
    }

    /// Buffers a speculative diagnostic until this candidate is selected.
    #[allow(
        dead_code,
        reason = "ground candidate applicability uses structured rejection reasons, while this method defines the transactional diagnostic-buffer boundary"
    )]
    pub(super) fn emit_diagnostic(&mut self, diagnostic: Diagnostic) {
        self.child.emit_diagnostic(diagnostic);
    }

    /// Solves the candidate scope and seals a parent-bound transaction.
    pub(super) fn finish(
        mut self,
        types: &TypeStore,
    ) -> Result<CandidateInferenceClosure, SolverError> {
        if let Err(error) = self.child.close_scope(types, self.scope) {
            return match error {
                SolverError::ContradictoryBounds(_)
                | SolverError::ResolvedVariableViolatesConstraints { .. } => {
                    Ok(CandidateInferenceClosure::Refuted)
                }
                SolverError::UnsolvedExistentials { .. } => {
                    Ok(CandidateInferenceClosure::Indeterminate)
                }
                SolverError::PoisonedTerm | SolverError::PoisonedChildVariable { .. } => {
                    Ok(CandidateInferenceClosure::Poisoned)
                }
                error => Err(error),
            };
        }

        match self.child.finish(types) {
            Ok(transaction) => Ok(CandidateInferenceClosure::Viable(Box::new(
                CandidateInferenceTransaction { transaction },
            ))),
            Err(
                SolverError::ContradictoryBounds(_)
                | SolverError::ResolvedVariableViolatesConstraints { .. },
            ) => Ok(CandidateInferenceClosure::Refuted),
            Err(
                SolverError::UnsolvedExistentials { .. }
                | SolverError::EscapingChildVariable { .. },
            ) => Ok(CandidateInferenceClosure::Indeterminate),
            Err(SolverError::PoisonedTerm | SolverError::PoisonedChildVariable { .. }) => {
                Ok(CandidateInferenceClosure::Poisoned)
            }
            Err(error) => Err(error),
        }
    }

    /// Solves this candidate's local telescope and validates its transaction.
    ///
    /// Requested terms are zonked only after child-world finish has proved that
    /// no local identity escapes into the parent delta. Unsolved variables are
    /// reported by requested argument position so overload policy can name the
    /// corresponding generic binders instead of turning one failed candidate
    /// into a global indeterminate result.
    pub(super) fn solve_local_scope(
        mut self,
        types: &TypeStore,
        requested: &[CandidateInferenceTerm],
    ) -> Result<CandidateLocalInferenceClosure, SolverError> {
        for term in requested {
            self.child.validate_term(term.0)?;
        }

        if let Err(error) = self.child.close_scope(types, self.scope) {
            return match error {
                SolverError::UnsolvedExistentials { unresolved, .. } => {
                    let unresolved = unresolved
                        .iter()
                        .map(|entry| entry.variable)
                        .collect::<Vec<_>>();
                    let argument_indexes = requested
                        .iter()
                        .enumerate()
                        .filter_map(|(index, term)| {
                            let SolverTermKind::Existential(variable) =
                                self.child.term(term.0).ok()?.kind
                            else {
                                return None;
                            };
                            unresolved.contains(&variable).then_some(index)
                        })
                        .collect::<Vec<_>>();
                    if argument_indexes.len() != unresolved.len() {
                        // Candidate callers request every telescope
                        // existential. An additional unresolved local can only
                        // arise from future articulation or structural
                        // inference work; reject it without pretending that an
                        // unrelated parameter position explains the failure.
                        return Ok(CandidateLocalInferenceClosure::Refuted);
                    }
                    Ok(CandidateLocalInferenceClosure::Unsolved {
                        argument_indexes: argument_indexes.into_boxed_slice(),
                    })
                }
                SolverError::ContradictoryBounds(_)
                | SolverError::ResolvedVariableViolatesConstraints { .. } => {
                    Ok(CandidateLocalInferenceClosure::Refuted)
                }
                SolverError::PoisonedTerm | SolverError::PoisonedChildVariable { .. } => {
                    Ok(CandidateLocalInferenceClosure::Poisoned)
                }
                error => Err(error),
            };
        }

        let transaction = match self.child.finish(types) {
            Ok(transaction) => transaction,
            Err(
                SolverError::ContradictoryBounds(_)
                | SolverError::ResolvedVariableViolatesConstraints { .. },
            ) => return Ok(CandidateLocalInferenceClosure::Refuted),
            Err(SolverError::PoisonedTerm | SolverError::PoisonedChildVariable { .. }) => {
                return Ok(CandidateLocalInferenceClosure::Poisoned);
            }
            Err(error) => return Err(error),
        };
        let inferred_arguments = requested
            .iter()
            .map(|term| transaction.finalize_candidate_term(types, term.0))
            .collect::<Result<Vec<_>, _>>()?
            .into_boxed_slice();

        Ok(CandidateLocalInferenceClosure::Solved {
            world: Box::new(SolvedCandidateInferenceWorld { transaction }),
            inferred_arguments,
        })
    }
}

impl GroundCandidateInferenceWorld {
    /// Wraps a candidate that has no local telescope to solve.
    pub(super) fn open(candidate: CandidateInferenceWorld) -> Self {
        Self::Open(candidate)
    }

    /// Wraps a candidate whose local telescope has already been solved.
    pub(super) fn solved(candidate: Box<SolvedCandidateInferenceWorld>) -> Self {
        Self::Solved(*candidate)
    }

    /// Forks one nested overload candidate from this speculative parent.
    ///
    /// Recursive contextual checking must not return to the shared statement
    /// root: doing so would let one outer candidate publish the inner choice
    /// seen only in its parameter context. Both open ordinary candidates and
    /// already-solved generic candidates retain a complete child-world
    /// snapshot, so another candidate island can be nested beneath either
    /// representation without weakening ownership.
    pub(super) fn fork_nested_candidate_world(
        &self,
        types: &TypeStore,
    ) -> Result<CandidateInferenceWorld, SolverError> {
        let mut child = match self {
            Self::Open(candidate) => candidate.child.child_world(),
            Self::Solved(candidate) => candidate.transaction.child_world(),
        };
        let scope = child.open_scope(types, InferenceIsland::Candidate)?;
        Ok(CandidateInferenceWorld { child, scope })
    }

    /// Composes one selected nested candidate into this speculative parent.
    ///
    /// The transaction is immediate-parent-bound. Committing it here changes
    /// only the outer candidate snapshot; dropping that outer candidate still
    /// rejects every nested constraint and buffered diagnostic atomically.
    pub(super) fn commit_nested_candidate_world(
        &mut self,
        types: &TypeStore,
        transaction: &mut CandidateInferenceTransaction,
    ) -> Result<(), SolverError> {
        match self {
            Self::Open(candidate) => candidate
                .child
                .commit_world(types, &mut transaction.transaction),
            Self::Solved(candidate) => candidate
                .transaction
                .commit_child_world(types, &mut transaction.transaction),
        }
    }

    /// Classifies durable endpoints without retaining inference-pass evidence.
    pub(super) fn prepare_checked_type_convertibility(
        &self,
        types: &TypeStore,
        source: CheckedTypeTerm,
        destination: CheckedTypeTerm,
    ) -> Result<CandidateTypeConvertibility, SolverError> {
        let enforcement =
            match self {
                Self::Open(candidate) => candidate.child.enforce_checked_type_convertibility(
                    types,
                    source,
                    destination,
                )?,
                Self::Solved(candidate) => candidate
                    .transaction
                    .enforce_checked_type_convertibility(types, source, destination)?,
            };

        Ok(match enforcement {
            RelationEnforcement::Proven(TypeConvertibilityEvidence::Ground(witness)) => {
                CandidateTypeConvertibility::Proven(witness)
            }
            RelationEnforcement::Proven(TypeConvertibilityEvidence::Reflexive) => {
                unreachable!("checked ground endpoints produce durable relation evidence")
            }
            RelationEnforcement::Deferred(_) => {
                unreachable!("checked ground endpoints cannot install a deferred obligation")
            }
            RelationEnforcement::Refuted => CandidateTypeConvertibility::Refuted,
            RelationEnforcement::Indeterminate => CandidateTypeConvertibility::Indeterminate,
            RelationEnforcement::Poisoned => CandidateTypeConvertibility::Poisoned,
        })
    }

    /// Finishes an empty open scope or releases an already validated delta.
    pub(super) fn finish(
        self,
        types: &TypeStore,
    ) -> Result<CandidateInferenceClosure, SolverError> {
        match self {
            Self::Open(candidate) => candidate.finish(types),
            Self::Solved(candidate) => Ok(CandidateInferenceClosure::Viable(Box::new(
                CandidateInferenceTransaction {
                    transaction: candidate.transaction,
                },
            ))),
        }
    }
}

impl Solver {
    /// Creates a quiescent controller tied to one program-owned semantic model.
    pub(super) fn new(types: &TypeStore) -> Self {
        Self {
            semantic_owner: types.type_classifier().type_id(),
            active_root: None,
            suspended_roots: Vec::new(),
            #[cfg(test)]
            started_root_count: 0,
        }
    }

    /// Forks one candidate from the unchanged active inference root.
    pub(super) fn fork_candidate_world(
        &self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
    ) -> Result<CandidateInferenceWorld, SolverError> {
        let mut child = self.child_world(active)?;
        let scope = child.open_scope(types, InferenceIsland::Candidate)?;
        Ok(CandidateInferenceWorld { child, scope })
    }

    /// Applies one selected candidate to the exact root that created it.
    pub(super) fn commit_candidate_world(
        &mut self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        transaction: &mut CandidateInferenceTransaction,
    ) -> Result<(), SolverError> {
        self.commit_world(types, active, &mut transaction.transaction)
    }

    /// Begins a fresh, parentless root after validating its nesting authority.
    ///
    /// A top-level root passes `None`. A nested root must present the capability
    /// for the currently open root, preventing stale or suspended capabilities
    /// from changing the controller stack.
    pub(super) fn begin_inference_root(
        &mut self,
        types: &TypeStore,
        parent: Option<&ActiveInferenceRoot>,
        boundary: InferenceRootBoundary,
    ) -> Result<ActiveInferenceRoot, SolverError> {
        self.validate_semantic_owner(types)?;
        match (&self.active_root, parent) {
            (None, None) if self.suspended_roots.is_empty() => {}
            (Some(_), Some(parent)) => {
                self.validate_active_capability(parent)?;
            }
            (None, _) if !self.suspended_roots.is_empty() => {
                return Err(SolverError::MalformedInferenceRootStack);
            }
            _ => return Err(SolverError::InferenceRootNestingAuthorityRequired),
        }
        if let Some(active) = &self.active_root {
            active.validate_root_structure(InferenceRootPhase::Open)?;
        }

        let mut world = InferenceWorldState::new(types);
        let scope = world.open_scope(types, boundary.scope_island())?;
        debug_assert_eq!(world.scopes[scope.index].parent, None);
        world.root = Some(InferenceRootRecord {
            scope,
            boundary,
            phase: InferenceRootPhase::Open,
        });

        if let Some(outer) = self.active_root.take() {
            self.suspended_roots.push(outer);
        }
        let owner = world.owner;
        self.active_root = Some(world);
        #[cfg(test)]
        {
            self.started_root_count += 1;
        }
        Ok(ActiveInferenceRoot {
            owner,
            scope,
            consumed: false,
        })
    }

    /// Atomically solves every lexical scope in the active root, inner first.
    ///
    /// Solving occurs in a clone. If any scope is malformed, contradictory, or
    /// underconstrained, neither the live world nor the capability changes.
    pub(super) fn solve_inference_root(
        &mut self,
        types: &TypeStore,
        active: &mut ActiveInferenceRoot,
    ) -> Result<SolvedInferenceRoot, InferenceRootSolveFailure> {
        self.solve_inference_root_impl(types, active)
            .map_err(|error| InferenceRootSolveFailure {
                owner: active.owner,
                scope: active.scope,
                revision: self
                    .active_root
                    .as_ref()
                    .filter(|world| world.owner == active.owner)
                    .map(InferenceWorldState::revision),
                error: Box::new(error),
            })
    }

    fn solve_inference_root_impl(
        &mut self,
        types: &TypeStore,
        active: &mut ActiveInferenceRoot,
    ) -> Result<SolvedInferenceRoot, SolverError> {
        self.validate_semantic_owner(types)?;
        self.validate_active_capability(active)?;

        let mut solved = self
            .active_root
            .as_ref()
            .expect("validated active inference root")
            .clone();
        solved.validate_root_structure(InferenceRootPhase::Open)?;
        while let Some(scope) = solved.active_scopes.last().copied() {
            solved.close_scope(types, scope)?;
        }
        solved.validate_structure()?;
        solved.root.as_mut().expect("validated root record").phase = InferenceRootPhase::Solved;

        self.active_root = Some(solved);
        active.consumed = true;
        Ok(SolvedInferenceRoot {
            owner: active.owner,
            scope: active.scope,
            consumed: false,
        })
    }

    /// Destroys a solved root, returns its diagnostics, and restores its parent.
    pub(super) fn finish_inference_root(
        &mut self,
        solved: &mut SolvedInferenceRoot,
    ) -> Result<Vec<Diagnostic>, SolverError> {
        self.validate_solved_capability(solved)?;
        self.active_root
            .as_ref()
            .expect("validated solved inference root")
            .validate_root_structure(InferenceRootPhase::Solved)?;

        let world = self.active_root.take().expect("validated active root");
        let diagnostics = world.diagnostics;
        self.active_root = self.suspended_roots.pop();
        solved.consumed = true;
        Ok(diagnostics)
    }

    /// Discards an open root and restores its parent without leaking state.
    pub(super) fn abandon_inference_root(
        &mut self,
        active: &mut ActiveInferenceRoot,
    ) -> Result<(), SolverError> {
        self.validate_active_capability(active)?;
        self.active_root
            .as_ref()
            .expect("validated active inference root")
            .validate_root_structure(InferenceRootPhase::Open)?;

        self.active_root = self.suspended_roots.pop();
        active.consumed = true;
        Ok(())
    }

    /// Consumes a root that failed to solve without discarding its diagnostics.
    ///
    /// Ordinary abandonment is appropriate for speculation because its
    /// diagnostics are conditional. A declaration or statement root is not
    /// speculative: source errors emitted before solving remain valid even
    /// when another inference question prevents closure. This operation
    /// extracts those diagnostics, removes all solver identities from the
    /// failure description, and restores the exact suspended parent.
    pub(super) fn close_failed_inference_root(
        &mut self,
        active: &mut ActiveInferenceRoot,
        failure: InferenceRootSolveFailure,
    ) -> Result<FailedInferenceRoot, SolverError> {
        self.validate_active_capability(active)?;
        if failure.owner != active.owner || failure.scope != active.scope {
            return Err(SolverError::ForeignInferenceRoot);
        }
        let current_revision = self
            .active_root
            .as_ref()
            .expect("validated active inference root")
            .revision();
        if failure.revision != Some(current_revision) {
            return Err(SolverError::StaleInferenceRootSolveFailure);
        }
        self.active_root
            .as_ref()
            .expect("validated active inference root")
            .validate_root_structure(InferenceRootPhase::Open)?;

        let reason = InferenceRootClosureReason::from_solver_error(&failure.error);
        let world = self.active_root.take().expect("validated active root");
        self.active_root = self.suspended_roots.pop();
        active.consumed = true;
        Ok(FailedInferenceRoot {
            diagnostics: world.diagnostics,
            reason,
        })
    }

    /// Imports one durable checked type into the matching open root.
    pub(super) fn import_checked_type(
        &self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        checked_type: CheckedTypeTerm,
    ) -> Result<InferenceTypeTerm, SolverError> {
        let world = self.open_world(active)?;
        let term = world.ground_type(types, checked_type)?;
        Ok(InferenceTypeTerm {
            owner: active.owner,
            term,
        })
    }

    /// Returns the root identity that must accompany a private elaboration draft.
    pub(super) fn draft_owner(
        &self,
        active: &ActiveInferenceRoot,
    ) -> Result<InferenceDraftOwner, SolverError> {
        self.validate_active_capability(active)?;
        Ok(InferenceDraftOwner(active.owner))
    }

    /// Validates one complete vector of terms at an open inference boundary.
    ///
    /// A relation provider must establish the semantic program, root, and term
    /// ownership before it consults any semantic inventory. Otherwise an empty
    /// or irrelevant inventory could turn a coherent foreign solver, a stale
    /// root capability, or a foreign term into an apparently valid negative
    /// relation answer. Performing the check as one boundary operation also
    /// prevents candidate count from deciding how many inputs happen to
    /// receive ownership validation.
    pub(super) fn validate_open_terms(
        &self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        terms: &[InferenceTerm],
    ) -> Result<(), SolverError> {
        self.validate_semantic_owner(types)?;
        let world = self.open_world(active)?;
        for term in terms {
            world.checked_type(term.0)?;
        }
        Ok(())
    }

    /// Imports one durable type value as a solver-local term.
    pub(super) fn import_type_value(
        &mut self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        checked_type: CheckedTypeTerm,
    ) -> Result<InferenceTerm, SolverError> {
        let (term, _) = self
            .open_world_mut(active)?
            .ground_type_value(types, checked_type)?;
        Ok(InferenceTerm(term))
    }

    /// Introduces one existential occurrence with an explicit semantic origin.
    pub(super) fn introduce_existential(
        &mut self,
        active: &ActiveInferenceRoot,
        declared_type: InferenceTypeTerm,
        preference: SolutionPreference,
        origin: InferenceOrigin,
    ) -> Result<InferenceTerm, SolverError> {
        self.validate_active_inference_type(active, declared_type)?;
        let world = self.open_world_mut(active)?;
        let variable = world.introduce_existential(declared_type.term, preference, origin)?;
        world.existential_term(variable).map(InferenceTerm)
    }

    /// Returns the solver-local checked type of one opaque term.
    pub(super) fn checked_type(
        &self,
        active: &ActiveInferenceRoot,
        term: InferenceTerm,
    ) -> Result<InferenceTypeTerm, SolverError> {
        let world = self.open_world(active)?;
        let term = world.checked_type(term.0)?;
        Ok(InferenceTypeTerm {
            owner: active.owner,
            term,
        })
    }

    /// Proves that one opaque term denotes a type inside the matching root.
    ///
    /// This projection is deliberately separate from [`Self::checked_type`]:
    /// the latter asks for the classifier of a term, while this operation asks
    /// whether the term itself may appear wherever a type is required.
    pub(super) fn project_type(
        &self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        term: InferenceTerm,
    ) -> Result<InferenceTypeTerm, SolverError> {
        let world = self.open_world(active)?;
        let term = world.project_type_term(types, term.0)?;
        Ok(InferenceTypeTerm {
            owner: active.owner,
            term,
        })
    }

    /// Enforces type convertibility without exposing relation-arena handles.
    pub(super) fn enforce_type_convertibility(
        &mut self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        source: InferenceTerm,
        destination: InferenceTerm,
        origin: InferenceOrigin,
    ) -> Result<InferenceTypeConvertibility, SolverError> {
        let enforcement = self.open_world_mut(active)?.enforce_type_convertibility(
            types,
            source.0,
            destination.0,
            origin,
        )?;
        let pending = |evidence| PendingTypeConvertibility {
            source: source.0,
            destination: destination.0,
            evidence,
        };

        Ok(match enforcement {
            RelationEnforcement::Proven(evidence) => InferenceTypeConvertibility::Proven(pending(
                PendingTypeConvertibilityEvidence::Proven(evidence),
            )),
            RelationEnforcement::Deferred(evidence) => InferenceTypeConvertibility::Deferred(
                pending(PendingTypeConvertibilityEvidence::Deferred(evidence)),
            ),
            RelationEnforcement::Refuted => InferenceTypeConvertibility::Refuted,
            RelationEnforcement::Indeterminate => InferenceTypeConvertibility::Indeterminate,
            RelationEnforcement::Poisoned => InferenceTypeConvertibility::Poisoned,
        })
    }

    /// Constrains two active-root type values to have exact identity.
    ///
    /// Contextual empty-array elaboration uses this relation to answer its
    /// element-type question only after an Array destination has been selected.
    /// Keeping the relation at the solver boundary prevents semantic checking
    /// from manufacturing a solution by mutating existential storage directly.
    pub(super) fn enforce_type_identity(
        &mut self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        left: InferenceTerm,
        right: InferenceTerm,
        origin: InferenceOrigin,
    ) -> Result<InferenceConstraintOutcome, SolverError> {
        let enforcement = self
            .open_world_mut(active)?
            .enforce_type_identity(types, left.0, right.0, origin)?;
        Ok(match enforcement {
            RelationEnforcement::Proven(_) | RelationEnforcement::Deferred(_) => {
                InferenceConstraintOutcome::Accepted
            }
            RelationEnforcement::Refuted => InferenceConstraintOutcome::Refuted,
            RelationEnforcement::Indeterminate => InferenceConstraintOutcome::Indeterminate,
            RelationEnforcement::Poisoned => InferenceConstraintOutcome::Poisoned,
        })
    }

    /// Marks the existential named by one occurrence as recovery knowledge.
    pub(super) fn poison_existential(
        &mut self,
        active: &ActiveInferenceRoot,
        occurrence: InferenceTerm,
    ) -> Result<(), SolverError> {
        let world = self.open_world_mut(active)?;
        let SolverTermKind::Existential(variable) = world.term(occurrence.0)?.kind else {
            return Err(SolverError::ExpectedExistentialOccurrence { term: occurrence.0 });
        };
        world.poison(variable)
    }

    /// Buffers one diagnostic in the matching root until that root closes.
    pub(super) fn emit_diagnostic(
        &mut self,
        active: &ActiveInferenceRoot,
        diagnostic: Diagnostic,
    ) -> Result<(), SolverError> {
        self.open_world_mut(active)?.emit_diagnostic(diagnostic);
        Ok(())
    }

    /// Zonk one solver-local term while the matching solved root is alive.
    pub(super) fn zonk_term(
        &self,
        types: &TypeStore,
        solved: &SolvedInferenceRoot,
        term: InferenceTerm,
    ) -> Result<CompileTimeTerm, SolverError> {
        self.solved_world(solved)?.finalize_term(types, term.0)
    }

    /// Zonk one solver-local type while the matching solved root is alive.
    pub(super) fn zonk_type(
        &self,
        types: &TypeStore,
        solved: &SolvedInferenceRoot,
        type_term: InferenceTypeTerm,
    ) -> Result<CheckedTypeTerm, SolverError> {
        if type_term.owner != solved.owner {
            return Err(SolverError::ForeignInferenceRoot);
        }
        self.solved_world(solved)?
            .finalize_type_term(types, type_term.term)
    }

    /// Reifies pending convertibility as durable checked-type evidence.
    ///
    /// The initial evidence records what was known while the root was open.
    /// Reclassification after zonking is the authority for HIR: it converts a
    /// reflexive or deferred solver proof into endpoints and a witness owned by
    /// the program's type store.
    pub(super) fn zonk_type_convertibility(
        &self,
        types: &TypeStore,
        solved: &SolvedInferenceRoot,
        pending: &PendingTypeConvertibility,
    ) -> Result<TypeConvertibilityWitness, SolverError> {
        let world = self.solved_world(solved)?;
        let source = world.finalize_type_value(types, pending.source)?;
        let destination = world.finalize_type_value(types, pending.destination)?;

        match &pending.evidence {
            PendingTypeConvertibilityEvidence::Proven(TypeConvertibilityEvidence::Ground(
                witness,
            )) if witness.source_type() != source || witness.destination_type() != destination => {
                return Err(SolverError::PendingConvertibilityEvidenceMismatch);
            }
            PendingTypeConvertibilityEvidence::Proven(TypeConvertibilityEvidence::Ground(_)) => {}
            PendingTypeConvertibilityEvidence::Proven(TypeConvertibilityEvidence::Reflexive)
                if pending.source != pending.destination =>
            {
                return Err(SolverError::PendingConvertibilityEvidenceMismatch);
            }
            PendingTypeConvertibilityEvidence::Proven(TypeConvertibilityEvidence::Reflexive) => {}
            PendingTypeConvertibilityEvidence::Deferred(obligation)
                if obligation.source() != pending.source
                    || obligation.destination() != pending.destination =>
            {
                return Err(SolverError::PendingConvertibilityEvidenceMismatch);
            }
            PendingTypeConvertibilityEvidence::Deferred(_) => {}
        }

        match types.classify_type_convertibility(source, destination)? {
            TypeConvertibilityClassification::Convertible(witness) => Ok(witness),
            TypeConvertibilityClassification::Unrelated => {
                Err(SolverError::ConvertibilityNotProvenAfterSolving)
            }
            TypeConvertibilityClassification::Poisoned => Err(SolverError::PoisonedTerm),
        }
    }

    /// Validates a solved capability before releasing an ID-free draft.
    pub(super) fn validate_solved_root(
        &self,
        solved: &SolvedInferenceRoot,
    ) -> Result<(), SolverError> {
        self.solved_world(solved).map(|_| ())
    }

    /// Validates that a draft was created by this exact solved root.
    pub(super) fn validate_draft_owner(
        &self,
        solved: &SolvedInferenceRoot,
        owner: InferenceDraftOwner,
    ) -> Result<(), SolverError> {
        self.validate_solved_capability(solved)?;
        if owner.0 == solved.owner {
            Ok(())
        } else {
            Err(SolverError::ForeignInferenceRoot)
        }
    }

    /// Validates that a nested draft remains inside its original open root.
    pub(super) fn validate_open_draft_owner(
        &self,
        active: &ActiveInferenceRoot,
        owner: InferenceDraftOwner,
    ) -> Result<(), SolverError> {
        self.validate_active_capability(active)?;
        if owner.0 == active.owner {
            Ok(())
        } else {
            Err(SolverError::ForeignInferenceRoot)
        }
    }

    /// Provides mutable access only while the matching root is open.
    fn open_world_mut(
        &mut self,
        active: &ActiveInferenceRoot,
    ) -> Result<&mut InferenceWorldState, SolverError> {
        self.validate_active_capability(active)?;
        Ok(self.active_root.as_mut().expect("validated active root"))
    }

    /// Provides read access only while the matching root is open.
    fn open_world(
        &self,
        active: &ActiveInferenceRoot,
    ) -> Result<&InferenceWorldState, SolverError> {
        self.validate_active_capability(active)?;
        Ok(self.active_root.as_ref().expect("validated active root"))
    }

    /// Clones one open root for exact transactional-inertia assertions.
    #[cfg(test)]
    pub(super) fn snapshot_open_world(
        &self,
        active: &ActiveInferenceRoot,
    ) -> Result<InferenceWorldState, SolverError> {
        self.open_world(active).cloned()
    }

    /// Provides read access during the post-solve zonking window.
    fn solved_world(
        &self,
        solved: &SolvedInferenceRoot,
    ) -> Result<&InferenceWorldState, SolverError> {
        self.validate_solved_capability(solved)?;
        Ok(self.active_root.as_ref().expect("validated solved root"))
    }

    /// Forks candidate speculation from the matching open root only.
    fn child_world(
        &self,
        active: &ActiveInferenceRoot,
    ) -> Result<world::ChildSolverWorld, SolverError> {
        Ok(self.open_world(active)?.child_world())
    }

    /// Commits candidate work only into the matching open root.
    fn commit_world(
        &mut self,
        types: &TypeStore,
        active: &ActiveInferenceRoot,
        transaction: &mut world::WorldTransaction,
    ) -> Result<(), SolverError> {
        self.open_world_mut(active)?
            .commit_world(types, transaction)
    }

    /// Enforces a checked ground relation even when no inference root is open.
    pub(crate) fn enforce_checked_type_convertibility(
        &self,
        types: &TypeStore,
        source: CheckedTypeTerm,
        destination: CheckedTypeTerm,
    ) -> Result<
        RelationEnforcement<TypeConvertibilityEvidence, relations::TypeConvertibilityObligation>,
        SolverError,
    > {
        self.validate_semantic_owner(types)?;
        relations::enforce_checked_type_convertibility(types, source, destination)
    }

    /// Reports whether semantic checking owns no live or suspended root.
    pub(super) fn is_quiescent(&self) -> bool {
        self.active_root.is_none() && self.suspended_roots.is_empty()
    }

    #[cfg(test)]
    pub(super) fn started_root_count(&self) -> usize {
        self.started_root_count
    }

    fn validate_semantic_owner(&self, types: &TypeStore) -> Result<(), SolverError> {
        if types.owns(self.semantic_owner) {
            Ok(())
        } else {
            Err(SolverError::ForeignSemanticProgram)
        }
    }

    fn validate_active_inference_type(
        &self,
        active: &ActiveInferenceRoot,
        type_term: InferenceTypeTerm,
    ) -> Result<(), SolverError> {
        self.validate_active_capability(active)?;
        if type_term.owner == active.owner {
            Ok(())
        } else {
            Err(SolverError::ForeignInferenceRoot)
        }
    }

    fn validate_active_capability(
        &self,
        capability: &ActiveInferenceRoot,
    ) -> Result<(), SolverError> {
        if capability.consumed {
            return Err(SolverError::InferenceRootCapabilityConsumed);
        }
        let Some(world) = &self.active_root else {
            return Err(SolverError::NoActiveInferenceRoot);
        };
        if world.owner != capability.owner {
            return Err(SolverError::ForeignInferenceRoot);
        }
        let Some(root) = world.root else {
            return Err(SolverError::MalformedInferenceRootState);
        };
        if root.scope != capability.scope {
            return Err(SolverError::MalformedInferenceRootCapability);
        }
        if root.phase != InferenceRootPhase::Open {
            return Err(SolverError::InferenceRootNotOpen);
        }
        Ok(())
    }

    fn validate_solved_capability(
        &self,
        capability: &SolvedInferenceRoot,
    ) -> Result<(), SolverError> {
        if capability.consumed {
            return Err(SolverError::InferenceRootCapabilityConsumed);
        }
        let Some(world) = &self.active_root else {
            return Err(SolverError::NoActiveInferenceRoot);
        };
        if world.owner != capability.owner {
            return Err(SolverError::ForeignInferenceRoot);
        }
        let Some(root) = world.root else {
            return Err(SolverError::MalformedInferenceRootState);
        };
        if root.scope != capability.scope {
            return Err(SolverError::MalformedInferenceRootCapability);
        }
        if root.phase != InferenceRootPhase::Solved {
            return Err(SolverError::InferenceRootNotSolved);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TermVisitState {
    Unvisited,
    Visiting,
    Visited,
}

/// One unresolved variable reported in explicit context order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct UnsolvedExistential {
    variable: ExistentialVariableID,
    origin: InferenceOrigin,
    reason: UnsolvedExistentialReason,
}

/// Why scope-exit solving could not produce a ground answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum UnsolvedExistentialReason {
    /// No relation supplied an endpoint from which to choose an answer.
    Unconstrained,
    /// At least one relation or comparison still lacks ground evidence.
    Indeterminate,
}

/// Structured failure at a solver ownership or scope boundary.
#[allow(
    private_interfaces,
    reason = "crate-visible solver errors retain solver-private structured context"
)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SolverError {
    ForeignSemanticProgram,
    InferenceRootNestingAuthorityRequired,
    NoActiveInferenceRoot,
    ForeignInferenceRoot,
    InferenceRootCapabilityConsumed,
    InferenceRootNotOpen,
    InferenceRootNotSolved,
    StaleInferenceRootSolveFailure,
    MalformedInferenceRootCapability,
    MalformedInferenceRootState,
    MalformedInferenceRootStack,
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
    VariableMissingFromScopeOrder {
        variable: ExistentialVariableID,
        scope: SolverScopeID,
    },
    WrongIntrinsicArity {
        intrinsic: CompileTimeIntrinsic,
        expected: usize,
        actual: usize,
    },
    CyclicSolverTerm {
        term: SolverTermID,
    },
    CyclicSolverScope {
        scope: SolverScopeID,
    },
    MalformedActiveScopeStack {
        scope: SolverScopeID,
    },
    MalformedScopeActivity {
        scope: SolverScopeID,
    },
    MalformedScopeOrder {
        scope: SolverScopeID,
    },
    MalformedExistentialOccurrence {
        variable: ExistentialVariableID,
        term: SolverTermID,
    },
    InvalidExistentialPlacement {
        variable: ExistentialVariableID,
        target: ExistentialVariableID,
    },
    ConformanceSubjectMismatch {
        variable: ExistentialVariableID,
        subject: ExistentialVariableID,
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
    ResolvedVariableViolatesConstraints {
        variable: ExistentialVariableID,
    },
    VariableAlreadyResolved {
        variable: ExistentialVariableID,
    },
    VariableHasConstraints {
        variable: ExistentialVariableID,
    },
    ConstraintRequiresTypeValuedVariable {
        variable: ExistentialVariableID,
    },
    ContradictoryBounds(BoundContradiction),
    NotTypeValued {
        term: SolverTermID,
    },
    TypeValueIndeterminate {
        term: SolverTermID,
    },
    ExpectedExistentialOccurrence {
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
    ConvertibilityNotProvenAfterSolving,
    PendingConvertibilityEvidenceMismatch,
    UnsolvedElaborationDraft,
    PoisonedTerm,
    WrongWorldTransactionParent,
    StaleWorldTransaction {
        expected_revision: u64,
        actual_revision: u64,
    },
    WorldTransactionAlreadyCommitted,
    WorldTransactionParentScopesChanged,
    ChildWorldModifiedParentScopes,
    ChildWorldModifiedParentState,
    ChildWorldHasOpenLocalScopes,
    EscapingChildVariable {
        variable: ExistentialVariableID,
    },
    PoisonedChildVariable {
        variable: ExistentialVariableID,
    },
    TypeStore(TypeStoreError),
}

impl fmt::Display for SolverError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignSemanticProgram => {
                formatter.write_str("type store belongs to another semantic program")
            }
            Self::InferenceRootNestingAuthorityRequired => formatter
                .write_str("beginning a nested inference root requires its active capability"),
            Self::NoActiveInferenceRoot => formatter.write_str("no inference root is active"),
            Self::ForeignInferenceRoot => {
                formatter.write_str("inference root capability belongs to another active root")
            }
            Self::InferenceRootCapabilityConsumed => {
                formatter.write_str("inference root capability has already been consumed")
            }
            Self::InferenceRootNotOpen => formatter.write_str("inference root is not open"),
            Self::InferenceRootNotSolved => formatter.write_str("inference root is not solved"),
            Self::StaleInferenceRootSolveFailure => {
                formatter.write_str("inference root changed after the recorded solve failure")
            }
            Self::MalformedInferenceRootCapability => {
                formatter.write_str("inference root capability does not name its root scope")
            }
            Self::MalformedInferenceRootState => {
                formatter.write_str("active inference root state is malformed")
            }
            Self::MalformedInferenceRootStack => {
                formatter.write_str("suspended inference roots have no active descendant")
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
            Self::VariableMissingFromScopeOrder { .. } => {
                formatter.write_str("existential is missing from its owning scope order")
            }
            Self::WrongIntrinsicArity { .. } => {
                formatter.write_str("solver intrinsic application has the wrong arity")
            }
            Self::CyclicSolverTerm { .. } => {
                formatter.write_str("solver term graph contains a cycle")
            }
            Self::CyclicSolverScope { .. } => {
                formatter.write_str("solver scope graph contains a cycle")
            }
            Self::MalformedActiveScopeStack { .. } => {
                formatter.write_str("active solver scopes do not form a nesting stack")
            }
            Self::MalformedScopeActivity { .. } => {
                formatter.write_str("solver scope openness does not match the active scope stack")
            }
            Self::MalformedScopeOrder { .. } => {
                formatter.write_str("solver scope order does not match variable placement")
            }
            Self::MalformedExistentialOccurrence { .. } => {
                formatter.write_str("existential declaration and occurrence term are inconsistent")
            }
            Self::InvalidExistentialPlacement { .. } => {
                formatter.write_str("existential articulation placement is inconsistent")
            }
            Self::ConformanceSubjectMismatch { .. } => formatter
                .write_str("conformance goal subject does not match its owning existential"),
            Self::OccursCheck { .. } => {
                formatter.write_str("an existential solution contains the variable itself")
            }
            Self::InvisibleVariable { .. } => formatter
                .write_str("an existential solution references a variable outside its visibility"),
            Self::SolutionTypeMismatch { .. } => {
                formatter.write_str("existential solution has the wrong solver type")
            }
            Self::ResolvedVariableViolatesConstraints { .. } => {
                formatter.write_str("resolved existential violates its retained constraints")
            }
            Self::VariableAlreadyResolved { .. } => {
                formatter.write_str("existential variable is already resolved")
            }
            Self::VariableHasConstraints { .. } => {
                formatter.write_str("explicit solution cannot bypass existential constraints")
            }
            Self::ConstraintRequiresTypeValuedVariable { .. } => {
                formatter.write_str("type relation requires a type-valued existential")
            }
            Self::ContradictoryBounds(contradiction) => contradiction.fmt(formatter),
            Self::NotTypeValued { .. } => formatter.write_str("solver term does not denote a type"),
            Self::TypeValueIndeterminate { .. } => {
                formatter.write_str("solver cannot yet determine whether the term denotes a type")
            }
            Self::ExpectedExistentialOccurrence { .. } => {
                formatter.write_str("solver term is not an existential occurrence")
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
            Self::ConvertibilityNotProvenAfterSolving => formatter
                .write_str("zonked inference endpoints do not have a convertibility witness"),
            Self::PendingConvertibilityEvidenceMismatch => formatter
                .write_str("pending convertibility evidence disagrees with its zonked endpoints"),
            Self::UnsolvedElaborationDraft => {
                formatter.write_str("an unsolved elaboration draft cannot enter durable HIR")
            }
            Self::PoisonedTerm => formatter.write_str("solver term is poisoned"),
            Self::WrongWorldTransactionParent => {
                formatter.write_str("world transaction belongs to another parent world")
            }
            Self::StaleWorldTransaction { .. } => {
                formatter.write_str("world transaction was built from an older parent revision")
            }
            Self::WorldTransactionAlreadyCommitted => {
                formatter.write_str("world transaction has already committed")
            }
            Self::WorldTransactionParentScopesChanged => {
                formatter.write_str("world transaction parent changed its active scope stack")
            }
            Self::ChildWorldModifiedParentScopes => {
                formatter.write_str("child world changed the structure of a parent-owned scope")
            }
            Self::ChildWorldModifiedParentState => {
                formatter.write_str("child world changed immutable parent-owned solver state")
            }
            Self::ChildWorldHasOpenLocalScopes => {
                formatter.write_str("child world contains an open local scope")
            }
            Self::EscapingChildVariable { .. } => {
                formatter.write_str("candidate-local existential escapes its child world")
            }
            Self::PoisonedChildVariable { .. } => formatter
                .write_str("poisoned candidate-local existential makes its child nonviable"),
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
    use lace_diagnostics::{Label, Severity};
    use lace_literate::TokenRange;
    use lace_source::SourceManager;

    use super::*;
    use crate::{
        CompileTimeIntrinsic, CompileTimeNormalizationError, CompileTimeTermStore, ConcreteValue,
        DeclContentID, DeclRef, SemanticFact, SemanticProgramID, SemanticQuery,
        SubstitutionEnvironmentID, UniverseLevel,
    };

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

    fn role_origin(role: InferenceRole) -> InferenceOrigin {
        InferenceOrigin { role, span: None }
    }

    fn diagnostic(message: &str) -> Diagnostic {
        let mut sources = SourceManager::new();
        let source = sources.add_source("root-lifecycle-test.lace", message);
        let span = sources
            .span(source, 0.into(), message.len().into())
            .expect("the diagnostic span is valid");
        Diagnostic::new(Severity::Error, message, Label::new(span, message))
    }

    #[test]
    fn candidate_type_import_rejects_a_sibling_world_overlay_term() {
        let checked = checked_program(
            "interface Tagged<T: Type, N: T> {}\n\
             implement<T: Type, N: T> Tagged<T, N> for Unit {}\n",
        );
        let [binding] = checked.declarations.implementation_bindings() else {
            panic!("the fixture should retain one generic implementation")
        };
        let binding = checked
            .declarations
            .binding(*binding)
            .expect("the generic implementation binding should remain indexed");
        let generic = checked
            .declarations
            .reference_to_content(binding.outermost_content());
        let record = checked
            .semantic_database
            .record(SemanticQuery::GenericSignature(generic))
            .expect("Tagged should retain its checked telescope");
        let SemanticFact::GenericSignature(signature) = record.fact() else {
            panic!("the generic query should retain its matching fact")
        };
        let [type_parameter, value_parameter] = signature.parameters() else {
            panic!("Tagged should retain T followed by dependent N")
        };
        let terms = CompileTimeTermStore::new();
        let normalizer = checked.compile_time_normalizer_with_terms(&terms);
        let environment = normalizer
            .environment_for(generic.substitutions())
            .expect("the generic declaration should retain its base environment");
        let mut solver = Solver::new(&checked.types);
        let mut root = solver
            .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
            .expect("the ownership test should own one root");
        let mut first = solver
            .fork_candidate_world(&checked.types, &root)
            .expect("the first sibling should fork");
        let mut second = solver
            .fork_candidate_world(&checked.types, &root)
            .expect("the second sibling should fork from the unchanged root");
        let first_term = first
            .import_type_value(&checked.types, checked.types.int32())
            .expect("Int32 should import into the first sibling");

        let imported = second.import_candidate_type_value(
            &checked.types,
            &normalizer,
            &environment,
            &[(type_parameter.declaration(), first_term)],
            value_parameter.declared_type(),
        );
        let Err(CandidateTypeImportFailure::Solver(source)) = &imported else {
            panic!("a sibling overlay term should retain its solver ownership failure")
        };
        assert!(matches!(
            source.as_ref(),
            SolverError::ForeignSolverTerm { .. }
        ));

        drop(first);
        drop(second);
        solver
            .abandon_inference_root(&mut root)
            .expect("rejected sibling imports must leave their parent unchanged");
    }

    #[test]
    fn candidate_type_import_preserves_a_foreign_semantic_owner_failure() {
        let checked = checked_program("interface Marker {}\n");
        let terms = CompileTimeTermStore::new();
        let normalizer = checked.compile_time_normalizer_with_terms(&terms);
        let environment = normalizer.empty_environment();
        let foreign_types = type_store();
        let mut solver = Solver::new(&checked.types);
        let mut root = solver
            .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
            .expect("the ownership test should own one root");
        let mut candidate = solver
            .fork_candidate_world(&checked.types, &root)
            .expect("the candidate should fork from its parent");

        let imported = candidate.import_candidate_type_value(
            &checked.types,
            &normalizer,
            &environment,
            &[],
            foreign_types.int32(),
        );
        let Err(CandidateTypeImportFailure::Normalization(source)) = &imported else {
            panic!("a foreign checked type should retain its normalization failure")
        };
        assert!(matches!(
            source.as_ref(),
            CheckedTypeNormalizationError::Normalization(
                CompileTimeNormalizationError::ForeignType { .. }
            )
        ));
        assert!(!matches!(
            &imported,
            Err(CandidateTypeImportFailure::Unsupported)
        ));

        drop(candidate);
        solver
            .abandon_inference_root(&mut root)
            .expect("a foreign checked type must leave the parent unchanged");
    }

    fn checked_program(text: &str) -> crate::CheckedProgram {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the solver fixture");
        let source_id = sources.add_source("solver-candidate-import-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let span = source
            .span(0.into(), source.text().end_position())
            .expect("the test source should form one span");
        let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
            .expect("test source should parse");

        crate::check_module(crate::KernelSyntaxInput::new(kernel.module()), &module)
            .expect("candidate-import fixture should check")
    }

    #[test]
    fn nested_roots_are_structurally_foreign_and_restore_exact_outer_state() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut outer = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .expect("the top-level root begins");
        let outer_scope = outer.scope;
        let classifier = solver
            .open_world_mut(&outer)
            .unwrap()
            .ground_type(&types, types.type_classifier())
            .unwrap();
        let outer_variable = solver
            .open_world_mut(&outer)
            .unwrap()
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let (outer_endpoint, _) = solver
            .open_world_mut(&outer)
            .unwrap()
            .ground_type_value(&types, types.int())
            .unwrap();
        solver
            .open_world_mut(&outer)
            .unwrap()
            .require_type_identity(&types, outer_variable, outer_endpoint, synthetic_origin())
            .unwrap();
        let outer_snapshot = solver.open_world(&outer).unwrap().clone();

        let mut inner = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .expect("the nested root suspends the outer root");
        let inner_snapshot = solver.open_world(&inner).unwrap().clone();
        assert!(matches!(
            solver.open_world(&outer),
            Err(SolverError::ForeignInferenceRoot)
        ));
        assert!(matches!(
            solver.begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic),
            Err(SolverError::ForeignInferenceRoot)
        ));
        assert_eq!(solver.open_world(&inner).unwrap(), &inner_snapshot);
        let inner_world = solver.open_world(&inner).unwrap();
        assert_eq!(
            inner_world.validate_term(outer_endpoint),
            Err(SolverError::ForeignSolverTerm {
                term: outer_endpoint
            })
        );
        assert_eq!(
            inner_world.validate_variable(outer_variable),
            Err(SolverError::ForeignExistential {
                variable: outer_variable
            })
        );
        assert_eq!(
            inner_world.validate_scope(outer_scope),
            Err(SolverError::ForeignSolverScope { scope: outer_scope })
        );
        let inner_child = solver.child_world(&inner).unwrap();
        assert_eq!(
            inner_child.parent_variable(outer_variable),
            Err(SolverError::ForeignExistential {
                variable: outer_variable
            })
        );

        let mut solved_inner = solver
            .solve_inference_root(&types, &mut inner)
            .expect("an empty nested root solves");
        assert!(solver
            .finish_inference_root(&mut solved_inner)
            .expect("the nested root finishes")
            .is_empty());
        assert_eq!(solver.open_world(&outer).unwrap(), &outer_snapshot);
        assert_eq!(
            solver
                .open_world(&outer)
                .unwrap()
                .existential_term(outer_variable)
                .unwrap(),
            outer_snapshot.existential_term(outer_variable).unwrap()
        );

        let mut solved_outer = solver
            .solve_inference_root(&types, &mut outer)
            .expect("restored constraints solve normally");
        solver
            .finish_inference_root(&mut solved_outer)
            .expect("the outer root finishes");
        assert!(solver.is_quiescent());
    }

    #[test]
    fn sequential_roots_use_fresh_owners_and_ground_relations_are_quiescent() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        assert!(matches!(
            solver.enforce_checked_type_convertibility(
                &types,
                types.type_classifier(),
                types.type_classifier()
            ),
            Ok(RelationEnforcement::Proven(_))
        ));
        assert!(solver.is_quiescent());

        let mut first = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let first_term = solver
            .open_world_mut(&first)
            .unwrap()
            .ground_type_value(&types, types.int())
            .unwrap()
            .0;
        let mut first_solved = solver.solve_inference_root(&types, &mut first).unwrap();
        solver.finish_inference_root(&mut first_solved).unwrap();

        let mut second = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let second_term = solver
            .open_world_mut(&second)
            .unwrap()
            .ground_type_value(&types, types.int())
            .unwrap()
            .0;
        assert_eq!(first_term.index, second_term.index);
        assert_ne!(first_term.owner, second_term.owner);
        assert_eq!(
            solver
                .open_world(&second)
                .unwrap()
                .validate_term(first_term),
            Err(SolverError::ForeignSolverTerm { term: first_term })
        );
        let mut second_solved = solver.solve_inference_root(&types, &mut second).unwrap();
        assert_eq!(
            solver
                .solved_world(&second_solved)
                .unwrap()
                .finalize_term(&types, second_term)
                .unwrap(),
            types.int().as_compile_time_term()
        );
        solver.finish_inference_root(&mut second_solved).unwrap();
    }

    #[test]
    fn whole_root_solving_and_malformed_scope_detection_are_atomic() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let classifier = solver
            .open_world_mut(&root)
            .unwrap()
            .ground_type(&types, types.type_classifier())
            .unwrap();
        let outer_variable = solver
            .open_world_mut(&root)
            .unwrap()
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let nested_scope = solver
            .open_world_mut(&root)
            .unwrap()
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let nested_variable = solver
            .open_world_mut(&root)
            .unwrap()
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let (nested_endpoint, _) = solver
            .open_world_mut(&root)
            .unwrap()
            .ground_type_value(&types, types.int())
            .unwrap();
        solver
            .open_world_mut(&root)
            .unwrap()
            .require_type_identity(&types, nested_variable, nested_endpoint, synthetic_origin())
            .unwrap();
        let before_failure = solver.open_world(&root).unwrap().clone();
        let root_scope = root.scope;
        let failure = solver
            .solve_inference_root(&types, &mut root)
            .expect_err("the outer unconstrained variable prevents root closure");
        assert!(matches!(
            failure.error(),
            SolverError::UnsolvedExistentials {
                scope,
                ..
            } if *scope == root_scope
        ));
        assert_eq!(solver.open_world(&root).unwrap(), &before_failure);
        assert!(!root.consumed);
        assert_eq!(
            solver
                .open_world(&root)
                .unwrap()
                .variable(nested_variable)
                .unwrap()
                .state,
            ExistentialState::Unsolved,
            "the solvable inner scope was closed only in the discarded clone"
        );
        assert_eq!(
            solver
                .open_world(&root)
                .unwrap()
                .variable(outer_variable)
                .unwrap()
                .state,
            ExistentialState::Unsolved
        );
        assert!(solver.open_world(&root).unwrap().scopes[nested_scope.index].open);

        solver
            .open_world_mut(&root)
            .unwrap()
            .scopes
            .push(SolverScope {
                parent: None,
                island: InferenceIsland::Synthetic,
                variables: Vec::new(),
                open: true,
            });
        let malformed = solver.open_world(&root).unwrap().clone();
        let failure = solver
            .solve_inference_root(&types, &mut root)
            .expect_err("orphan open scopes prevent root closure");
        assert!(matches!(
            failure.error(),
            SolverError::MalformedScopeActivity { .. }
        ));
        assert_eq!(solver.open_world(&root).unwrap(), &malformed);
        assert!(!root.consumed);

        *solver.open_world_mut(&root).unwrap() = before_failure;
        solver
            .abandon_inference_root(&mut root)
            .expect("abandonment discards the unsolved root");
        assert!(solver.is_quiescent());
    }

    #[test]
    fn root_diagnostics_and_candidate_effects_follow_root_lifecycle() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut outer = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let outer_diagnostic = diagnostic("outer diagnostic");
        solver
            .open_world_mut(&outer)
            .unwrap()
            .emit_diagnostic(outer_diagnostic.clone());

        let mut dropped = solver.child_world(&outer).unwrap();
        dropped.emit_diagnostic(diagnostic("dropped candidate"));
        drop(dropped);
        let mut selected = solver.child_world(&outer).unwrap();
        let selected_diagnostic = diagnostic("selected candidate");
        selected.emit_diagnostic(selected_diagnostic.clone());
        let mut transaction = selected.finish(&types).unwrap();
        solver
            .commit_world(&types, &outer, &mut transaction)
            .unwrap();

        let mut inner = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .unwrap();
        let inner_diagnostic = diagnostic("inner diagnostic");
        solver
            .open_world_mut(&inner)
            .unwrap()
            .emit_diagnostic(inner_diagnostic.clone());
        let mut inner_solved = solver.solve_inference_root(&types, &mut inner).unwrap();
        assert_eq!(
            solver.finish_inference_root(&mut inner_solved).unwrap(),
            vec![inner_diagnostic]
        );
        assert_eq!(
            solver.open_world(&outer).unwrap().diagnostics,
            vec![outer_diagnostic.clone(), selected_diagnostic.clone()]
        );

        let outer_snapshot = solver.open_world(&outer).unwrap().clone();
        let mut abandoned = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .unwrap();
        let abandoned_world = solver.open_world_mut(&abandoned).unwrap();
        abandoned_world.emit_diagnostic(diagnostic("abandoned diagnostic"));
        abandoned_world
            .ground_type_value(&types, types.int())
            .unwrap();
        abandoned_world
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        solver.abandon_inference_root(&mut abandoned).unwrap();
        assert_eq!(solver.open_world(&outer).unwrap(), &outer_snapshot);

        let mut outer_solved = solver.solve_inference_root(&types, &mut outer).unwrap();
        assert_eq!(
            solver.finish_inference_root(&mut outer_solved).unwrap(),
            vec![outer_diagnostic, selected_diagnostic]
        );
    }

    #[test]
    fn candidate_facade_keeps_rejection_inert_and_commits_one_selected_delta() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .expect("the enclosing inference island begins");

        let mut rejected = solver
            .fork_candidate_world(&types, &root)
            .expect("the rejected declaration receives its own world");
        rejected.emit_diagnostic(diagnostic("rejected candidate"));
        drop(rejected);

        let mut selected = solver
            .fork_candidate_world(&types, &root)
            .expect("the selected declaration starts from the unchanged root");
        let CandidateTypeConvertibility::Proven(witness) = selected
            .prepare_checked_type_convertibility(&types, types.int32(), types.int32())
            .expect("ground candidate convertibility is classifiable")
        else {
            panic!("identity should make the selected candidate applicable");
        };
        assert_eq!(witness.source_type(), types.int32());
        assert_eq!(witness.destination_type(), types.int32());
        let selected_diagnostic = diagnostic("selected candidate");
        selected.emit_diagnostic(selected_diagnostic.clone());
        let CandidateInferenceClosure::Viable(mut transaction) = selected
            .finish(&types)
            .expect("the candidate scope closes structurally")
        else {
            panic!("a ground applicable candidate should be viable");
        };

        solver
            .commit_candidate_world(&types, &root, &mut transaction)
            .expect("the selected candidate commits to its exact parent");
        let mut solved = solver
            .solve_inference_root(&types, &mut root)
            .expect("the root remains solvable after selection");
        assert_eq!(
            solver
                .finish_inference_root(&mut solved)
                .expect("the selected root finishes"),
            vec![selected_diagnostic]
        );
    }

    #[test]
    fn nested_candidate_effects_commit_only_with_their_outer_candidate() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .expect("the enclosing inference island begins");

        let rejected = solver
            .fork_candidate_world(&types, &root)
            .expect("the rejected outer candidate receives its own world");
        let mut rejected = GroundCandidateInferenceWorld::open(rejected);
        let mut rejected_nested = rejected
            .fork_nested_candidate_world(&types)
            .expect("the nested call forks beneath its outer candidate");
        rejected_nested.emit_diagnostic(diagnostic("rejected nested candidate"));
        let CandidateInferenceClosure::Viable(mut rejected_nested) =
            rejected_nested.finish(&types).unwrap()
        else {
            panic!("the nested diagnostic should form a viable child transaction");
        };
        rejected
            .commit_nested_candidate_world(&types, &mut rejected_nested)
            .expect("nested effects compose into the rejected outer world");
        drop(rejected);

        let selected = solver
            .fork_candidate_world(&types, &root)
            .expect("the selected outer candidate starts from the unchanged root");
        let mut selected = GroundCandidateInferenceWorld::open(selected);
        let mut selected_nested = selected
            .fork_nested_candidate_world(&types)
            .expect("the selected nested call receives its own world");
        let selected_diagnostic = diagnostic("selected nested candidate");
        selected_nested.emit_diagnostic(selected_diagnostic.clone());
        let CandidateInferenceClosure::Viable(mut selected_nested) =
            selected_nested.finish(&types).unwrap()
        else {
            panic!("the selected nested candidate should close successfully");
        };
        selected
            .commit_nested_candidate_world(&types, &mut selected_nested)
            .expect("the selected inner delta composes into the outer candidate");
        let CandidateInferenceClosure::Viable(mut selected) = selected.finish(&types).unwrap()
        else {
            panic!("the composite outer candidate should remain viable");
        };
        solver
            .commit_candidate_world(&types, &root, &mut selected)
            .expect("only the selected composite tree commits to the statement root");

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        assert_eq!(
            solver.finish_inference_root(&mut solved).unwrap(),
            vec![selected_diagnostic],
            "dropping an outer candidate must discard every nested diagnostic",
        );
    }

    #[test]
    fn candidate_type_parameter_solves_from_argument_or_expected_result_convertibility() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();

        for argument_supplies_lower_bound in [true, false] {
            let mut candidate = solver.fork_candidate_world(&types, &root).unwrap();
            let classifier = candidate
                .import_checked_type(&types, types.type_classifier())
                .unwrap();
            let question = candidate
                .introduce_existential(
                    classifier,
                    SolutionPreference::Least,
                    InferenceOrigin::candidate(None),
                )
                .unwrap();
            let int32 = candidate.import_type_value(&types, types.int32()).unwrap();
            let (source, destination) = if argument_supplies_lower_bound {
                (int32, question)
            } else {
                (question, int32)
            };

            assert!(matches!(
                candidate
                    .enforce_type_convertibility(
                        &types,
                        source,
                        destination,
                        InferenceOrigin::candidate(None),
                    )
                    .unwrap(),
                CandidateConstraintOutcome::Accepted
            ));
            let CandidateLocalInferenceClosure::Solved {
                world,
                inferred_arguments,
            } = candidate.solve_local_scope(&types, &[question]).unwrap()
            else {
                panic!("one ground directional endpoint should solve T");
            };
            assert_eq!(
                inferred_arguments.as_ref(),
                [types.int32().as_compile_time_term()]
            );

            // The flexible pass retained no ranking evidence. Once T is
            // ground, the ordinary classifier produces the durable identity
            // witness that a selected call may retain.
            let ground = GroundCandidateInferenceWorld::solved(world);
            let CandidateTypeConvertibility::Proven(witness) = ground
                .prepare_checked_type_convertibility(&types, types.int32(), types.int32())
                .unwrap()
            else {
                panic!("zonked endpoints should classify by identity");
            };
            assert!(matches!(witness, TypeConvertibilityWitness::Identity(_)));
            let CandidateInferenceClosure::Viable(_) = ground.finish(&types).unwrap() else {
                panic!("the validated ground candidate should remain viable");
            };
        }

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn candidate_value_parameter_solves_only_from_term_identity_evidence() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let mut candidate = solver.fork_candidate_world(&types, &root).unwrap();
        let int32_type = candidate
            .import_checked_type(&types, types.int32())
            .unwrap();
        let question = candidate
            .introduce_existential(
                int32_type,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .unwrap();
        let four =
            CompileTimeTerm::Concrete(ConcreteValue::signed_integer_32(types.int32().type_id(), 4));
        let four = candidate
            .import_compile_time_term(&types, four, types.int32())
            .unwrap();

        assert!(matches!(
            candidate
                .enforce_term_identity(&types, question, four, InferenceOrigin::candidate(None))
                .unwrap(),
            CandidateConstraintOutcome::Accepted
        ));
        let CandidateLocalInferenceClosure::Solved {
            inferred_arguments, ..
        } = candidate.solve_local_scope(&types, &[question]).unwrap()
        else {
            panic!("exact compile-time evidence should solve N");
        };
        let [CompileTimeTerm::Concrete(value)] = inferred_arguments.as_ref() else {
            panic!("N should zonk to one concrete integer");
        };
        assert_eq!(
            value.as_signed_integer(),
            Some((types.int32().type_id(), 32, 4))
        );

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn unsolved_candidate_locals_are_structured_and_never_mutate_the_parent() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let parent_before = solver.open_world(&root).unwrap().clone();
        let mut candidate = solver.fork_candidate_world(&types, &root).unwrap();
        let classifier = candidate
            .import_checked_type(&types, types.type_classifier())
            .unwrap();
        let question = candidate
            .introduce_existential(
                classifier,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .unwrap();

        let CandidateLocalInferenceClosure::Unsolved { argument_indexes } =
            candidate.solve_local_scope(&types, &[question]).unwrap()
        else {
            panic!("an unconstrained telescope parameter should be reported as unsolved");
        };
        assert_eq!(argument_indexes.as_ref(), [0]);
        assert_eq!(solver.open_world(&root).unwrap(), &parent_before);

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn candidate_requested_terms_reject_sibling_world_handles() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let mut first = solver.fork_candidate_world(&types, &root).unwrap();
        let mut sibling = solver.fork_candidate_world(&types, &root).unwrap();
        let first_classifier = first
            .import_checked_type(&types, types.type_classifier())
            .unwrap();
        let sibling_classifier = sibling
            .import_checked_type(&types, types.type_classifier())
            .unwrap();
        let _first_question = first
            .introduce_existential(
                first_classifier,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .unwrap();
        let sibling_question = sibling
            .introduce_existential(
                sibling_classifier,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .unwrap();

        assert!(matches!(
            first.solve_local_scope(&types, &[sibling_question]),
            Err(SolverError::ForeignSolverTerm { .. })
        ));
        assert!(matches!(
            sibling.solve_local_scope(&types, &[sibling_question]),
            Ok(CandidateLocalInferenceClosure::Unsolved { .. })
        ));

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn candidate_finish_refutes_a_contradictory_inherited_patch() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let root_world = solver.open_world_mut(&root).unwrap();
        let universe_two = root_world
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .unwrap();
        let outer = root_world
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let outer_term = root_world.existential_term(outer).unwrap();
        let (universe_one, _) = root_world
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .unwrap();
        root_world
            .require_true_subtype_lower_bound(&types, outer, universe_one, synthetic_origin())
            .unwrap();
        let parent_before = solver.open_world(&root).unwrap().clone();

        let mut candidate = solver.fork_candidate_world(&types, &root).unwrap();
        let child_outer = candidate
            .import_parent_term(InferenceTerm(outer_term))
            .unwrap()
            .0;
        let (type_term, _) = candidate
            .child
            .ground_type_value(&types, types.type_classifier())
            .unwrap();
        assert!(matches!(
            candidate
                .child
                .enforce_true_subtyping(
                    &types,
                    child_outer,
                    type_term,
                    InferenceOrigin::candidate(None),
                )
                .unwrap(),
            RelationEnforcement::Deferred(_)
        ));

        assert!(matches!(
            candidate.solve_local_scope(&types, &[]).unwrap(),
            CandidateLocalInferenceClosure::Refuted
        ));
        assert_eq!(solver.open_world(&root).unwrap(), &parent_before);

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn selected_candidate_commit_exports_no_local_solver_identity() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let parent_before = solver.open_world(&root).unwrap().clone();
        let mut candidate = solver.fork_candidate_world(&types, &root).unwrap();
        let classifier = candidate
            .import_checked_type(&types, types.type_classifier())
            .unwrap();
        let question = candidate
            .introduce_existential(
                classifier,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .unwrap();
        let int32 = candidate.import_type_value(&types, types.int32()).unwrap();
        candidate
            .enforce_type_convertibility(&types, int32, question, InferenceOrigin::candidate(None))
            .unwrap();
        let CandidateLocalInferenceClosure::Solved { world, .. } =
            candidate.solve_local_scope(&types, &[question]).unwrap()
        else {
            panic!("the candidate should solve before commit");
        };
        let CandidateInferenceClosure::Viable(mut transaction) =
            GroundCandidateInferenceWorld::solved(world)
                .finish(&types)
                .unwrap()
        else {
            panic!("the solved candidate should carry a transaction");
        };

        solver
            .commit_candidate_world(&types, &root, &mut transaction)
            .unwrap();
        assert_eq!(
            solver.open_world(&root).unwrap(),
            &parent_before,
            "candidate-local terms and variables must disappear from an empty delta"
        );

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn candidate_transactions_are_confined_to_their_root_owner() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut outer = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let child = solver.child_world(&outer).unwrap();
        let mut restorable = child.finish(&types).unwrap();
        let abandoned_child = solver.child_world(&outer).unwrap();
        let mut permanently_foreign = abandoned_child.finish(&types).unwrap();

        let mut inner = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .unwrap();
        let inner_snapshot = solver.open_world(&inner).unwrap().clone();
        assert_eq!(
            solver.commit_world(&types, &inner, &mut restorable),
            Err(SolverError::WrongWorldTransactionParent)
        );
        assert_eq!(solver.open_world(&inner).unwrap(), &inner_snapshot);
        let mut inner_solved = solver.solve_inference_root(&types, &mut inner).unwrap();
        solver.finish_inference_root(&mut inner_solved).unwrap();
        solver
            .commit_world(&types, &outer, &mut restorable)
            .expect("exact restoration revives an outer transaction");

        solver.abandon_inference_root(&mut outer).unwrap();
        let mut next = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        assert_eq!(
            solver.commit_world(&types, &next, &mut permanently_foreign),
            Err(SolverError::WrongWorldTransactionParent)
        );
        solver.abandon_inference_root(&mut next).unwrap();
    }

    #[test]
    fn articulation_cannot_cross_a_suspended_root_boundary() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut outer = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let classifier = solver
            .open_world_mut(&outer)
            .unwrap()
            .ground_type(&types, types.type_classifier())
            .unwrap();
        let target = solver
            .open_world_mut(&outer)
            .unwrap()
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let (endpoint, _) = solver
            .open_world_mut(&outer)
            .unwrap()
            .ground_type_value(&types, types.int())
            .unwrap();
        solver
            .open_world_mut(&outer)
            .unwrap()
            .require_type_identity(&types, target, endpoint, synthetic_origin())
            .unwrap();

        let mut inner = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .unwrap();
        let before = solver.open_world(&inner).unwrap().clone();
        assert_eq!(
            solver
                .open_world_mut(&inner)
                .unwrap()
                .introduce_articulation_before(
                    target,
                    classifier,
                    SolutionPreference::Least,
                    synthetic_origin()
                ),
            Err(SolverError::ForeignExistential { variable: target })
        );
        assert_eq!(solver.open_world(&inner).unwrap(), &before);
        solver.abandon_inference_root(&mut inner).unwrap();

        let mut child = solver.child_world(&outer).unwrap();
        let child_target = child.parent_variable(target).unwrap();
        let child_endpoint = child.parent_term(endpoint).unwrap();
        let articulation = child
            .introduce_articulation_before(
                child_target,
                classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .unwrap();
        child
            .require_type_identity(&types, articulation, child_endpoint, synthetic_origin())
            .unwrap();
        let mut transaction = child.finish(&types).unwrap();
        solver
            .commit_world(&types, &outer, &mut transaction)
            .unwrap();
        let mut solved = solver.solve_inference_root(&types, &mut outer).unwrap();
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn capabilities_enforce_phase_wrong_owner_and_single_use_atomically() {
        let types = type_store();
        let mut first_solver = Solver::new(&types);
        let mut second_solver = Solver::new(&types);
        let mut first = first_solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let mut second = second_solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let second_snapshot = second_solver.open_world(&second).unwrap().clone();
        let mut prematurely_solved = SolvedInferenceRoot {
            owner: second.owner,
            scope: second.scope,
            consumed: false,
        };
        assert_eq!(
            second_solver.finish_inference_root(&mut prematurely_solved),
            Err(SolverError::InferenceRootNotSolved)
        );
        assert_eq!(second_solver.open_world(&second).unwrap(), &second_snapshot);
        assert_eq!(
            second_solver.abandon_inference_root(&mut first),
            Err(SolverError::ForeignInferenceRoot)
        );
        assert_eq!(second_solver.open_world(&second).unwrap(), &second_snapshot);

        let mut forged = ActiveInferenceRoot {
            owner: second.owner,
            scope: SolverScopeID {
                owner: second.owner,
                index: second.scope.index + 1,
            },
            consumed: false,
        };
        assert_eq!(
            second_solver.abandon_inference_root(&mut forged),
            Err(SolverError::MalformedInferenceRootCapability)
        );
        assert_eq!(second_solver.open_world(&second).unwrap(), &second_snapshot);

        first_solver.abandon_inference_root(&mut first).unwrap();
        assert_eq!(
            first_solver.abandon_inference_root(&mut first),
            Err(SolverError::InferenceRootCapabilityConsumed)
        );

        let mut solved = second_solver
            .solve_inference_root(&types, &mut second)
            .unwrap();
        let repeated = second_solver
            .solve_inference_root(&types, &mut second)
            .expect_err("a consumed open capability cannot solve twice");
        assert!(matches!(
            repeated.error(),
            SolverError::InferenceRootCapabilityConsumed
        ));
        let solved_snapshot = second_solver.solved_world(&solved).unwrap().clone();
        let open_phase_forgery = ActiveInferenceRoot {
            owner: solved.owner,
            scope: solved.scope,
            consumed: false,
        };
        assert!(matches!(
            second_solver.child_world(&open_phase_forgery),
            Err(SolverError::InferenceRootNotOpen)
        ));
        assert!(matches!(
            second_solver.open_world_mut(&open_phase_forgery),
            Err(SolverError::InferenceRootNotOpen)
        ));
        assert_eq!(
            second_solver.solved_world(&solved).unwrap(),
            &solved_snapshot
        );
        assert!(second_solver
            .finish_inference_root(&mut solved)
            .unwrap()
            .is_empty());
        assert_eq!(
            second_solver.finish_inference_root(&mut solved),
            Err(SolverError::InferenceRootCapabilityConsumed)
        );
    }

    #[test]
    fn opaque_inference_values_cannot_cross_root_boundaries() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut outer = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let outer_classifier = solver
            .import_checked_type(&types, &outer, types.type_classifier())
            .unwrap();
        let outer_owner = solver.draft_owner(&outer).unwrap();
        let outer_int = solver
            .import_type_value(&types, &outer, types.int())
            .unwrap();
        let outer_int_type = solver.project_type(&types, &outer, outer_int).unwrap();

        let mut inner = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .unwrap();
        let inner_snapshot = solver.open_world(&inner).unwrap().clone();
        assert_eq!(
            solver.introduce_existential(
                &inner,
                outer_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            ),
            Err(SolverError::ForeignInferenceRoot)
        );
        assert_eq!(
            solver.validate_open_draft_owner(&inner, outer_owner),
            Err(SolverError::ForeignInferenceRoot)
        );
        assert_eq!(
            solver.zonk_type(
                &types,
                &SolvedInferenceRoot {
                    owner: inner.owner,
                    scope: inner.scope,
                    consumed: false,
                },
                outer_int_type,
            ),
            Err(SolverError::ForeignInferenceRoot)
        );
        assert_eq!(solver.open_world(&inner).unwrap(), &inner_snapshot);

        let mut solved_inner = solver.solve_inference_root(&types, &mut inner).unwrap();
        solver.finish_inference_root(&mut solved_inner).unwrap();
        let mut solved_outer = solver.solve_inference_root(&types, &mut outer).unwrap();
        solver.finish_inference_root(&mut solved_outer).unwrap();

        let mut next = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let next_snapshot = solver.open_world(&next).unwrap().clone();
        assert_eq!(
            solver.introduce_existential(
                &next,
                outer_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            ),
            Err(SolverError::ForeignInferenceRoot)
        );
        assert_eq!(solver.open_world(&next).unwrap(), &next_snapshot);
        solver.abandon_inference_root(&mut next).unwrap();
    }

    #[test]
    fn zonking_requires_the_matching_solved_root_and_reifies_deferred_evidence() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let classifier = solver
            .import_checked_type(&types, &root, types.type_classifier())
            .unwrap();
        let question = solver
            .introduce_existential(
                &root,
                classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .unwrap();
        let question_as_type = solver.project_type(&types, &root, question).unwrap();
        let int = solver
            .import_type_value(&types, &root, types.int())
            .unwrap();
        let pending = match solver
            .enforce_type_convertibility(&types, &root, question, int, synthetic_origin())
            .unwrap()
        {
            InferenceTypeConvertibility::Deferred(pending) => pending,
            other => panic!("a flexible source should defer convertibility, got {other:?}"),
        };
        solver
            .open_world_mut(&root)
            .unwrap()
            .enforce_type_identity(&types, question.0, int.0, synthetic_origin())
            .unwrap();

        let forged_open_phase = SolvedInferenceRoot {
            owner: root.owner,
            scope: root.scope,
            consumed: false,
        };
        assert_eq!(
            solver.zonk_term(&types, &forged_open_phase, question),
            Err(SolverError::InferenceRootNotSolved)
        );

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        assert_eq!(
            solver.zonk_term(&types, &solved, question).unwrap(),
            types.int().as_compile_time_term()
        );
        assert_eq!(
            solver.zonk_type(&types, &solved, question_as_type).unwrap(),
            types.int()
        );
        let witness = solver
            .zonk_type_convertibility(&types, &solved, &pending)
            .unwrap();
        assert_eq!(witness.source_type(), types.int());
        assert_eq!(witness.destination_type(), types.int());

        solver.finish_inference_root(&mut solved).unwrap();
        assert_eq!(
            solver.zonk_term(&types, &solved, question),
            Err(SolverError::InferenceRootCapabilityConsumed)
        );
    }

    #[test]
    fn reflexive_pending_evidence_zonks_only_after_its_question_is_solved() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut root = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let classifier = solver
            .import_checked_type(&types, &root, types.type_classifier())
            .unwrap();
        let question = solver
            .introduce_existential(
                &root,
                classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .unwrap();
        let reflexive = match solver
            .enforce_type_convertibility(&types, &root, question, question, synthetic_origin())
            .unwrap()
        {
            InferenceTypeConvertibility::Proven(pending) => pending,
            other => panic!("the same flexible term should be reflexive, got {other:?}"),
        };
        let int = solver
            .import_type_value(&types, &root, types.int())
            .unwrap();
        assert!(matches!(
            solver
                .enforce_type_convertibility(&types, &root, question, int, synthetic_origin())
                .unwrap(),
            InferenceTypeConvertibility::Deferred(_)
        ));
        solver
            .open_world_mut(&root)
            .unwrap()
            .enforce_type_identity(&types, question.0, int.0, synthetic_origin())
            .unwrap();

        let mut solved = solver.solve_inference_root(&types, &mut root).unwrap();
        let witness = solver
            .zonk_type_convertibility(&types, &solved, &reflexive)
            .unwrap();
        assert_eq!(witness.source_type(), types.int());
        assert_eq!(witness.destination_type(), types.int());
        solver.finish_inference_root(&mut solved).unwrap();
    }

    #[test]
    fn failed_root_closure_is_revision_bound_and_restores_the_exact_parent() {
        let types = type_store();
        let mut solver = Solver::new(&types);
        let mut outer = solver
            .begin_inference_root(&types, None, InferenceRootBoundary::Synthetic)
            .unwrap();
        let outer_snapshot = solver.open_world(&outer).unwrap().clone();
        let mut inner = solver
            .begin_inference_root(&types, Some(&outer), InferenceRootBoundary::Synthetic)
            .unwrap();
        let classifier = solver
            .import_checked_type(&types, &inner, types.type_classifier())
            .unwrap();
        solver
            .introduce_existential(
                &inner,
                classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .unwrap();
        let first_diagnostic = diagnostic("before failed solve");
        solver
            .emit_diagnostic(&inner, first_diagnostic.clone())
            .unwrap();
        let stale_failure = solver
            .solve_inference_root(&types, &mut inner)
            .expect_err("the unconstrained question cannot cross the root boundary");

        let second_diagnostic = diagnostic("after failed solve");
        solver
            .emit_diagnostic(&inner, second_diagnostic.clone())
            .unwrap();
        let before_stale_close = solver.open_world(&inner).unwrap().clone();
        assert_eq!(
            solver.close_failed_inference_root(&mut inner, stale_failure),
            Err(SolverError::StaleInferenceRootSolveFailure)
        );
        assert_eq!(solver.open_world(&inner).unwrap(), &before_stale_close);
        assert!(!inner.consumed);

        let current_failure = solver
            .solve_inference_root(&types, &mut inner)
            .expect_err("the same question remains unconstrained");
        let failed = solver
            .close_failed_inference_root(&mut inner, current_failure)
            .unwrap();
        let (diagnostics, reason) = failed.into_parts();
        assert_eq!(diagnostics, vec![first_diagnostic, second_diagnostic]);
        assert!(matches!(
            reason,
            InferenceRootClosureReason::Unsolved { ref origins }
                if origins.as_ref() == [synthetic_origin()]
        ));
        assert_eq!(solver.open_world(&outer).unwrap(), &outer_snapshot);

        let mut solved_outer = solver.solve_inference_root(&types, &mut outer).unwrap();
        solver.finish_inference_root(&mut solved_outer).unwrap();
        assert!(solver.is_quiescent());
    }

    #[test]
    fn typed_existentials_distinguish_type_and_value_terms() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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
        solver
            .close_scope(&types, scope)
            .expect("poison is resolved state");
    }

    #[test]
    fn dependent_declared_type_can_name_a_leftward_type_existential() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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
            .close_scope(&types, scope)
            .expect("all variables are resolved");
    }

    #[test]
    fn articulation_uses_context_order_and_accepts_a_dependent_telescope() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("the inference island opens");
        let classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let target = solver
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .expect("the target is well formed");
        let later = solver
            .introduce_existential(classifier, SolutionPreference::Least, synthetic_origin())
            .expect("the later variable is well formed");

        let first = solver
            .introduce_articulation_before(
                target,
                classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("U : Type is inserted before the target");
        let first_type = solver
            .project_type_term(&types, solver.existential_term(first).unwrap())
            .expect("U is type-valued");
        let second = solver
            .introduce_articulation_before(
                target,
                first_type,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("V : U observes the preceding articulation variable");

        assert!(first.index > later.index);
        assert!(second.index > first.index);
        assert_eq!(
            solver.scopes[scope.index].variables,
            vec![first, second, target, later]
        );
        assert_eq!(
            solver.variable(second).unwrap().declared_type,
            SolverTypeTerm::Existential(first)
        );

        let later_type = solver
            .project_type_term(&types, solver.existential_term(later).unwrap())
            .expect("the later variable is type-valued");
        let baseline_revision = solver.revision();
        let baseline_terms = solver.terms.len();
        let baseline_variables = solver.variables.len();
        let baseline_order = solver.scopes[scope.index].variables.clone();
        assert_eq!(
            solver.introduce_articulation_before(
                target,
                later_type,
                SolutionPreference::Least,
                synthetic_origin(),
            ),
            Err(SolverError::InvisibleDeclaredTypeVariable {
                scope,
                referenced: later,
            })
        );
        assert_eq!(solver.revision(), baseline_revision);
        assert_eq!(solver.terms.len(), baseline_terms);
        assert_eq!(solver.variables.len(), baseline_variables);
        assert_eq!(solver.scopes[scope.index].variables, baseline_order);

        let Err(SolverError::UnsolvedExistentials { unresolved, .. }) =
            solver.close_scope(&types, scope)
        else {
            panic!("scope exit reports unresolved variables in logical context order");
        };
        assert_eq!(
            unresolved
                .iter()
                .map(|entry| entry.variable)
                .collect::<Vec<_>>(),
            vec![first, second, target, later]
        );

        for variable in [first, second, target, later] {
            solver.poison(variable).unwrap();
        }
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn solver_intrinsic_application_is_typed_and_checks_arity_atomically() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let int32_type = solver.ground_type(&types, types.int32()).unwrap();
        let operand = solver
            .introduce_existential(int32_type, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let operand_term = solver.existential_term(operand).unwrap();
        let one = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .unwrap();
        let sum = solver
            .intrinsic_application(
                CompileTimeIntrinsic::IntegerAdd,
                [operand_term, one],
                int32_type,
            )
            .expect("integer addition has two owned operands");

        assert_eq!(solver.checked_type(sum).unwrap(), int32_type);
        assert!(matches!(
            &solver.term(sum).unwrap().kind,
            SolverTermKind::Compound(SolverCompoundTerm::IntrinsicApplication {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                arguments,
            }) if arguments.as_ref() == [operand_term, one]
        ));

        let baseline_revision = solver.revision();
        let baseline_terms = solver.terms.len();
        assert_eq!(
            solver.intrinsic_application(
                CompileTimeIntrinsic::IntegerAdd,
                [operand_term],
                int32_type,
            ),
            Err(SolverError::WrongIntrinsicArity {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                expected: 2,
                actual: 1,
            })
        );
        assert_eq!(solver.revision(), baseline_revision);
        assert_eq!(solver.terms.len(), baseline_terms);

        let mut foreign = InferenceWorldState::new(&types);
        let foreign_scope = foreign
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let foreign_operand = foreign
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(2)),
                types.int32(),
            )
            .unwrap();
        assert!(matches!(
            solver.intrinsic_application(
                CompileTimeIntrinsic::IntegerAdd,
                [operand_term, foreign_operand],
                int32_type,
            ),
            Err(SolverError::ForeignSolverTerm { .. })
        ));
        assert_eq!(solver.revision(), baseline_revision);
        assert_eq!(solver.terms.len(), baseline_terms);
        foreign.close_scope(&types, foreign_scope).unwrap();

        solver.poison(operand).unwrap();
        solver.close_scope(&types, scope).unwrap();
    }

    #[test]
    fn explicit_solutions_enforce_occurs_type_and_left_visibility() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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
            .close_scope(&types, scope)
            .expect("both variables are solved");
    }

    #[test]
    fn nested_scopes_enforce_ancestor_only_visibility() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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
            solver.close_scope(&types, outer),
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

        solver.close_scope(&types, inner).expect("inner is solved");
        let (int_term, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        solver
            .solve(&types, outer_variable, int_term)
            .expect("outer can solve independently");
        solver.close_scope(&types, outer).expect("outer is solved");
    }

    #[test]
    fn foreign_solver_and_program_owners_are_rejected_atomically() {
        let local_types = type_store();
        let foreign_types = type_store();
        let mut local = InferenceWorldState::new(&local_types);
        let mut foreign = InferenceWorldState::new(&local_types);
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
            local.close_scope(&local_types, foreign_scope),
            Err(SolverError::ForeignSolverScope { .. })
        ));

        local.poison(local_variable).expect("local is unresolved");
        local
            .close_scope(&local_types, local_scope)
            .expect("local scope closes");
        foreign
            .poison(foreign_variable)
            .expect("foreign is unresolved");
        foreign
            .close_scope(&local_types, foreign_scope)
            .expect("foreign scope closes");
    }

    #[test]
    fn ground_import_validates_term_owner_type_and_solver_type_atomically() {
        let local_types = type_store();
        let foreign_types = type_store();
        let mut solver = InferenceWorldState::new(&local_types);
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
        solver
            .close_scope(&local_types, scope)
            .expect("the empty scope closes");
    }

    #[test]
    fn ground_value_equality_solves_at_scope_exit() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let int32_type = solver
            .ground_type(&types, types.int32())
            .expect("Int32 is owned");
        let variable = solver
            .introduce_existential(int32_type, SolutionPreference::Least, synthetic_origin())
            .expect("N : Int32 is well formed");
        let value = CompileTimeTerm::Concrete(types.int32_value(4));
        let endpoint = solver
            .ground_term(&types, value, types.int32())
            .expect("4 : Int32 is owned");

        solver
            .require_value_equality(&types, variable, endpoint, synthetic_origin())
            .expect("the exact value bound is visible");
        assert_eq!(
            solver.solve(&types, variable, endpoint),
            Err(SolverError::VariableHasConstraints { variable })
        );
        assert_eq!(
            solver.variable(variable).expect("N is owned").state,
            ExistentialState::Unsolved
        );
        solver
            .close_scope(&types, scope)
            .expect("the exact endpoint solves N");

        assert_eq!(
            solver
                .finalize_term(
                    &types,
                    solver
                        .existential_term(variable)
                        .expect("N has an occurrence term")
                )
                .expect("N is ground after scope exit"),
            value
        );
    }

    #[test]
    fn ground_type_identity_solves_at_scope_exit() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T : Type is well formed");
        let (int32_term, _) = solver
            .ground_type_value(&types, types.int32())
            .expect("Int32 is a type value");

        solver
            .require_type_identity(&types, variable, int32_term, synthetic_origin())
            .expect("the type identity is well formed");
        solver
            .close_scope(&types, scope)
            .expect("the exact type endpoint solves T");

        assert_eq!(
            solver
                .finalize_type_term(&types, SolverTypeTerm::Existential(variable))
                .expect("T finalizes as a durable type"),
            types.int32()
        );
    }

    #[test]
    fn compatible_mixed_exact_constraints_prefer_value_equality_in_either_order() {
        let types = type_store();
        let value_origin = role_origin(InferenceRole::Declaration);
        let identity_origin = role_origin(InferenceRole::Statement);
        for identity_first in [true, false] {
            let mut solver = InferenceWorldState::new(&types);
            let scope = solver
                .open_scope(&types, InferenceIsland::Synthetic)
                .expect("scope opens");
            let type_classifier = solver
                .ground_type(&types, types.type_classifier())
                .expect("Type is owned");
            let variable = solver
                .introduce_existential(
                    type_classifier,
                    SolutionPreference::Least,
                    synthetic_origin(),
                )
                .expect("X : Type is well formed");
            let (value_endpoint, _) = solver
                .ground_type_value(&types, types.int())
                .expect("the equality endpoint is Int");
            let (identity_endpoint, _) = solver
                .ground_type_value(&types, types.int())
                .expect("the identity endpoint is also Int");

            if identity_first {
                solver
                    .require_type_identity(&types, variable, identity_endpoint, identity_origin)
                    .expect("the type identity records first");
                solver
                    .require_value_equality(&types, variable, value_endpoint, value_origin)
                    .expect("the value equality records second");
            } else {
                solver
                    .require_value_equality(&types, variable, value_endpoint, value_origin)
                    .expect("the value equality records first");
                solver
                    .require_type_identity(&types, variable, identity_endpoint, identity_origin)
                    .expect("the type identity records second");
            }
            let bounds = &solver.variable(variable).expect("X is owned").bounds;
            assert_eq!(bounds.value_equalities[0].origin, value_origin);
            assert_eq!(bounds.type_identities[0].origin, identity_origin);

            solver
                .close_scope(&types, scope)
                .expect("compatible mixed exact constraints solve X");
            assert_eq!(
                solver.variable(variable).expect("X is owned").state,
                ExistentialState::Solved(value_endpoint),
                "value equality supplies the more specific representative"
            );
        }
    }

    #[test]
    fn incompatible_mixed_exact_constraints_retain_origins_in_either_order() {
        let types = type_store();
        let value_origin = role_origin(InferenceRole::Declaration);
        let identity_origin = role_origin(InferenceRole::Statement);
        for identity_first in [true, false] {
            let mut solver = InferenceWorldState::new(&types);
            let scope = solver
                .open_scope(&types, InferenceIsland::Synthetic)
                .expect("scope opens");
            let type_classifier = solver
                .ground_type(&types, types.type_classifier())
                .expect("Type is owned");
            let variable = solver
                .introduce_existential(
                    type_classifier,
                    SolutionPreference::Least,
                    synthetic_origin(),
                )
                .expect("X : Type is well formed");
            let (value_endpoint, _) = solver
                .ground_type_value(&types, types.int())
                .expect("the equality endpoint is Int");
            let (identity_endpoint, _) = solver
                .ground_type_value(&types, types.int32())
                .expect("the identity endpoint is Int32");

            if identity_first {
                solver
                    .require_type_identity(&types, variable, identity_endpoint, identity_origin)
                    .expect("the type identity records first");
                solver
                    .require_value_equality(&types, variable, value_endpoint, value_origin)
                    .expect("the value equality records second");
            } else {
                solver
                    .require_value_equality(&types, variable, value_endpoint, value_origin)
                    .expect("the value equality records first");
                solver
                    .require_type_identity(&types, variable, identity_endpoint, identity_origin)
                    .expect("the type identity records second");
            }

            let Err(SolverError::ContradictoryBounds(contradiction)) =
                solver.close_scope(&types, scope)
            else {
                panic!("Int value equality and Int32 identity must conflict");
            };
            assert_eq!(
                contradiction.kind,
                solving::BoundContradictionKind::ConflictingExactConstraints
            );
            assert_eq!(
                (contradiction.first.relation, contradiction.first.origin),
                (solving::ConstraintRelation::ValueEquality, value_origin)
            );
            assert_eq!(
                (contradiction.second.relation, contradiction.second.origin),
                (solving::ConstraintRelation::TypeIdentity, identity_origin)
            );
            assert_eq!(
                solver.variable(variable).expect("X is owned").state,
                ExistentialState::Unsolved
            );
            assert!(solver.scopes[scope.index].open);
        }
    }

    #[test]
    fn conflicting_exact_constraints_are_atomic_and_retain_origins() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let int32_type = solver
            .ground_type(&types, types.int32())
            .expect("Int32 is owned");
        let variable = solver
            .introduce_existential(int32_type, SolutionPreference::Least, synthetic_origin())
            .expect("N : Int32 is well formed");
        let first = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .expect("1 is owned");
        let second = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(2)),
                types.int32(),
            )
            .expect("2 is owned");
        let first_origin = role_origin(InferenceRole::Declaration);
        let second_origin = role_origin(InferenceRole::Statement);
        solver
            .require_value_equality(&types, variable, first, first_origin)
            .expect("the first exact bound records");
        solver
            .require_value_equality(&types, variable, second, second_origin)
            .expect("the second exact bound records");

        let Err(SolverError::ContradictoryBounds(contradiction)) =
            solver.close_scope(&types, scope)
        else {
            panic!("different exact ground values must contradict");
        };
        assert_eq!(
            contradiction.kind,
            solving::BoundContradictionKind::ConflictingExactConstraints
        );
        assert_eq!(
            (contradiction.first.relation, contradiction.first.origin),
            (solving::ConstraintRelation::ValueEquality, first_origin)
        );
        assert_eq!(
            (contradiction.second.relation, contradiction.second.origin),
            (solving::ConstraintRelation::ValueEquality, second_origin)
        );
        assert_eq!(
            solver.variable(variable).expect("N is owned").state,
            ExistentialState::Unsolved
        );
        assert!(solver.scopes[scope.index].open);
    }

    #[test]
    fn indeterminate_exact_constraint_does_not_hide_ground_conflict() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let int32_type = solver
            .ground_type(&types, types.int32())
            .expect("Int32 is owned");
        let variable = solver
            .introduce_existential(int32_type, SolutionPreference::Least, synthetic_origin())
            .expect("N : Int32 is well formed");
        let first = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .expect("1 is owned");
        let second = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(2)),
                types.int32(),
            )
            .expect("2 is owned");
        let compound = solver
            .application(first, [first], int32_type)
            .expect("the solver compound is well formed");

        solver
            .require_value_equality(&types, variable, first, synthetic_origin())
            .expect("the first ground exact records");
        solver
            .require_value_equality(&types, variable, compound, synthetic_origin())
            .expect("the intervening symbolic exact records");
        solver
            .require_value_equality(&types, variable, second, synthetic_origin())
            .expect("the conflicting ground exact records");

        assert!(matches!(
            solver.close_scope(&types, scope),
            Err(SolverError::ContradictoryBounds(
                solving::BoundContradiction {
                    kind: solving::BoundContradictionKind::ConflictingExactConstraints,
                    ..
                }
            ))
        ));
        assert_eq!(
            solver.variable(variable).expect("N is owned").state,
            ExistentialState::Unsolved
        );
    }

    #[test]
    fn symbolic_exact_endpoint_does_not_hide_concrete_conflict_in_either_order() {
        let program = SemanticProgramID::fresh();
        let parameter = DeclRef::new(
            DeclContentID::new(program, 0),
            SubstitutionEnvironmentID::new(program, 0),
        );
        let mut types = TypeStore::new(program);
        types
            .rigid_parameter_type(parameter, "T")
            .expect("T is registered as a rigid type parameter");

        for symbolic_first in [true, false] {
            let mut solver = InferenceWorldState::new(&types);
            let scope = solver
                .open_scope(&types, InferenceIsland::Synthetic)
                .expect("scope opens");
            let type_classifier = solver
                .ground_type(&types, types.type_classifier())
                .expect("Type is owned");
            let variable = solver
                .introduce_existential(
                    type_classifier,
                    SolutionPreference::Least,
                    synthetic_origin(),
                )
                .expect("X : Type is well formed");
            let symbolic = solver
                .ground_term(
                    &types,
                    CompileTimeTerm::RigidParameter(parameter),
                    types.type_classifier(),
                )
                .expect("T is an owned type value");
            let (int, _) = solver
                .ground_type_value(&types, types.int())
                .expect("Int is a type value");
            let (int32, _) = solver
                .ground_type_value(&types, types.int32())
                .expect("Int32 is a type value");
            let endpoints = if symbolic_first {
                [symbolic, int, int32]
            } else {
                [int, symbolic, int32]
            };
            for endpoint in endpoints {
                solver
                    .require_value_equality(&types, variable, endpoint, synthetic_origin())
                    .expect("the exact endpoint records");
            }

            assert!(matches!(
                solver.close_scope(&types, scope),
                Err(SolverError::ContradictoryBounds(
                    solving::BoundContradiction {
                        kind: solving::BoundContradictionKind::ConflictingExactConstraints,
                        ..
                    }
                ))
            ));
            assert_eq!(
                solver.variable(variable).expect("X is owned").state,
                ExistentialState::Unsolved
            );
        }
    }

    #[test]
    fn compound_exact_equality_waits_for_normalization() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let int32_type = solver
            .ground_type(&types, types.int32())
            .expect("Int32 is owned");
        let variable = solver
            .introduce_existential(int32_type, SolutionPreference::Least, synthetic_origin())
            .expect("N : Int32 is well formed");
        let callee = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(0)),
                types.int32(),
            )
            .expect("the placeholder callee is owned");
        let argument = solver
            .ground_term(
                &types,
                CompileTimeTerm::Concrete(types.int32_value(1)),
                types.int32(),
            )
            .expect("the argument is owned");
        let compound = solver
            .application(callee, [argument], int32_type)
            .expect("the solver compound is well formed");
        solver
            .require_value_equality(&types, variable, compound, synthetic_origin())
            .expect("the symbolic exact bound records");

        let Err(SolverError::UnsolvedExistentials { unresolved, .. }) =
            solver.close_scope(&types, scope)
        else {
            panic!("an unreified compound must not be guessed or compared as unequal");
        };
        assert_eq!(
            unresolved,
            vec![UnsolvedExistential {
                variable,
                origin: synthetic_origin(),
                reason: UnsolvedExistentialReason::Indeterminate,
            }]
        );
        assert_eq!(
            solver.variable(variable).expect("N is owned").state,
            ExistentialState::Unsolved
        );

        solver.poison(variable).expect("N remains unresolved");
        solver
            .close_scope(&types, scope)
            .expect("recovery can close the retained scope");
    }

    #[test]
    fn exact_answer_refuted_by_ground_bound_is_contradictory() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let variable = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("X is well formed");
        let (universe_one_term, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .expect("Universe(1) is a type value");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let exact_origin = role_origin(InferenceRole::Declaration);
        let upper_origin = role_origin(InferenceRole::Statement);
        solver
            .require_type_identity(&types, variable, universe_one_term, exact_origin)
            .expect("the exact answer records");
        solver
            .require_true_subtype_upper_bound(&types, variable, type_term, upper_origin)
            .expect("the incompatible upper bound records");

        let Err(SolverError::ContradictoryBounds(contradiction)) =
            solver.close_scope(&types, scope)
        else {
            panic!("the exact Universe(1) answer cannot satisfy X <: Type");
        };
        assert_eq!(
            contradiction.kind,
            solving::BoundContradictionKind::ExactConstraintRefuted
        );
        assert_eq!(
            (contradiction.first.relation, contradiction.first.origin),
            (solving::ConstraintRelation::TypeIdentity, exact_origin)
        );
        assert_eq!(
            (
                contradiction.second.relation,
                contradiction.second.direction,
                contradiction.second.origin,
            ),
            (
                solving::ConstraintRelation::TrueSubtyping,
                solving::ConstraintDirection::Upper,
                upper_origin,
            )
        );
        assert_eq!(
            solver.variable(variable).expect("X is owned").state,
            ExistentialState::Unsolved
        );
    }

    #[test]
    fn universe_bounds_select_least_and_greatest_admissible_endpoints() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let least = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("the least type variable is well formed");
        let greatest = solver
            .introduce_existential(
                universe_two,
                SolutionPreference::Greatest,
                synthetic_origin(),
            )
            .expect("the greatest type variable is well formed");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let universe_one_type = types.universe(UniverseLevel::new(1));
        let (universe_one_term, _) = solver
            .ground_type_value(&types, universe_one_type)
            .expect("Universe(1) is a type value");

        for variable in [least, greatest] {
            solver
                .require_true_subtype_lower_bound(&types, variable, type_term, synthetic_origin())
                .expect("Type is a lower endpoint");
            solver
                .require_true_subtype_upper_bound(
                    &types,
                    variable,
                    universe_one_term,
                    synthetic_origin(),
                )
                .expect("Universe(1) is an upper endpoint");
        }

        solver
            .close_scope(&types, scope)
            .expect("both preferences have a unique extremal endpoint");
        assert_eq!(
            solver
                .finalize_type_term(&types, SolverTypeTerm::Existential(least))
                .expect("least is ground"),
            types.type_classifier()
        );
        assert_eq!(
            solver
                .finalize_type_term(&types, SolverTypeTerm::Existential(greatest))
                .expect("greatest is ground"),
            universe_one_type
        );
    }

    #[test]
    fn preference_falls_back_to_the_only_available_opposite_polarity_endpoint() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let least = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("least is well formed");
        let greatest = solver
            .introduce_existential(
                universe_two,
                SolutionPreference::Greatest,
                synthetic_origin(),
            )
            .expect("greatest is well formed");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let (universe_one_term, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .expect("Universe(1) is a type value");

        solver
            .require_true_subtype_upper_bound(&types, least, universe_one_term, synthetic_origin())
            .expect("the upper bound records");
        solver
            .require_true_subtype_lower_bound(&types, greatest, type_term, synthetic_origin())
            .expect("the lower bound records");

        solver
            .close_scope(&types, scope)
            .expect("one available endpoint solves despite opposite preference");
        assert_eq!(
            solver
                .finalize_type_term(&types, SolverTypeTerm::Existential(least))
                .unwrap(),
            types.universe(UniverseLevel::new(1))
        );
        assert_eq!(
            solver
                .finalize_type_term(&types, SolverTypeTerm::Existential(greatest))
                .unwrap(),
            types.type_classifier()
        );
    }

    #[test]
    fn fallback_does_not_hide_existing_indeterminate_preferred_evidence() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .unwrap();
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .unwrap();
        let type_classifier = solver.ground_type(&types, types.type_classifier()).unwrap();
        let unknown_lower = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .unwrap();
        let target = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .unwrap();
        let unknown_lower_term = solver.existential_term(unknown_lower).unwrap();
        let (fallback_upper, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .unwrap();
        solver
            .require_true_subtype_lower_bound(
                &types,
                target,
                unknown_lower_term,
                synthetic_origin(),
            )
            .unwrap();
        solver
            .require_true_subtype_upper_bound(&types, target, fallback_upper, synthetic_origin())
            .unwrap();

        let Err(SolverError::UnsolvedExistentials { unresolved, .. }) =
            solver.close_scope(&types, scope)
        else {
            panic!("an existing indeterminate lower bound must block upper fallback");
        };
        assert!(unresolved.iter().any(|entry| {
            entry.variable == target && entry.reason == UnsolvedExistentialReason::Indeterminate
        }));
    }

    #[test]
    fn crossed_true_subtype_bounds_are_contradictory() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let variable = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("X is well formed");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let (universe_one_term, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .expect("Universe(1) is a type value");
        let lower_origin = role_origin(InferenceRole::Candidate);
        let upper_origin = role_origin(InferenceRole::Statement);
        solver
            .require_true_subtype_lower_bound(&types, variable, universe_one_term, lower_origin)
            .expect("the lower bound records");
        solver
            .require_true_subtype_upper_bound(&types, variable, type_term, upper_origin)
            .expect("the upper bound records");
        solver
            .require_conformance(&types, variable, type_term, synthetic_origin())
            .expect("an unsupported conformance request may coexist with ground bounds");

        let Err(SolverError::ContradictoryBounds(contradiction)) =
            solver.close_scope(&types, scope)
        else {
            panic!("an indeterminate conformance request must not hide crossed ground bounds");
        };
        assert_eq!(
            contradiction.kind,
            solving::BoundContradictionKind::CrossedTrueSubtypeBounds
        );
        assert_eq!(contradiction.first.origin, lower_origin);
        assert_eq!(contradiction.second.origin, upper_origin);
        assert_eq!(
            solver.variable(variable).expect("X is owned").state,
            ExistentialState::Unsolved
        );
    }

    #[test]
    fn poisoned_directional_endpoint_dominates_indeterminate_in_either_order() {
        let types = type_store();
        for poison_first in [true, false] {
            let mut solver = InferenceWorldState::new(&types);
            let scope = solver
                .open_scope(&types, InferenceIsland::Synthetic)
                .expect("scope opens");
            let type_classifier = solver
                .ground_type(&types, types.type_classifier())
                .expect("Type is owned");
            let variable = solver
                .introduce_existential(
                    type_classifier,
                    SolutionPreference::Least,
                    synthetic_origin(),
                )
                .expect("X : Type is well formed");
            let (type_term, _) = solver
                .ground_type_value(&types, types.type_classifier())
                .expect("Type is a type value");
            let symbolic = solver
                .application(type_term, [type_term], type_classifier)
                .expect("the symbolic type endpoint is well formed");
            let poisoned = solver
                .poisoned_term(type_classifier)
                .expect("the poisoned type endpoint is well formed");
            let endpoints = if poison_first {
                [poisoned, symbolic]
            } else {
                [symbolic, poisoned]
            };
            for endpoint in endpoints {
                solver
                    .require_true_subtype_lower_bound(
                        &types,
                        variable,
                        endpoint,
                        synthetic_origin(),
                    )
                    .expect("the lower endpoint records");
            }

            solver
                .close_scope(&types, scope)
                .expect("poison dominates an indeterminate candidate pool");
            assert_eq!(
                solver.variable(variable).expect("X is owned").state,
                ExistentialState::Poisoned
            );
        }
    }

    #[test]
    fn poisoned_crossed_bound_dominates_refutation_in_either_order() {
        let types = type_store();
        for poison_first in [true, false] {
            let mut solver = InferenceWorldState::new(&types);
            let scope = solver
                .open_scope(&types, InferenceIsland::Synthetic)
                .expect("scope opens");
            let universe_three = solver
                .ground_type(&types, types.universe(UniverseLevel::new(3)))
                .expect("Universe(3) is owned");
            let variable = solver
                .introduce_existential(
                    universe_three,
                    SolutionPreference::Least,
                    synthetic_origin(),
                )
                .expect("X : Universe(3) is well formed");
            let (universe_one, _) = solver
                .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
                .expect("Universe(1) is a type value");
            let (type_term, _) = solver
                .ground_type_value(&types, types.type_classifier())
                .expect("Type is a type value");
            let poisoned = solver
                .poisoned_term(universe_three)
                .expect("the poisoned type endpoint is well formed");
            let lower_endpoints = if poison_first {
                [poisoned, universe_one]
            } else {
                [universe_one, poisoned]
            };
            for endpoint in lower_endpoints {
                solver
                    .require_true_subtype_lower_bound(
                        &types,
                        variable,
                        endpoint,
                        synthetic_origin(),
                    )
                    .expect("the lower endpoint records");
            }
            solver
                .require_true_subtype_upper_bound(&types, variable, type_term, synthetic_origin())
                .expect("the refuting upper endpoint records");

            solver
                .close_scope(&types, scope)
                .expect("poison dominates a crossed ground refutation");
            assert_eq!(
                solver.variable(variable).expect("X is owned").state,
                ExistentialState::Poisoned
            );
        }
    }

    #[test]
    fn poisoned_noncandidate_constraints_recover_without_a_preferred_endpoint() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let least = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("the least variable is well formed");
        let greatest = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Greatest,
                synthetic_origin(),
            )
            .expect("the greatest variable is well formed");
        let conformance = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("the conformance variable is well formed");
        let poisoned = solver
            .poisoned_term(type_classifier)
            .expect("the poisoned endpoint is well formed");

        solver
            .require_true_subtype_upper_bound(&types, least, poisoned, synthetic_origin())
            .expect("a least variable may have only a nonpreferred upper endpoint");
        solver
            .require_convertible_lower_bound(&types, greatest, poisoned, synthetic_origin())
            .expect("a greatest variable may have only a nonpreferred lower endpoint");
        solver
            .require_conformance(&types, conformance, poisoned, synthetic_origin())
            .expect("the poisoned interface term records in a conformance request");

        solver
            .close_scope(&types, scope)
            .expect("all noncandidate poison propagates as recovery");
        for variable in [least, greatest, conformance] {
            assert_eq!(
                solver
                    .variable(variable)
                    .expect("the variable is owned")
                    .state,
                ExistentialState::Poisoned
            );
        }
    }

    #[test]
    fn cross_lane_poison_suppresses_crossed_subtype_refutation() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_three = solver
            .ground_type(&types, types.universe(UniverseLevel::new(3)))
            .expect("Universe(3) is owned");
        let variable = solver
            .introduce_existential(
                universe_three,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("X : Universe(3) is well formed");
        let (universe_one, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .expect("Universe(1) is a type value");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let poisoned = solver
            .poisoned_term(universe_three)
            .expect("the poisoned conversion endpoint is well formed");
        solver
            .require_true_subtype_lower_bound(&types, variable, universe_one, synthetic_origin())
            .expect("the refuting lower endpoint records");
        solver
            .require_true_subtype_upper_bound(&types, variable, type_term, synthetic_origin())
            .expect("the refuting upper endpoint records");
        solver
            .require_convertible_upper_bound(&types, variable, poisoned, synthetic_origin())
            .expect("the poisoned conversion endpoint records in another lane");

        solver
            .close_scope(&types, scope)
            .expect("cross-lane poison suppresses a crossed-bound diagnostic");
        assert_eq!(
            solver.variable(variable).expect("X is owned").state,
            ExistentialState::Poisoned
        );
    }

    #[test]
    fn cross_lane_poison_suppresses_conflicting_exacts() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("X : Type is well formed");
        let (int, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        let (int32, _) = solver
            .ground_type_value(&types, types.int32())
            .expect("Int32 is a type value");
        let poisoned_interface_term = solver
            .poisoned_term(type_classifier)
            .expect("the poisoned interface term is well formed");
        solver
            .require_type_identity(&types, variable, int, synthetic_origin())
            .expect("the first exact records");
        solver
            .require_type_identity(&types, variable, int32, synthetic_origin())
            .expect("the conflicting exact records");
        solver
            .require_conformance(
                &types,
                variable,
                poisoned_interface_term,
                synthetic_origin(),
            )
            .expect("the poisoned conformance request records in another lane");

        solver
            .close_scope(&types, scope)
            .expect("cross-lane poison suppresses an exact-conflict diagnostic");
        assert_eq!(
            solver.variable(variable).expect("X is owned").state,
            ExistentialState::Poisoned
        );
    }

    #[test]
    fn poisoned_classifier_recovers_with_or_without_conflicting_exacts() {
        let types = type_store();
        for add_conflict in [false, true] {
            let mut solver = InferenceWorldState::new(&types);
            let scope = solver
                .open_scope(&types, InferenceIsland::Synthetic)
                .expect("scope opens");
            let variable = solver
                .introduce_existential(
                    SolverTypeTerm::Poisoned,
                    SolutionPreference::Least,
                    synthetic_origin(),
                )
                .expect("a recovery classifier is a valid solver type");

            if add_conflict {
                let first = solver
                    .ground_term(
                        &types,
                        CompileTimeTerm::Concrete(types.int32_value(1)),
                        types.int32(),
                    )
                    .expect("1 : Int32 is owned");
                let second = solver
                    .ground_term(
                        &types,
                        CompileTimeTerm::Concrete(types.int32_value(2)),
                        types.int32(),
                    )
                    .expect("2 : Int32 is owned");
                solver
                    .require_value_equality(&types, variable, first, synthetic_origin())
                    .expect("the first exact records");
                solver
                    .require_value_equality(&types, variable, second, synthetic_origin())
                    .expect("the conflicting exact records");
            }

            solver
                .close_scope(&types, scope)
                .expect("classifier poison suppresses inference diagnostics");
            assert_eq!(
                solver.variable(variable).expect("X is owned").state,
                ExistentialState::Poisoned
            );
        }
    }

    #[test]
    fn conformance_and_direct_convertibility_gaps_remain_indeterminate() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let conformance = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T is well formed");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let conversion = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("X is well formed");
        // Interface terms are not reified in the solver kernel yet. This
        // owned, visible term is only a placeholder for testing lane
        // retention; conformance insertion must not project it as a type.
        let (interface_placeholder, _) = solver
            .ground_type_value(&types, types.int())
            .expect("the placeholder term is owned and visible");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let (universe_one_term, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .expect("Universe(1) is a type value");

        solver
            .require_conformance(
                &types,
                conformance,
                interface_placeholder,
                role_origin(InferenceRole::Declaration),
            )
            .expect("the request records without assigning the interface term a type category");
        solver
            .require_convertible_lower_bound(
                &types,
                conversion,
                universe_one_term,
                role_origin(InferenceRole::Candidate),
            )
            .expect("the conversion lower bound records");
        solver
            .require_convertible_upper_bound(
                &types,
                conversion,
                type_term,
                role_origin(InferenceRole::Statement),
            )
            .expect("the conversion upper bound records");

        let Err(SolverError::UnsolvedExistentials { unresolved, .. }) =
            solver.close_scope(&types, scope)
        else {
            panic!("unsupported conformance and a direct conversion gap are indeterminate");
        };
        assert_eq!(
            unresolved
                .iter()
                .map(|entry| (entry.variable, entry.reason))
                .collect::<Vec<_>>(),
            vec![
                (conformance, UnsolvedExistentialReason::Indeterminate),
                (conversion, UnsolvedExistentialReason::Indeterminate),
            ]
        );
    }

    #[test]
    fn prospective_earlier_solutions_zonk_dependent_later_constraints() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let type_variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T is well formed");
        let dependent_type = solver
            .project_type_term(
                &types,
                solver
                    .existential_term(type_variable)
                    .expect("T has an occurrence term"),
            )
            .expect("T is type-valued");
        let value_variable = solver
            .introduce_existential(
                dependent_type,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("V : T is well formed");
        let (int32_type_term, _) = solver
            .ground_type_value(&types, types.int32())
            .expect("Int32 is a type value");
        let value = CompileTimeTerm::Concrete(types.int32_value(17));
        let value_term = solver
            .ground_term(&types, value, types.int32())
            .expect("17 : Int32 is owned");
        solver
            .require_type_identity(&types, type_variable, int32_type_term, synthetic_origin())
            .expect("T = Int32 records");
        solver
            .require_value_equality(&types, value_variable, value_term, synthetic_origin())
            .expect("V = 17 records before T is solved");

        solver
            .close_scope(&types, scope)
            .expect("the scratch T answer types the later V answer");
        assert_eq!(
            solver
                .finalize_term(
                    &types,
                    solver
                        .existential_term(value_variable)
                        .expect("V has an occurrence term")
                )
                .expect("V is ground"),
            value
        );
    }

    #[test]
    fn prospective_poisoned_classifier_recovers_a_dependent_variable() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let earlier = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T : Type is well formed");
        let dependent_type = solver
            .project_type_term(
                &types,
                solver
                    .existential_term(earlier)
                    .expect("T has an occurrence term"),
            )
            .expect("T is a valid dependent classifier");
        let later = solver
            .introduce_existential(
                dependent_type,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("V : T is well formed");
        let poisoned = solver
            .poisoned_term(type_classifier)
            .expect("the poisoned type endpoint is well formed");
        solver
            .require_type_identity(&types, earlier, poisoned, synthetic_origin())
            .expect("the earlier variable records recovery knowledge");

        solver
            .close_scope(&types, scope)
            .expect("the prospective T poison recovers unconstrained V");
        for variable in [earlier, later] {
            assert_eq!(
                solver
                    .variable(variable)
                    .expect("the variable is owned")
                    .state,
                ExistentialState::Poisoned
            );
        }
    }

    #[test]
    fn prospective_answer_supplies_a_later_candidates_checked_type() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_three = solver
            .ground_type(&types, types.universe(UniverseLevel::new(3)))
            .expect("Universe(3) is owned");
        let earlier = solver
            .introduce_existential(
                universe_three,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("X : Universe(3) is well formed");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let later = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("Y : Universe(2) is well formed");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");

        solver
            .require_true_subtype_lower_bound(&types, earlier, type_term, synthetic_origin())
            .expect("Type supplies the least answer for X");
        solver
            .require_value_equality(
                &types,
                later,
                solver
                    .existential_term(earlier)
                    .expect("X has an occurrence term"),
                synthetic_origin(),
            )
            .expect("Y may equal the visible earlier variable");

        solver
            .close_scope(&types, scope)
            .expect("Y uses the checked type of X's prospective Type answer");
        assert_eq!(
            solver
                .finalize_type_term(&types, SolverTypeTerm::Existential(later))
                .expect("Y finalizes as the Type value"),
            types.type_classifier()
        );
    }

    #[test]
    fn failed_scope_plan_never_commits_earlier_solutions() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let first = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T is well formed");
        let universe_two = solver
            .ground_type(&types, types.universe(UniverseLevel::new(2)))
            .expect("Universe(2) is owned");
        let second = solver
            .introduce_existential(universe_two, SolutionPreference::Least, synthetic_origin())
            .expect("X is well formed");
        let (int_term, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        let (type_term, _) = solver
            .ground_type_value(&types, types.type_classifier())
            .expect("Type is a type value");
        let (universe_one_term, _) = solver
            .ground_type_value(&types, types.universe(UniverseLevel::new(1)))
            .expect("Universe(1) is a type value");
        solver
            .require_type_identity(&types, first, int_term, synthetic_origin())
            .expect("T = Int records");
        solver
            .require_true_subtype_lower_bound(&types, second, universe_one_term, synthetic_origin())
            .expect("the lower bound records");
        solver
            .require_true_subtype_upper_bound(&types, second, type_term, synthetic_origin())
            .expect("the upper bound records");

        assert!(matches!(
            solver.close_scope(&types, scope),
            Err(SolverError::ContradictoryBounds(_))
        ));
        assert_eq!(
            solver.variable(first).expect("T is owned").state,
            ExistentialState::Unsolved
        );
        assert_eq!(
            solver.variable(second).expect("X is owned").state,
            ExistentialState::Unsolved
        );
    }

    #[test]
    fn relation_lanes_remain_distinct_and_reject_non_type_variables() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let type_classifier = solver
            .ground_type(&types, types.type_classifier())
            .expect("Type is owned");
        let type_variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("T is well formed");
        let int32_classifier = solver
            .ground_type(&types, types.int32())
            .expect("Int32 is owned");
        let value_variable = solver
            .introduce_existential(
                int32_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("N is well formed");
        let (int_term, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");
        let origin = synthetic_origin();

        solver
            .require_value_equality(&types, type_variable, int_term, origin)
            .expect("value equality records");
        solver
            .require_type_identity(&types, type_variable, int_term, origin)
            .expect("type identity records");
        solver
            .require_true_subtype_lower_bound(&types, type_variable, int_term, origin)
            .expect("true-subtype lower records");
        solver
            .require_true_subtype_upper_bound(&types, type_variable, int_term, origin)
            .expect("true-subtype upper records");
        solver
            .require_convertible_lower_bound(&types, type_variable, int_term, origin)
            .expect("convertibility lower records");
        solver
            .require_convertible_upper_bound(&types, type_variable, int_term, origin)
            .expect("convertibility upper records");
        solver
            .require_conformance(&types, type_variable, int_term, origin)
            .expect("the conformance request records");

        let bounds = &solver.variable(type_variable).expect("T is owned").bounds;
        assert_eq!(
            (
                bounds.value_equalities.len(),
                bounds.type_identities.len(),
                bounds.true_subtyping.lower.len(),
                bounds.true_subtyping.upper.len(),
                bounds.convertibility.lower.len(),
                bounds.convertibility.upper.len(),
                bounds.conformances.len(),
            ),
            (1, 1, 1, 1, 1, 1, 1)
        );
        assert_eq!(
            solver.require_type_identity(&types, value_variable, int_term, origin),
            Err(SolverError::ConstraintRequiresTypeValuedVariable {
                variable: value_variable
            })
        );
        assert!(solver
            .variable(value_variable)
            .expect("N is owned")
            .bounds
            .type_identities
            .is_empty());

        let mut foreign = InferenceWorldState::new(&types);
        let (foreign_int_term, _) = foreign
            .ground_type_value(&types, types.int())
            .expect("the foreign solver can own the same semantic type");
        assert!(matches!(
            solver.require_value_equality(&types, type_variable, foreign_int_term, origin),
            Err(SolverError::ForeignSolverTerm { .. })
        ));

        let later_type_variable = solver
            .introduce_existential(
                type_classifier,
                SolutionPreference::Least,
                synthetic_origin(),
            )
            .expect("a later type variable is well formed");
        let later_type_term = solver
            .existential_term(later_type_variable)
            .expect("the later variable has an occurrence term");
        assert_eq!(
            solver.require_type_identity(&types, type_variable, later_type_term, origin),
            Err(SolverError::InvisibleVariable {
                variable: type_variable,
                referenced: later_type_variable,
            })
        );
        let bounds = &solver.variable(type_variable).expect("T is owned").bounds;
        assert_eq!(
            (
                bounds.value_equalities.len(),
                bounds.type_identities.len(),
                bounds.true_subtyping.lower.len(),
                bounds.true_subtyping.upper.len(),
                bounds.convertibility.lower.len(),
                bounds.convertibility.upper.len(),
                bounds.conformances.len(),
            ),
            (1, 1, 1, 1, 1, 1, 1),
            "failed pre-mutation validation must append to no relation lane"
        );

        solver.poison(type_variable).expect("T remains unresolved");
        solver.poison(value_variable).expect("N remains unresolved");
        solver
            .poison(later_type_variable)
            .expect("the inspection-only later variable remains unresolved");
        solver
            .close_scope(&types, scope)
            .expect("explicit poison closes the inspection scope");
    }

    #[test]
    fn universe_zero_does_not_admit_a_type_relation_lane() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
        let scope = solver
            .open_scope(&types, InferenceIsland::Synthetic)
            .expect("scope opens");
        let universe_zero = solver
            .ground_type(&types, types.universe(UniverseLevel::new(0)))
            .expect("Universe(0) is owned");
        let variable = solver
            .introduce_existential(universe_zero, SolutionPreference::Least, synthetic_origin())
            .expect("N : Universe(0) is well formed");
        let (int_term, _) = solver
            .ground_type_value(&types, types.int())
            .expect("Int is a type value");

        assert_eq!(
            solver.require_type_identity(&types, variable, int_term, synthetic_origin()),
            Err(SolverError::ConstraintRequiresTypeValuedVariable { variable })
        );
        assert!(solver
            .variable(variable)
            .expect("N is owned")
            .bounds
            .is_empty());

        solver.poison(variable).expect("N remains unresolved");
        solver
            .close_scope(&types, scope)
            .expect("recovery closes the inspection scope");
    }

    #[test]
    fn scope_close_reports_unresolved_variables_in_context_order() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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

        let Err(SolverError::UnsolvedExistentials { unresolved, .. }) =
            solver.close_scope(&types, scope)
        else {
            panic!("the unsolved statement must fail its inference boundary");
        };
        assert_eq!(
            unresolved,
            vec![
                UnsolvedExistential {
                    variable: first,
                    origin: first_origin,
                    reason: UnsolvedExistentialReason::Unconstrained,
                },
                UnsolvedExistential {
                    variable: second,
                    origin: synthetic_origin(),
                    reason: UnsolvedExistentialReason::Unconstrained,
                },
            ]
        );
        assert!(solver.scopes[scope.index].open);

        solver.poison(first).expect("first remains unresolved");
        solver.poison(second).expect("second remains unresolved");
        solver
            .close_scope(&types, scope)
            .expect("the repaired scope closes");
    }

    #[test]
    fn ground_finalization_rejects_nested_solver_identity() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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
        solver.close_scope(&types, scope).expect("the scope closes");
    }

    #[test]
    fn solution_preference_and_origin_are_preserved() {
        let types = type_store();
        let mut solver = InferenceWorldState::new(&types);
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
        solver.close_scope(&types, scope).expect("the scope closes");
    }
}
