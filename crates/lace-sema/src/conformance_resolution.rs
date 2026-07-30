//! Resolves visible conformance templates into explicit witness evidence.

// # Use-Site Conformance Selection
//
// Protocol checking establishes reusable declaration knowledge: a `ConformanceTemplate` says what proposition an implementation can prove and which declarations satisfy its requirements.
// That fact is intentionally not a witness.
// A witness exists only after a particular use site has gathered the templates visible there, proved one template applicable in an isolated solver world, and selected it without an unresolved competitor.
//
// This module owns that second operation.
// Resolution is not ordinary name lookup: unnamed implementations live in a
// dedicated inventory. A use site sees the roots of its owner-selected provider
// module closure plus nested lexical overlays within that owner; providers do
// not shadow one another, and lexical ancestry never crosses module ownership.
// It is not a semantic query either: visibility belongs to a use site, while
// overload candidates may carry a prepared answer until a larger speculative
// choice has won.
//
// The representations below therefore separate two relations that share a
// matcher but have different lifetimes. Ground preparation uses a private,
// ephemeral solver and returns only a solver-free witness recipe. That recipe
// may travel inside an overload candidate and acquire durable declaration and
// witness identity only after selection. Flexible constraint provision works
// against a caller-owned inference root and may return a transaction tied to
// that exact root, but never claims to have produced durable evidence. Its
// arguments must first be zonked and ground resolution repeated before a
// witness can exist.

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;

use crate::solver::{
    ActiveInferenceRoot, CandidateConstraintOutcome, CandidateInferenceClosure,
    CandidateInferenceTerm, CandidateInferenceTransaction, CandidateInferenceWorld,
    CandidateLocalInferenceClosure, CandidateTermTypeValidation, CandidateTypeImportFailure,
    GroundCandidateInferenceWorld, InferenceOrigin, InferenceRootBoundary, InferenceTerm,
    SolutionPreference, Solver, SolverError,
};
use crate::specialization::{
    prepare_generic_specialization_with_signature, GenericSpecializationError,
    PreparedGenericSpecialization, SpecializationContext,
};
use crate::{
    CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm, CompileTimeNormalizationError,
    CompileTimeNormalizer, CompileTimeTerm, CompileTimeTermStore, ConcreteValue,
    ConformanceTemplate, ConformanceTemplateMapping, ConformanceWitnessID, DeclContentID,
    DeclContentKind, DeclRef, GenericParameterSignature, GenericSignature, ImplementationKind,
    ImplementationSignature, ModuleProviderClosureStore, NeutralCompileTimeTerm,
    ProtocolConstructorID, ProtocolPropositionID, ProviderVisibilityContext,
    RequirementImplementation, RequirementImplementationProvenance, ScopeID, SemanticChecker,
    SemanticFact, SemanticQuery, SpecializationArgument,
};

/// One fully normalized protocol application that does not yet have durable identity.
///
/// The constructor and full internal argument tuple—including the leading
/// conformance subject—are sufficient for exact candidate matching. Keeping
/// this value distinct from [`ProtocolPropositionID`] lets an overload
/// candidate ask whether evidence exists without publishing a proposition or
/// its declaration-specialization frame into either append-only arena.
pub(crate) struct StructuralProtocolProposition {
    constructor: ProtocolConstructorID,
    arguments: Box<[CompileTimeNormalForm]>,
}

impl StructuralProtocolProposition {
    /// Forms one structural request for canonical arguments in constructor order.
    ///
    /// The consuming preparation operation validates ownership, arity, and
    /// telescope typing before the value can participate in candidate search.
    pub(crate) fn new(
        constructor: ProtocolConstructorID,
        arguments: impl Into<Box<[CompileTimeNormalForm]>>,
    ) -> Self {
        Self {
            constructor,
            arguments: arguments.into(),
        }
    }

    pub(crate) fn constructor(&self) -> ProtocolConstructorID {
        self.constructor
    }
}

/// The complete language-level answer to one ground conformance request.
///
/// Poison and insufficient compiler capability are deliberately absent.
/// They are failures to compute a trustworthy answer, not evidence that a program's constraint is unsatisfied or ambiguous.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConformanceResolution {
    /// No visible template is applicable to the requested proposition.
    Unsatisfied,
    /// Exactly one applicable template supplied this canonical witness.
    Unique(ConformanceWitnessID),
    /// More than one visible template is applicable, with no ranking rule that may legitimately manufacture a winner.
    Ambiguous {
        /// Viable source implementation declarations in deterministic inventory order.
        /// The order is diagnostic presentation, never preference.
        implementations: Box<[DeclRef]>,
    },
}

/// A compiler capability that prevented a trustworthy conformance answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConformanceResolutionCapability {
    /// A compound value lacks the durable type identity needed for read-only import into a candidate world.
    CompoundCompileTimeArgument { argument_index: usize },
    /// A generic parameter's declared type has structural compile-time form that the candidate solver cannot yet import.
    GenericParameterDeclaredType { parameter_index: usize },
    /// A compile-time argument requires concrete normalization that the prototype specialization engine cannot yet perform.
    ConcreteSpecialization,
}

/// Failure to establish the three-way language result for one request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConformanceResolutionError {
    /// The visibility scope does not resolve in this checked program.
    UnknownVisibilityScope { scope: ScopeID },
    /// The proposition does not resolve in this checked program.
    UnknownProtocolProposition { proposition: ProtocolPropositionID },
    /// Earlier recovery poisoned a relevant template or proposition premise.
    PoisonedPrerequisite,
    /// A potentially applicable candidate needs semantic machinery that this compiler build cannot yet provide.
    UnsupportedCapability {
        capability: ConformanceResolutionCapability,
    },
    /// A candidate remained dependent on information unavailable at this inference boundary.
    /// It must not be treated as inapplicable.
    IndeterminateCandidate { implementation: DeclRef },
    /// Internal semantic or inference identity crossed an invalid ownership boundary.
    CompilerInvariant { detail: Box<str> },
}

impl fmt::Display for ConformanceResolutionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownVisibilityScope { .. } => {
                formatter.write_str("conformance visibility scope does not resolve in this program")
            }
            Self::UnknownProtocolProposition { .. } => {
                formatter.write_str("protocol proposition does not resolve in this program")
            }
            Self::PoisonedPrerequisite => {
                formatter.write_str("conformance resolution depends on poisoned semantic knowledge")
            }
            Self::UnsupportedCapability { capability } => match capability {
                ConformanceResolutionCapability::CompoundCompileTimeArgument {
                    argument_index,
                } => write!(
                    formatter,
                    "protocol argument {argument_index} requires unsupported compound compile-time matching"
                ),
                ConformanceResolutionCapability::GenericParameterDeclaredType {
                    parameter_index,
                } => write!(
                    formatter,
                    "generic parameter {parameter_index} has a declared type whose structure cannot yet be imported for conformance inference"
                ),
                ConformanceResolutionCapability::ConcreteSpecialization => formatter.write_str(
                    "conformance inference requires unsupported concrete specialization normalization",
                ),
            },
            Self::IndeterminateCandidate { .. } => formatter
                .write_str("a visible conformance candidate needs more inference information"),
            Self::CompilerInvariant { detail } => {
                write!(formatter, "conformance resolution invariant failed: {detail}")
            }
        }
    }
}

impl Error for ConformanceResolutionError {}

/// The immutable semantic stores used by conformance matching.
///
/// A completed [`CheckedProgram`] and an in-progress [`SemanticChecker`] own
/// the same identity graph at different pipeline moments. Resolution depends
/// only on already-demanded facts, so this view keeps the matcher independent
/// of either owner and makes the checker bridge an explicit demand-then-read
/// boundary.
struct ConformanceResolutionContext<'program> {
    types: &'program crate::TypeStore,
    declarations: &'program crate::DeclarationIndex,
    provider_closures: &'program ModuleProviderClosureStore,
    protocols: &'program crate::ProtocolStore,
    semantic_database: &'program crate::SemanticDatabase,
}

impl<'program> ConformanceResolutionContext<'program> {
    fn new(
        types: &'program crate::TypeStore,
        declarations: &'program crate::DeclarationIndex,
        provider_closures: &'program ModuleProviderClosureStore,
        protocols: &'program crate::ProtocolStore,
        semantic_database: &'program crate::SemanticDatabase,
    ) -> Self {
        Self {
            types,
            declarations,
            provider_closures,
            protocols,
            semantic_database,
        }
    }
}

/// The mutable stores touched only after a unique recipe has been selected.
struct ConformanceCommitContext<'program> {
    types: &'program mut crate::TypeStore,
    declarations: &'program mut crate::DeclarationIndex,
    protocols: &'program mut crate::ProtocolStore,
}

impl CheckedProgram {
    fn conformance_resolution_context(&self) -> ConformanceResolutionContext<'_> {
        ConformanceResolutionContext::new(
            &self.types,
            &self.declarations,
            self.module_inventory.provider_closures(),
            &self.protocols,
            &self.semantic_database,
        )
    }

    fn conformance_commit_context(&mut self) -> ConformanceCommitContext<'_> {
        ConformanceCommitContext {
            types: &mut self.types,
            declarations: &mut self.declarations,
            protocols: &mut self.protocols,
        }
    }
}

impl SemanticChecker<'_> {
    fn conformance_resolution_context(&self) -> ConformanceResolutionContext<'_> {
        ConformanceResolutionContext::new(
            &self.types,
            &self.declarations,
            &self.module_provider_closures,
            &self.protocols,
            &self.semantic_database,
        )
    }

    fn conformance_commit_context(&mut self) -> ConformanceCommitContext<'_> {
        ConformanceCommitContext {
            types: &mut self.types,
            declarations: &mut self.declarations,
            protocols: &mut self.protocols,
        }
    }

    /// Enumerates automatic conformance providers at one checked use site.
    ///
    /// This is the shared visibility seam for demand loading, candidate
    /// probing, and implicit-conversion analysis. Keeping those consumers on
    /// one operation prevents any of them from reconstructing module
    /// visibility from lexical parents or a whole-program inventory.
    pub(super) fn visible_conformance_declarations(
        &self,
        visibility: ProviderVisibilityContext,
    ) -> Result<Vec<DeclRef>, ConformanceResolutionError> {
        self.conformance_resolution_context()
            .visible_conformance_declarations(visibility)
    }

    /// Demands the declaration facts shared by structural conformance requests.
    ///
    /// Visibility and the nominal constructor determine the complete fact set;
    /// a particular source/destination argument tuple does not. Overload
    /// resolution can therefore call this operation once before it forks any
    /// candidate world. Direct coercion uses the composed preparation operation
    /// below, preserving the same demand-before-probe ordering without needing
    /// a separate caller protocol.
    ///
    /// Repeated demands are deliberately cheap and inert. The memoized query
    /// runtime still records the current semantic owner's dependency, but it
    /// does not re-enter a provider or publish another fact. Candidate-local
    /// preparation after an overload preflight therefore cannot mutate the
    /// shared semantic database or append declaration-level propositions,
    /// while a direct coercion retains its complete query dependency graph.
    pub(super) fn demand_structural_conformance_facts(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        visibility: ProviderVisibilityContext,
        constructor: ProtocolConstructorID,
    ) -> Result<(), ConformanceResolutionError> {
        let declarations = self.visible_conformance_declarations(visibility)?;
        if self.protocols.constructor(constructor).is_none() {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "structural protocol constructor {constructor:?} does not resolve in this checker"
                )
                .into_boxed_str(),
            });
        }

        self.query_protocol_signature(parent_root, constructor);
        for declaration in declarations {
            let is_generic = matches!(
                self.declarations
                    .content(declaration.content())
                    .map(|content| content.kind()),
                Some(DeclContentKind::Generic(_))
            );
            self.query_implementation_signature(parent_root, declaration);
            if is_generic {
                self.query_generic_signature(parent_root, declaration);
            }
            self.query_conformance_template(parent_root, declaration);
        }

        Ok(())
    }

    /// Prepares one structural request from already-demanded immutable facts.
    ///
    /// The conformance matcher creates its own ephemeral solver root and child
    /// worlds, while this checker-facing boundary borrows every semantic store
    /// immutably. It can therefore run inside an enclosing overload candidate
    /// without publishing queries, propositions, substitutions, or witnesses.
    fn prepare_structural_conformance_resolution_from_demanded_facts(
        &self,
        visibility: ProviderVisibilityContext,
        proposition: StructuralProtocolProposition,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        self.conformance_resolution_context()
            .prepare_structural_conformance_resolution(
                &self.compile_time_terms,
                visibility,
                proposition,
            )
    }

    /// Demands visible declaration facts, then prepares one structural request.
    ///
    /// This composed entry point serves direct coercions and other
    /// non-speculative clients. Overload resolution separately preflights the
    /// same constructor and visibility before opening any candidate world;
    /// repeated demand here then takes the inert memoized path above.
    pub(super) fn prepare_structural_conformance_resolution(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        visibility: ProviderVisibilityContext,
        proposition: StructuralProtocolProposition,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        self.demand_structural_conformance_facts(
            parent_root,
            visibility,
            proposition.constructor(),
        )?;

        self.prepare_structural_conformance_resolution_from_demanded_facts(visibility, proposition)
    }

    /// Commits one unique checker-owned recipe after its enclosing choice wins.
    pub(super) fn commit_prepared_ground_conformance(
        &mut self,
        witness: PreparedGroundConformanceWitness,
    ) -> ConformanceWitnessID {
        self.conformance_commit_context()
            .commit_prepared_conformance(witness)
    }
}

impl CheckedProgram {
    /// Resolves and commits one ground protocol proposition from a use site.
    ///
    /// Candidate applicability is exact: the nominal constructor and every internal argument, including the leading `This` subject, must match by compile-time term identity.
    /// True subtyping and implicit conversion never participate.
    /// A successful unique answer commits only the selected candidate's prepared implementation specialization, requirement map, and canonical witness.
    /// Unsatisfied and ambiguous answers leave those stores unchanged.
    ///
    /// Compound terms are normalized through this checked program's retained
    /// DAG. Accepting an arbitrary external store here would make a selected
    /// compound type argument impossible to normalize during generic-provider
    /// specialization even though the type belongs to this exact program.
    pub fn resolve_conformance(
        &mut self,
        visibility: ProviderVisibilityContext,
        proposition: ProtocolPropositionID,
    ) -> Result<ConformanceResolution, ConformanceResolutionError> {
        let prepared = self.prepare_ground_conformance_resolution(visibility, proposition)?;
        match prepared {
            PreparedGroundConformanceResolution::Unsatisfied => {
                Ok(ConformanceResolution::Unsatisfied)
            }
            PreparedGroundConformanceResolution::Ambiguous { implementations } => {
                Ok(ConformanceResolution::Ambiguous { implementations })
            }
            PreparedGroundConformanceResolution::Unique(witness) => Ok(
                ConformanceResolution::Unique(self.commit_prepared_ground_conformance(*witness)),
            ),
        }
    }

    /// Prepares a three-way ground answer without allocating durable identity.
    ///
    /// Candidate-local inference runs in a private synthetic root and is fully
    /// discharged before this method returns. Consequently a unique recipe
    /// contains no solver, root, world, or transaction identity and can safely
    /// travel inside a larger overload candidate. Preparation neither interns
    /// a generic substitution environment nor allocates a conformance witness.
    ///
    /// Ground clients may start from either an interned proposition or an
    /// uninterned structural recipe. Call-site constraint integration closes
    /// candidate-local inference before using the latter path, so the durable
    /// proposition is still published only with a selected witness.
    fn prepare_ground_conformance_resolution(
        &self,
        visibility: ProviderVisibilityContext,
        proposition: ProtocolPropositionID,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        self.conformance_resolution_context()
            .prepare_ground_conformance_resolution(
                &self.compile_time_terms,
                visibility,
                proposition,
            )
    }

    /// Prepares conformance evidence for one uninterned canonical proposition.
    ///
    /// This is the overload-facing counterpart of
    /// [`Self::prepare_ground_conformance_resolution`]. The complete protocol
    /// application is validated and probed without interning its declaration
    /// frame, proposition, or witness. Only a returned unique recipe owns the
    /// structural proposition and can subsequently commit it.
    #[cfg(test)]
    pub(crate) fn prepare_structural_conformance_resolution(
        &self,
        terms: &CompileTimeTermStore,
        visibility: ProviderVisibilityContext,
        proposition: StructuralProtocolProposition,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        self.conformance_resolution_context()
            .prepare_structural_conformance_resolution(terms, visibility, proposition)
    }

    /// Materializes one selected, solver-free ground recipe as canonical evidence.
    pub(crate) fn commit_prepared_ground_conformance(
        &mut self,
        witness: PreparedGroundConformanceWitness,
    ) -> ConformanceWitnessID {
        self.conformance_commit_context()
            .commit_prepared_conformance(witness)
    }

    /// Probes a flexible demand against one exact live inference root.
    ///
    /// The returned viable candidate is only a provider transaction for solver
    /// constraints. It is root-bound, cannot travel as conformance evidence,
    /// and allocates no witness. After its constraints commit, the caller must
    /// zonk the demand and repeat ground preparation to obtain durable evidence.
    #[allow(
        dead_code,
        reason = "future interleaved conformance inference may need a live-root provider before arguments become ground"
    )]
    pub(crate) fn provide_flexible_conformance_constraints(
        &self,
        terms: &CompileTimeTermStore,
        solver: &Solver,
        root: &ActiveInferenceRoot,
        goal: FlexibleConformanceGoal,
    ) -> Result<FlexibleConformanceConstraintResolution, ConformanceResolutionError> {
        self.conformance_resolution_context()
            .provide_flexible_conformance_constraints(terms, solver, root, goal)
    }

    /// Commits the constraints from a uniquely selected flexible provider.
    ///
    /// This operation deliberately returns no witness. The proposition does
    /// not yet have stable ground identity; the caller must zonk and re-resolve.
    #[allow(
        dead_code,
        reason = "future interleaved conformance inference may commit a selected flexible provider"
    )]
    pub(crate) fn commit_flexible_conformance_constraints(
        &self,
        solver: &mut Solver,
        root: &ActiveInferenceRoot,
        mut candidate: PreparedFlexibleConformanceCandidate,
    ) -> Result<(), ConformanceResolutionError> {
        let implementation = candidate.source_implementation;
        solver
            .commit_candidate_world(&self.types, root, &mut candidate.transaction)
            .map_err(|source| {
                ConformanceResolutionContext::conformance_invariant_error(
                    implementation,
                    "committing flexible candidate constraints",
                    &source,
                )
            })
    }
}

impl ConformanceResolutionContext<'_> {
    fn prepare_ground_conformance_resolution(
        &self,
        terms: &CompileTimeTermStore,
        visibility: ProviderVisibilityContext,
        proposition: ProtocolPropositionID,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        let goal = self.prepare_ground_conformance_goal(visibility, proposition)?;
        self.prepare_ground_conformance_resolution_for_goal(terms, goal)
    }

    fn prepare_structural_conformance_resolution(
        &self,
        terms: &CompileTimeTermStore,
        visibility: ProviderVisibilityContext,
        proposition: StructuralProtocolProposition,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        let goal = self.prepare_structural_conformance_goal(visibility, proposition)?;
        self.prepare_ground_conformance_resolution_for_goal(terms, goal)
    }

    fn prepare_ground_conformance_resolution_for_goal(
        &self,
        terms: &CompileTimeTermStore,
        goal: PreparedConformanceGoal,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        let candidates = self.gather_visible_conformance_candidates(goal.visibility)?;
        let mut solver = Solver::new(self.types);
        let mut root = solver
            .begin_inference_root(self.types, None, InferenceRootBoundary::Synthetic)
            .expect("ground preparation owns a fresh, quiescent inference root");
        let validation =
            self.validate_structural_ground_goal_telescope(terms, &solver, &root, &goal);
        if let Err(error) = validation {
            solver
                .abandon_inference_root(&mut root)
                .expect("structural goal validation leaves its parent root unchanged");
            return Err(error);
        }
        let probed =
            self.probe_visible_conformance_candidates(terms, &solver, &root, &goal, candidates);
        let prepared = probed.and_then(|probed| {
            probed.into_ground(
                goal.into_ground_proposition()
                    .expect("ground preparation retains its proposition plan"),
            )
        });
        solver
            .abandon_inference_root(&mut root)
            .expect("ground probing never mutates its ephemeral parent root");
        prepared
    }

    fn provide_flexible_conformance_constraints(
        &self,
        terms: &CompileTimeTermStore,
        solver: &Solver,
        root: &ActiveInferenceRoot,
        goal: FlexibleConformanceGoal,
    ) -> Result<FlexibleConformanceConstraintResolution, ConformanceResolutionError> {
        // Ownership is a precondition of the relation request, not a fact to
        // discover opportunistically while probing candidates. In particular,
        // visibility must never let an empty inventory disguise a foreign root
        // or argument as an unsatisfied conformance.
        solver
            .validate_open_terms(self.types, root, &goal.arguments)
            .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
        let goal = self.prepare_flexible_conformance_goal(goal)?;
        self.validate_flexible_goal_telescope(terms, solver, root, &goal)?;
        let candidates = self.gather_visible_conformance_candidates(goal.visibility)?;
        self.probe_visible_conformance_candidates(terms, solver, root, &goal, candidates)
            .and_then(ProbedConformanceResolution::into_flexible)
    }

    fn prepare_ground_conformance_goal(
        &self,
        visibility: ProviderVisibilityContext,
        proposition: ProtocolPropositionID,
    ) -> Result<PreparedConformanceGoal, ConformanceResolutionError> {
        let proposition_data = self
            .protocols
            .proposition(proposition)
            .ok_or(ConformanceResolutionError::UnknownProtocolProposition { proposition })?;
        let goal = PreparedConformanceGoal {
            visibility,
            constructor: proposition_data.constructor(),
            arguments: proposition_data
                .arguments()
                .iter()
                .cloned()
                .map(ConformanceGoalArgument::Ground)
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            ground_evidence: Some(GroundConformanceEvidence {
                proposition: PreparedProtocolProposition::Existing(proposition),
                requirement_contents: self
                    .requested_conformance_requirement_contents(proposition_data.constructor())?,
            }),
        };
        self.validate_conformance_goal(goal)
    }

    fn prepare_structural_conformance_goal(
        &self,
        visibility: ProviderVisibilityContext,
        proposition: StructuralProtocolProposition,
    ) -> Result<PreparedConformanceGoal, ConformanceResolutionError> {
        let requirement_contents =
            self.requested_conformance_requirement_contents(proposition.constructor)?;
        let goal = PreparedConformanceGoal {
            visibility,
            constructor: proposition.constructor,
            arguments: proposition
                .arguments
                .iter()
                .cloned()
                .map(ConformanceGoalArgument::Ground)
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            ground_evidence: Some(GroundConformanceEvidence {
                proposition: PreparedProtocolProposition::Structural(proposition),
                requirement_contents,
            }),
        };
        self.validate_conformance_goal(goal)
    }

    #[allow(
        dead_code,
        reason = "the live-root goal builder is reserved for future interleaved conformance inference"
    )]
    fn prepare_flexible_conformance_goal(
        &self,
        goal: FlexibleConformanceGoal,
    ) -> Result<PreparedConformanceGoal, ConformanceResolutionError> {
        let goal = PreparedConformanceGoal {
            visibility: goal.visibility,
            constructor: goal.constructor,
            arguments: goal
                .arguments
                .iter()
                .copied()
                .map(ConformanceGoalArgument::Parent)
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            ground_evidence: None,
        };
        self.validate_conformance_goal(goal)
    }

    fn validate_conformance_goal(
        &self,
        goal: PreparedConformanceGoal,
    ) -> Result<PreparedConformanceGoal, ConformanceResolutionError> {
        let visibility = goal.visibility;
        let constructor = goal.constructor;
        if self
            .declarations
            .scope(visibility.lexical_scope())
            .is_none()
        {
            return Err(ConformanceResolutionError::UnknownVisibilityScope {
                scope: visibility.lexical_scope(),
            });
        }
        let Some(constructor_data) = self.protocols.constructor(constructor) else {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "protocol constructor {constructor:?} in a prepared conformance goal does not resolve in this program"
                )
                .into_boxed_str(),
            });
        };
        if constructor_data.parameter_count() != goal.arguments.len() {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "prepared conformance goal for {constructor:?} has {} arguments, but the constructor requires {}",
                    goal.arguments.len(),
                    constructor_data.parameter_count(),
                )
                .into_boxed_str(),
            });
        }

        Ok(goal)
    }

    /// Proves that an uninterned ground application inhabits its constructor telescope.
    ///
    /// An existing proposition already crossed the protocol store's complete
    /// validation boundary. Structural input instead comes from speculative
    /// elaboration, so this disposable child checks every canonical argument
    /// before an empty candidate inventory could misclassify malformed input
    /// as an unsatisfied relation.
    fn validate_structural_ground_goal_telescope(
        &self,
        terms: &CompileTimeTermStore,
        solver: &Solver,
        root: &ActiveInferenceRoot,
        goal: &PreparedConformanceGoal,
    ) -> Result<(), ConformanceResolutionError> {
        let Some(ground) = &goal.ground_evidence else {
            return Ok(());
        };
        if matches!(ground.proposition, PreparedProtocolProposition::Existing(_)) {
            return Ok(());
        }
        let Some(record) = self
            .semantic_database
            .record(SemanticQuery::ProtocolSignature(goal.constructor))
        else {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "protocol constructor {:?} has no checked signature for structural-goal validation",
                    goal.constructor
                )
                .into_boxed_str(),
            });
        };
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            unreachable!("a protocol-signature query stores a protocol signature")
        };
        if signature.contains_error() {
            return Err(ConformanceResolutionError::PoisonedPrerequisite);
        }

        let normalizer = CompileTimeNormalizer::new(
            self.types,
            self.declarations,
            self.protocols,
            self.semantic_database,
            terms,
        );
        let base_environment = normalizer
            .environment_for(signature.declaration().substitutions())
            .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
        let mut world = solver
            .fork_candidate_world(self.types, root)
            .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
        let mut overlay = Vec::with_capacity(signature.parameters().len() * 2);

        for (parameter_index, (parameter, argument)) in signature
            .parameters()
            .iter()
            .zip(goal.arguments.iter())
            .enumerate()
        {
            let ConformanceGoalArgument::Ground(argument) = argument else {
                return Err(ConformanceResolutionError::CompilerInvariant {
                    detail: "flexible term entered structural telescope validation".into(),
                });
            };
            match self.classify_ground_argument(argument, parameter_index) {
                ConformanceArgumentComparison::Equal => {}
                ConformanceArgumentComparison::Poisoned => {
                    return Err(ConformanceResolutionError::PoisonedPrerequisite);
                }
                ConformanceArgumentComparison::Unsupported(capability) => {
                    return Err(ConformanceResolutionError::UnsupportedCapability { capability });
                }
                ConformanceArgumentComparison::Different => {
                    unreachable!("classifying one argument does not compare two values")
                }
            }
            let candidate_argument = self
                .import_ground_argument(&mut world, argument, None)
                .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
            let expected = match world.import_candidate_type_value(
                self.types,
                &normalizer,
                &base_environment,
                &overlay,
                parameter.declared_type(),
            ) {
                Ok(expected) => expected.term,
                Err(CandidateTypeImportFailure::Unsupported) => {
                    return Err(ConformanceResolutionError::UnsupportedCapability {
                        capability: ConformanceResolutionCapability::GenericParameterDeclaredType {
                            parameter_index,
                        },
                    });
                }
                Err(CandidateTypeImportFailure::Poisoned) => {
                    return Err(ConformanceResolutionError::PoisonedPrerequisite);
                }
                Err(
                    error @ (CandidateTypeImportFailure::Normalization(_)
                    | CandidateTypeImportFailure::Solver(_)),
                ) => {
                    return Err(ConformanceResolutionError::CompilerInvariant {
                        detail: format!(
                            "validating structural protocol parameter {parameter_index}: {error:?}"
                        )
                        .into_boxed_str(),
                    });
                }
            };
            match world
                .validate_term_type(self.types, candidate_argument, expected)
                .map_err(|source| Self::flexible_goal_invariant_error(&source))?
            {
                CandidateTermTypeValidation::Matches => {}
                CandidateTermTypeValidation::Poisoned => {
                    return Err(ConformanceResolutionError::PoisonedPrerequisite);
                }
                CandidateTermTypeValidation::Mismatch => {
                    return Err(ConformanceResolutionError::CompilerInvariant {
                        detail: format!(
                            "structural protocol argument {parameter_index} does not have its telescope parameter's declared type"
                        )
                        .into_boxed_str(),
                    });
                }
            }

            let template = parameter.declaration();
            let contextual =
                DeclRef::new(template.content(), signature.declaration().substitutions());
            overlay.push((template, candidate_argument));
            if contextual != template {
                overlay.push((contextual, candidate_argument));
            }
        }
        Ok(())
    }

    /// Proves that a live-root goal inhabits its constructor's telescope.
    ///
    /// Ownership and arity alone do not make a semantic request meaningful: a
    /// correctly owned term can still have the wrong declared type. Validation
    /// runs in a disposable child so dependent parameter types may refer to
    /// earlier flexible arguments without mutating the caller's inference root.
    fn validate_flexible_goal_telescope(
        &self,
        terms: &CompileTimeTermStore,
        solver: &Solver,
        root: &ActiveInferenceRoot,
        goal: &PreparedConformanceGoal,
    ) -> Result<(), ConformanceResolutionError> {
        let Some(record) = self
            .semantic_database
            .record(SemanticQuery::ProtocolSignature(goal.constructor))
        else {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "protocol constructor {:?} has no checked signature for flexible-goal validation",
                    goal.constructor
                )
                .into_boxed_str(),
            });
        };
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            unreachable!("a protocol-signature query stores a protocol signature")
        };
        if signature.contains_error() {
            return Err(ConformanceResolutionError::PoisonedPrerequisite);
        }

        let normalizer = CompileTimeNormalizer::new(
            self.types,
            self.declarations,
            self.protocols,
            self.semantic_database,
            terms,
        );
        let base_environment = normalizer
            .environment_for(signature.declaration().substitutions())
            .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
        let mut world = solver
            .fork_candidate_world(self.types, root)
            .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
        let mut overlay = Vec::with_capacity(signature.parameters().len() * 2);

        for (parameter_index, (parameter, argument)) in signature
            .parameters()
            .iter()
            .zip(goal.arguments.iter())
            .enumerate()
        {
            let ConformanceGoalArgument::Parent(argument) = argument else {
                return Err(ConformanceResolutionError::CompilerInvariant {
                    detail: "ground evidence entered flexible telescope validation".into(),
                });
            };
            let candidate_argument = world
                .import_parent_term(*argument)
                .map_err(|source| Self::flexible_goal_invariant_error(&source))?;
            let expected = match world.import_candidate_type_value(
                self.types,
                &normalizer,
                &base_environment,
                &overlay,
                parameter.declared_type(),
            ) {
                Ok(expected) => expected.term,
                Err(CandidateTypeImportFailure::Unsupported) => {
                    return Err(ConformanceResolutionError::UnsupportedCapability {
                        capability: ConformanceResolutionCapability::GenericParameterDeclaredType {
                            parameter_index,
                        },
                    });
                }
                Err(CandidateTypeImportFailure::Poisoned) => {
                    return Err(ConformanceResolutionError::PoisonedPrerequisite);
                }
                Err(
                    error @ (CandidateTypeImportFailure::Normalization(_)
                    | CandidateTypeImportFailure::Solver(_)),
                ) => {
                    return Err(ConformanceResolutionError::CompilerInvariant {
                        detail: format!(
                            "validating flexible protocol parameter {parameter_index}: {error:?}"
                        )
                        .into_boxed_str(),
                    });
                }
            };
            match world
                .validate_term_type(self.types, candidate_argument, expected)
                .map_err(|source| Self::flexible_goal_invariant_error(&source))?
            {
                CandidateTermTypeValidation::Matches => {}
                CandidateTermTypeValidation::Poisoned => {
                    return Err(ConformanceResolutionError::PoisonedPrerequisite);
                }
                CandidateTermTypeValidation::Mismatch => {
                    return Err(ConformanceResolutionError::CompilerInvariant {
                        detail: format!(
                            "flexible protocol argument {parameter_index} does not have its telescope parameter's declared type"
                        )
                        .into_boxed_str(),
                    });
                }
            }

            let template = parameter.declaration();
            let contextual =
                DeclRef::new(template.content(), signature.declaration().substitutions());
            overlay.push((template, candidate_argument));
            if contextual != template {
                overlay.push((contextual, candidate_argument));
            }
        }
        Ok(())
    }

    /// Probes pre-gathered candidates without demanding semantic facts in a child world.
    fn probe_visible_conformance_candidates(
        &self,
        terms: &CompileTimeTermStore,
        solver: &Solver,
        root: &ActiveInferenceRoot,
        goal: &PreparedConformanceGoal,
        candidates: Vec<GatheredConformanceCandidate>,
    ) -> Result<ProbedConformanceResolution, ConformanceResolutionError> {
        let mut dispositions = Vec::with_capacity(candidates.len());
        for candidate in candidates {
            let implementation = candidate.source_implementation();
            let child = solver
                .fork_candidate_world(self.types, root)
                .map_err(|source| {
                    Self::conformance_invariant_error(
                        implementation,
                        "forking candidate world",
                        &source,
                    )
                })?;
            let disposition = match candidate {
                GatheredConformanceCandidate::Ready(candidate) => self
                    .probe_conformance_candidate(terms, goal, *candidate, child)
                    .map_err(|source| source.into_public_error(implementation))?,
                GatheredConformanceCandidate::Poisoned {
                    proposition,
                    own_generic_parameters,
                    ..
                } => self.classify_unavailable_candidate(
                    implementation,
                    proposition,
                    own_generic_parameters.as_deref(),
                    goal,
                    true,
                ),
                GatheredConformanceCandidate::Indeterminate {
                    proposition,
                    own_generic_parameters,
                    ..
                } => self.classify_unavailable_candidate(
                    implementation,
                    proposition,
                    own_generic_parameters.as_deref(),
                    goal,
                    false,
                ),
            };
            dispositions.push(disposition);
        }

        Ok(ProbedConformanceResolution::from_dispositions(dispositions))
    }

    fn conformance_invariant_error(
        implementation: DeclRef,
        operation: &'static str,
        source: &impl fmt::Display,
    ) -> ConformanceResolutionError {
        ConformanceResolutionError::CompilerInvariant {
            detail: format!("{operation} for {implementation:?}: {source}").into_boxed_str(),
        }
    }

    fn flexible_goal_invariant_error(source: &impl fmt::Display) -> ConformanceResolutionError {
        ConformanceResolutionError::CompilerInvariant {
            detail: format!("validating flexible conformance goal ownership: {source}")
                .into_boxed_str(),
        }
    }

    fn classify_unavailable_candidate(
        &self,
        implementation: DeclRef,
        proposition: Option<ProtocolPropositionID>,
        own_generic_parameters: Option<&[DeclRef]>,
        goal: &PreparedConformanceGoal,
        poisoned: bool,
    ) -> ConformanceCandidateDisposition {
        let Some(pattern) =
            proposition.and_then(|proposition| self.protocols.proposition(proposition))
        else {
            return Self::unavailable_candidate_fallback(implementation, poisoned);
        };
        if pattern.constructor() != goal.constructor {
            return Self::refuted_candidate(
                implementation,
                ConformanceCandidateRejectionReason::DifferentConstructor,
            );
        }
        if pattern.arguments().len() != goal.arguments.len() {
            return Self::refuted_candidate(
                implementation,
                ConformanceCandidateRejectionReason::DifferentArgument {
                    argument_index: pattern.arguments().len().min(goal.arguments.len()),
                },
            );
        }

        for (argument_index, (pattern_argument, goal_argument)) in pattern
            .arguments()
            .iter()
            .zip(goal.arguments.iter())
            .enumerate()
        {
            let ConformanceGoalArgument::Ground(goal_argument) = goal_argument else {
                continue;
            };
            if Self::unavailable_pattern_definitely_differs(
                pattern_argument,
                goal_argument,
                own_generic_parameters,
            ) {
                return Self::refuted_candidate(
                    implementation,
                    ConformanceCandidateRejectionReason::DifferentArgument { argument_index },
                );
            }
        }

        Self::unavailable_candidate_fallback(implementation, poisoned)
    }

    fn unavailable_candidate_fallback(
        implementation: DeclRef,
        poisoned: bool,
    ) -> ConformanceCandidateDisposition {
        if poisoned {
            ConformanceCandidateDisposition::Poisoned
        } else {
            ConformanceCandidateDisposition::Indeterminate(
                ConformanceCandidateIndeterminacy::InferenceBoundary { implementation },
            )
        }
    }

    /// Reads the constructor's healthy requirement contents in declaration order.
    ///
    /// A structural proposition has no declaration frame from which exact
    /// requirement references could be formed. Candidate preparation needs
    /// only content identity and order; commitment contextualizes those
    /// contents after the selected proposition acquires its canonical frame.
    fn requested_conformance_requirement_contents(
        &self,
        constructor: ProtocolConstructorID,
    ) -> Result<Box<[DeclContentID]>, ConformanceResolutionError> {
        let Some(record) = self
            .semantic_database
            .record(SemanticQuery::ProtocolSignature(constructor))
        else {
            return Err(ConformanceResolutionError::PoisonedPrerequisite);
        };
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            unreachable!("a protocol-signature query stores its matching fact")
        };
        if signature.contains_error() {
            return Err(ConformanceResolutionError::PoisonedPrerequisite);
        }
        let Some(constructor_data) = self.protocols.constructor(constructor) else {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "protocol constructor {constructor:?} disappeared while reading its requirements"
                )
                .into_boxed_str(),
            });
        };
        debug_assert_eq!(
            constructor_data.requirements().len(),
            signature.requirements().len(),
            "the constructor inventory and checked protocol signature retain one requirement order",
        );

        Ok(constructor_data.requirements().to_vec().into_boxed_slice())
    }

    /// Gathers candidates under the use site's checked module visibility.
    fn gather_visible_conformance_candidates(
        &self,
        visibility: ProviderVisibilityContext,
    ) -> Result<Vec<GatheredConformanceCandidate>, ConformanceResolutionError> {
        Ok(self
            .visible_conformance_declarations(visibility)?
            .into_iter()
            .map(|declaration| self.gather_conformance_candidate(declaration))
            .collect())
    }

    /// Enumerates exactly the declarations whose facts resolution must demand.
    ///
    /// Module roots come from the exact owner-selected provider closure.
    /// Nested lexical scopes are a separate overlay confined to the use site's
    /// owning module: another closure member never exports implementation-local
    /// conformances. Provider roots use deterministic dependency order, then
    /// local scopes use outer-to-inner order. Neither order ranks candidates.
    /// Exact declaration identity removes repeated provider paths.
    fn visible_conformance_declarations(
        &self,
        visibility: ProviderVisibilityContext,
    ) -> Result<Vec<DeclRef>, ConformanceResolutionError> {
        let lexical_scope = visibility.lexical_scope();
        let lexical_scope_data = self.declarations.scope(lexical_scope).ok_or(
            ConformanceResolutionError::UnknownVisibilityScope {
                scope: lexical_scope,
            },
        )?;
        let owner = lexical_scope_data.owning_module();
        let closure = self
            .provider_closures
            .closure(visibility.module_closure())
            .ok_or_else(|| ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "provider closure {:?} for conformance use site {lexical_scope:?} does not resolve in this program",
                    visibility.module_closure(),
                )
                .into_boxed_str(),
            })?;
        if closure.owner() != owner {
            return Err(ConformanceResolutionError::CompilerInvariant {
                detail: format!(
                    "conformance use site {lexical_scope:?} belongs to module {owner:?}, but its visibility closure belongs to {:?}",
                    closure.owner(),
                )
                .into_boxed_str(),
            });
        }

        let mut declarations = Vec::new();
        let mut seen = HashSet::new();
        let mut append_scope = |scope| {
            for binding in self
                .declarations
                .conformance_implementation_bindings_in_scope(scope)
            {
                let binding = self
                    .declarations
                    .binding(*binding)
                    .expect("a conformance inventory retains indexed bindings");
                let declaration = self
                    .declarations
                    .reference_to_content(binding.outermost_content());
                if seen.insert(declaration) {
                    declarations.push(declaration);
                }
            }
        };

        for provider_module in closure.provider_modules() {
            let root_scope = self
                .declarations
                .module_scope_for(*provider_module)
                .ok_or_else(|| ConformanceResolutionError::CompilerInvariant {
                    detail: format!(
                        "provider module {provider_module:?} in closure {:?} has no declaration root",
                        closure.id(),
                    )
                    .into_boxed_str(),
                })?;
            append_scope(root_scope);
        }

        let owner_root = self.declarations.module_scope_for(owner).ok_or_else(|| {
            ConformanceResolutionError::CompilerInvariant {
                detail: format!("conformance use-site owner {owner:?} has no declaration root")
                    .into_boxed_str(),
            }
        })?;
        let mut nested_scopes = Vec::new();
        let mut current_scope = lexical_scope;
        while current_scope != owner_root {
            let scope_data = self.declarations.scope(current_scope).ok_or(
                ConformanceResolutionError::UnknownVisibilityScope {
                    scope: current_scope,
                },
            )?;
            if scope_data.owning_module() != owner {
                return Err(ConformanceResolutionError::CompilerInvariant {
                    detail: format!(
                        "scope {current_scope:?} crosses module ownership before reaching root {owner_root:?}"
                    )
                    .into_boxed_str(),
                });
            }
            nested_scopes.push(current_scope);
            current_scope = scope_data.parent().ok_or_else(|| {
                ConformanceResolutionError::CompilerInvariant {
                    detail: format!(
                        "scope {current_scope:?} cannot reach its owning module root {owner_root:?}"
                    )
                    .into_boxed_str(),
                }
            })?;
        }
        for scope in nested_scopes.into_iter().rev() {
            append_scope(scope);
        }

        Ok(declarations)
    }

    /// Joins the immutable header, template, and own-telescope facts for one candidate.
    fn gather_conformance_candidate(&self, declaration: DeclRef) -> GatheredConformanceCandidate {
        let Some(header_record) = self
            .semantic_database
            .record(SemanticQuery::ImplementationSignature(declaration))
        else {
            return GatheredConformanceCandidate::Indeterminate {
                implementation: declaration,
                proposition: None,
                own_generic_parameters: None,
            };
        };
        let SemanticFact::ImplementationSignature(implementation_signature) = header_record.fact()
        else {
            unreachable!("an implementation-signature query stores its matching fact")
        };
        if implementation_signature.kind() != ImplementationKind::Conformance {
            return GatheredConformanceCandidate::Indeterminate {
                implementation: declaration,
                proposition: implementation_signature.proposition(),
                own_generic_parameters: None,
            };
        }

        let own_generic_signature = match self
            .declarations
            .content(declaration.content())
            .map(|content| content.kind())
        {
            Some(DeclContentKind::Generic(_)) => {
                let Some(record) = self
                    .semantic_database
                    .record(SemanticQuery::GenericSignature(declaration))
                else {
                    return GatheredConformanceCandidate::Indeterminate {
                        implementation: declaration,
                        proposition: implementation_signature.proposition(),
                        own_generic_parameters: None,
                    };
                };
                let SemanticFact::GenericSignature(signature) = record.fact() else {
                    unreachable!("a generic-signature query stores its matching fact")
                };
                Some(signature.clone())
            }
            Some(DeclContentKind::Implementation(_)) => None,
            _ => {
                return GatheredConformanceCandidate::Indeterminate {
                    implementation: declaration,
                    proposition: implementation_signature.proposition(),
                    own_generic_parameters: None,
                };
            }
        };
        let own_generic_parameters = Some(
            own_generic_signature
                .as_ref()
                .map(|signature| {
                    let mut parameters = Vec::with_capacity(signature.parameters().len() * 2);
                    for parameter in signature.parameters() {
                        let template = parameter.declaration();
                        let contextual =
                            DeclRef::new(template.content(), declaration.substitutions());
                        parameters.push(template);
                        if contextual != template {
                            parameters.push(contextual);
                        }
                    }
                    parameters.into_boxed_slice()
                })
                .unwrap_or_default(),
        );

        let Some(template_record) = self
            .semantic_database
            .record(SemanticQuery::ConformanceTemplate(declaration))
        else {
            return GatheredConformanceCandidate::Indeterminate {
                implementation: declaration,
                proposition: implementation_signature.proposition(),
                own_generic_parameters,
            };
        };
        let SemanticFact::ConformanceTemplate(template) = template_record.fact() else {
            unreachable!("a conformance-template query stores its matching fact")
        };
        let Some(template) = template.clone() else {
            return GatheredConformanceCandidate::Poisoned {
                implementation: declaration,
                proposition: implementation_signature.proposition(),
                own_generic_parameters,
            };
        };

        GatheredConformanceCandidate::Ready(Box::new(ConformanceCandidateShape {
            source_implementation: declaration,
            implementation_signature: implementation_signature.clone(),
            own_generic_signature,
            template,
        }))
    }
}

// ## Ground Recipes and Live-Root Provider Transactions

/// A protocol constructor applied to parent-owned inference terms.
///
/// This type belongs exclusively to the live-root constraint provider. It is
/// deliberately distinct from a ground witness recipe: exact matching may add
/// equalities to inherited terms, but no durable proposition or witness exists
/// until those terms have been zonked and ground resolution has run again.
#[allow(
    dead_code,
    reason = "future conformance solving may construct flexible demands owned by active inference roots"
)]
pub(crate) struct FlexibleConformanceGoal {
    visibility: ProviderVisibilityContext,
    constructor: ProtocolConstructorID,
    arguments: Box<[InferenceTerm]>,
}

impl FlexibleConformanceGoal {
    #[allow(
        dead_code,
        reason = "production constraint elaboration will construct flexible goals after the ground resolver establishes the provider contract"
    )]
    pub(crate) fn new(
        visibility: ProviderVisibilityContext,
        constructor: ProtocolConstructorID,
        arguments: impl IntoIterator<Item = InferenceTerm>,
    ) -> Self {
        Self {
            visibility,
            constructor,
            arguments: arguments.into_iter().collect::<Vec<_>>().into_boxed_slice(),
        }
    }
}

/// A validated goal representation shared by ground and flexible probes.
struct PreparedConformanceGoal {
    visibility: ProviderVisibilityContext,
    constructor: ProtocolConstructorID,
    arguments: Box<[ConformanceGoalArgument]>,
    ground_evidence: Option<GroundConformanceEvidence>,
}

impl PreparedConformanceGoal {
    fn into_ground_proposition(self) -> Option<PreparedProtocolProposition> {
        self.ground_evidence.map(|evidence| evidence.proposition)
    }
}

enum ConformanceGoalArgument {
    Ground(CompileTimeNormalForm),
    #[allow(
        dead_code,
        reason = "future interleaved conformance inference may route parent-owned terms through the provider"
    )]
    Parent(InferenceTerm),
}

struct GroundConformanceEvidence {
    proposition: PreparedProtocolProposition,
    requirement_contents: Box<[DeclContentID]>,
}

/// How selected evidence obtains the proposition it proves.
///
/// Existing propositions retain their canonical identity. Structural
/// propositions own no append-only state; only the unique aggregate carries
/// them into commitment, where their declaration frame and proposition are
/// interned together.
enum PreparedProtocolProposition {
    Existing(ProtocolPropositionID),
    Structural(StructuralProtocolProposition),
}

/// Immutable declaration knowledge gathered before any candidate world forks.
///
/// The optional generic signature contains only parameters introduced by this implementation's exposed generic layer.
/// Inherited rigid parameters remain in `implementation_signature`; they must not be reintroduced as candidate-local existentials.
struct ConformanceCandidateShape {
    source_implementation: DeclRef,
    implementation_signature: ImplementationSignature,
    own_generic_signature: Option<GenericSignature>,
    template: ConformanceTemplate,
}

/// Immutable semantic facts gathered before the shared parent world is created.
enum GatheredConformanceCandidate {
    Ready(Box<ConformanceCandidateShape>),
    Poisoned {
        implementation: DeclRef,
        proposition: Option<ProtocolPropositionID>,
        /// `None` means the missing fact prevents classifying rigid parameters.
        own_generic_parameters: Option<Box<[DeclRef]>>,
    },
    Indeterminate {
        implementation: DeclRef,
        proposition: Option<ProtocolPropositionID>,
        /// `None` means the missing fact prevents classifying rigid parameters.
        own_generic_parameters: Option<Box<[DeclRef]>>,
    },
}

impl GatheredConformanceCandidate {
    fn source_implementation(&self) -> DeclRef {
        match self {
            Self::Ready(candidate) => candidate.source_implementation,
            Self::Poisoned { implementation, .. } | Self::Indeterminate { implementation, .. } => {
                *implementation
            }
        }
    }
}

/// Applicability of one visible template after its isolated probe.
enum ConformanceCandidateDisposition {
    Viable(Box<ProbedConformanceCandidate>),
    Refuted(ConformanceCandidateRejection),
    Indeterminate(ConformanceCandidateIndeterminacy),
    Poisoned,
}

/// A probe failure that indicates violated compiler ownership, not source nonapplicability.
#[derive(Debug)]
enum ConformanceProbeError {
    Normalization(Box<CompileTimeNormalizationError>),
    Solver(Box<SolverError>),
    Specialization(Box<GenericSpecializationError>),
    TypeImport(Box<CandidateTypeImportFailure>),
}

impl ConformanceProbeError {
    fn into_public_error(self, implementation: DeclRef) -> ConformanceResolutionError {
        match self {
            Self::Normalization(source) => {
                ConformanceResolutionContext::conformance_invariant_error(
                    implementation,
                    "recovering candidate substitution environment",
                    &source,
                )
            }
            Self::Solver(source) => ConformanceResolutionContext::conformance_invariant_error(
                implementation,
                "probing candidate constraints",
                &source,
            ),
            Self::Specialization(source) => {
                ConformanceResolutionContext::conformance_invariant_error(
                    implementation,
                    "materializing solved generic conformance arguments",
                    &source,
                )
            }
            Self::TypeImport(source) => ConformanceResolutionContext::conformance_invariant_error(
                implementation,
                "importing candidate telescope type",
                &format_args!("{source:?}"),
            ),
        }
    }
}

impl From<SolverError> for ConformanceProbeError {
    fn from(source: SolverError) -> Self {
        Self::Solver(Box::new(source))
    }
}

/// Structured non-applicability retained for aggregate diagnostics.
struct ConformanceCandidateRejection {
    implementation: DeclRef,
    reason: ConformanceCandidateRejectionReason,
}

/// Why exact matching proved one template inapplicable.
enum ConformanceCandidateRejectionReason {
    DifferentConstructor,
    DifferentArgument {
        #[allow(
            dead_code,
            reason = "retained so a future aggregate diagnostic can identify the mismatched argument"
        )]
        argument_index: usize,
    },
    CouldNotInferGenericArguments {
        #[allow(
            dead_code,
            reason = "retained so a future aggregate diagnostic can name every unsolved parameter"
        )]
        parameters: Box<[DeclRef]>,
    },
    ContradictoryRequirements,
}

/// A candidate that cannot yet be proved either applicable or inapplicable.
pub(crate) enum ConformanceCandidateIndeterminacy {
    InferenceBoundary {
        implementation: DeclRef,
    },
    UnsupportedCapability {
        implementation: DeclRef,
        capability: ConformanceResolutionCapability,
    },
}

impl ConformanceCandidateIndeterminacy {
    fn into_public_error(self) -> ConformanceResolutionError {
        match self {
            Self::InferenceBoundary { implementation } => {
                ConformanceResolutionError::IndeterminateCandidate { implementation }
            }
            Self::UnsupportedCapability {
                implementation,
                capability,
            } => {
                let _diagnostic_subject = implementation;
                ConformanceResolutionError::UnsupportedCapability { capability }
            }
        }
    }
}

/// One viable probe before its ground recipe or flexible transaction is projected.
struct ProbedConformanceCandidate {
    source_implementation: DeclRef,
    evidence: ProbedConformanceEvidence,
    transaction: Box<CandidateInferenceTransaction>,
}

/// Durable evidence is possible only after every goal argument is ground.
enum ProbedConformanceEvidence {
    Ground(PreparedGroundConformanceProvider),
    Flexible,
}

/// The selected implementation side of a ground witness recipe.
///
/// Candidate worlds may each own one provider without owning or publishing the
/// requested proposition. The aggregate resolution attaches the single
/// proposition plan only after it has proved that exactly one provider is
/// viable.
struct PreparedGroundConformanceProvider {
    source_template: DeclRef,
    implementation: PreparedConformanceImplementation,
    requirements: Box<[ConformanceTemplateMapping]>,
}

/// A complete witness recipe without durable witness identity.
///
/// Interning a witness during probing would make rejected and ambiguous candidates observable in the append-only protocol store.
/// This recipe instead retains exactly what unique commitment will need.
pub(crate) struct PreparedGroundConformanceWitness {
    proposition: PreparedProtocolProposition,
    source_template: DeclRef,
    implementation: PreparedConformanceImplementation,
    requirements: Box<[ConformanceTemplateMapping]>,
}

impl PreparedGroundConformanceWitness {
    /// Returns the unspecialized provider selected while preparing this recipe.
    ///
    /// The declaration identity remains stable even when `implementation`
    /// carries a not-yet-interned generic specialization. Conversion search
    /// uses this provenance to recognize a provider that recursively attempts
    /// to define itself, without committing the recipe merely to inspect it.
    pub(crate) fn source_template(&self) -> DeclRef {
        self.source_template
    }
}

/// How unique commitment will obtain the concrete implementation declaration.
enum PreparedConformanceImplementation {
    /// A non-generic implementation already has its exact declaration reference.
    Ordinary(DeclRef),
    /// A generic implementation retains a validated, uninterned argument frame.
    Generic(Box<PreparedGenericSpecialization>),
}

/// A solver-free three-way answer prepared for later durable commitment.
pub(crate) enum PreparedGroundConformanceResolution {
    Unsatisfied,
    Unique(Box<PreparedGroundConformanceWitness>),
    Ambiguous { implementations: Box<[DeclRef]> },
}

/// One viable flexible provider transaction tied to its exact parent root.
///
/// This value is constraint machinery, not conformance evidence. Committing it
/// can refine parent terms, but only a later zonked ground request may produce
/// a [`ConformanceWitnessID`].
pub(crate) struct PreparedFlexibleConformanceCandidate {
    source_implementation: DeclRef,
    transaction: Box<CandidateInferenceTransaction>,
}

/// Classification of a flexible demand at one live inference boundary.
#[allow(
    dead_code,
    reason = "future interleaved conformance inference may consume live-root provider classifications"
)]
pub(crate) enum FlexibleConformanceConstraintResolution {
    Unsatisfied,
    Unique(Box<PreparedFlexibleConformanceCandidate>),
    Ambiguous {
        candidates: Box<[PreparedFlexibleConformanceCandidate]>,
    },
    Indeterminate(ConformanceCandidateIndeterminacy),
    Poisoned,
}

/// Internal aggregate while every viable result still owns its probe transaction.
enum ProbedConformanceResolution {
    Unsatisfied,
    Unique(Box<ProbedConformanceCandidate>),
    Ambiguous {
        candidates: Box<[ProbedConformanceCandidate]>,
    },
    Indeterminate(ConformanceCandidateIndeterminacy),
    Poisoned,
}

impl ProbedConformanceResolution {
    fn from_dispositions(dispositions: Vec<ConformanceCandidateDisposition>) -> Self {
        let mut viable = Vec::new();
        let mut indeterminate = None;
        let mut poisoned = false;

        for disposition in dispositions {
            match disposition {
                ConformanceCandidateDisposition::Viable(candidate) => viable.push(*candidate),
                ConformanceCandidateDisposition::Refuted(rejection) => {
                    let _diagnostic_evidence = (rejection.implementation, rejection.reason);
                }
                ConformanceCandidateDisposition::Indeterminate(candidate) => {
                    indeterminate.get_or_insert(candidate);
                }
                ConformanceCandidateDisposition::Poisoned => poisoned = true,
            }
        }

        if poisoned {
            return Self::Poisoned;
        }
        if let Some(indeterminate) = indeterminate {
            return Self::Indeterminate(indeterminate);
        }
        match viable.len() {
            0 => Self::Unsatisfied,
            1 => Self::Unique(Box::new(
                viable
                    .pop()
                    .expect("a singleton viable set contains its candidate"),
            )),
            _ => Self::Ambiguous {
                candidates: viable.into_boxed_slice(),
            },
        }
    }

    /// Discharges every ephemeral transaction and retains only ground recipes.
    fn into_ground(
        self,
        proposition: PreparedProtocolProposition,
    ) -> Result<PreparedGroundConformanceResolution, ConformanceResolutionError> {
        match self {
            Self::Unsatisfied => Ok(PreparedGroundConformanceResolution::Unsatisfied),
            Self::Unique(candidate) => {
                let ProbedConformanceCandidate {
                    evidence,
                    transaction,
                    ..
                } = *candidate;
                drop(transaction);
                let ProbedConformanceEvidence::Ground(provider) = evidence else {
                    unreachable!("ground probing produces ground witness recipes")
                };
                Ok(PreparedGroundConformanceResolution::Unique(Box::new(
                    PreparedGroundConformanceWitness {
                        proposition,
                        source_template: provider.source_template,
                        implementation: provider.implementation,
                        requirements: provider.requirements,
                    },
                )))
            }
            Self::Ambiguous { candidates } => {
                let implementations = candidates
                    .into_vec()
                    .into_iter()
                    .map(|candidate| {
                        debug_assert!(matches!(
                            candidate.evidence,
                            ProbedConformanceEvidence::Ground(_)
                        ));
                        candidate.source_implementation
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                Ok(PreparedGroundConformanceResolution::Ambiguous { implementations })
            }
            Self::Indeterminate(indeterminacy) => Err(indeterminacy.into_public_error()),
            Self::Poisoned => Err(ConformanceResolutionError::PoisonedPrerequisite),
        }
    }

    /// Retains root-bound deltas while proving they carry no durable evidence.
    #[allow(
        dead_code,
        reason = "future interleaved conformance inference may project probes into live-root provider answers"
    )]
    fn into_flexible(
        self,
    ) -> Result<FlexibleConformanceConstraintResolution, ConformanceResolutionError> {
        let project = |candidate: ProbedConformanceCandidate| {
            let ProbedConformanceEvidence::Flexible = candidate.evidence else {
                unreachable!("flexible probing cannot prepare durable witness evidence")
            };
            PreparedFlexibleConformanceCandidate {
                source_implementation: candidate.source_implementation,
                transaction: candidate.transaction,
            }
        };
        Ok(match self {
            Self::Unsatisfied => FlexibleConformanceConstraintResolution::Unsatisfied,
            Self::Unique(candidate) => {
                FlexibleConformanceConstraintResolution::Unique(Box::new(project(*candidate)))
            }
            Self::Ambiguous { candidates } => FlexibleConformanceConstraintResolution::Ambiguous {
                candidates: candidates
                    .into_vec()
                    .into_iter()
                    .map(project)
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
            },
            Self::Indeterminate(indeterminacy) => {
                FlexibleConformanceConstraintResolution::Indeterminate(indeterminacy)
            }
            Self::Poisoned => FlexibleConformanceConstraintResolution::Poisoned,
        })
    }
}

impl ConformanceResolutionContext<'_> {
    /// Probes one template entirely inside its already-forked candidate world.
    fn probe_conformance_candidate(
        &self,
        terms: &CompileTimeTermStore,
        goal: &PreparedConformanceGoal,
        candidate: ConformanceCandidateShape,
        mut world: CandidateInferenceWorld,
    ) -> Result<ConformanceCandidateDisposition, ConformanceProbeError> {
        let implementation = candidate.source_implementation;
        let Some(pattern) = self.protocols.proposition(candidate.template.proposition()) else {
            return Ok(ConformanceCandidateDisposition::Poisoned);
        };
        if pattern.constructor() != goal.constructor {
            return Ok(Self::refuted_candidate(
                implementation,
                ConformanceCandidateRejectionReason::DifferentConstructor,
            ));
        }
        if candidate.implementation_signature.contains_error() {
            return Ok(ConformanceCandidateDisposition::Poisoned);
        }
        if pattern.arguments().len() != goal.arguments.len() {
            return Ok(Self::refuted_candidate(
                implementation,
                ConformanceCandidateRejectionReason::DifferentArgument {
                    argument_index: pattern.arguments().len().min(goal.arguments.len()),
                },
            ));
        }
        if let Some(evidence) = &goal.ground_evidence {
            if candidate.template.requirement_implementations().len()
                != evidence.requirement_contents.len()
            {
                return Ok(ConformanceCandidateDisposition::Poisoned);
            }
            if candidate
                .template
                .requirement_implementations()
                .iter()
                .zip(evidence.requirement_contents.iter())
                .any(|(mapping, expected)| mapping.requirement().content() != *expected)
            {
                return Ok(ConformanceCandidateDisposition::Poisoned);
            }
        }

        let own_signature = candidate.own_generic_signature.clone();
        let local_parameter_indexes = own_signature
            .as_ref()
            .map(|signature| {
                let mut indexes = HashMap::with_capacity(signature.parameters().len() * 2);
                for (parameter_index, parameter) in signature.parameters().iter().enumerate() {
                    let template = parameter.declaration();
                    let contextual =
                        DeclRef::new(template.content(), implementation.substitutions());
                    indexes.insert(template, parameter_index);
                    indexes.insert(contextual, parameter_index);
                }
                indexes
            })
            .unwrap_or_default();
        let mut ground_bindings = own_signature.as_ref().map_or_else(Vec::new, |signature| {
            vec![None; signature.parameters().len()]
        });

        // Capability gaps and poison are provisional until every argument has
        // had an opportunity to prove the candidate inapplicable.
        let mut provisional = None;
        for (argument_index, (pattern_argument, goal_argument)) in pattern
            .arguments()
            .iter()
            .zip(goal.arguments.iter())
            .enumerate()
        {
            let comparison = match goal_argument {
                ConformanceGoalArgument::Ground(goal_argument) => self.compare_ground_pattern(
                    pattern_argument,
                    goal_argument,
                    &local_parameter_indexes,
                    &mut ground_bindings,
                    argument_index,
                ),
                ConformanceGoalArgument::Parent(_) => {
                    self.classify_ground_argument(pattern_argument, argument_index)
                }
            };
            if let Some(disposition) = Self::observe_candidate_argument_comparison(
                &mut provisional,
                implementation,
                argument_index,
                comparison,
            ) {
                return Ok(disposition);
            }
        }
        if let Some(provisional) = provisional {
            return Ok(match provisional {
                ProvisionalCandidateFailure::Poisoned => ConformanceCandidateDisposition::Poisoned,
                ProvisionalCandidateFailure::Unsupported(capability) => {
                    ConformanceCandidateDisposition::Indeterminate(
                        ConformanceCandidateIndeterminacy::UnsupportedCapability {
                            implementation,
                            capability,
                        },
                    )
                }
            });
        }

        let origin = InferenceOrigin::candidate(
            self.declarations
                .content(implementation.content())
                .and_then(|content| {
                    self.declarations
                        .declaration_span_for_binding(content.binding())
                }),
        );
        let mut locals = HashMap::new();
        let mut requested_locals = Vec::new();
        if let Some(signature) = &own_signature {
            let normalizer = CompileTimeNormalizer::new(
                self.types,
                self.declarations,
                self.protocols,
                self.semantic_database,
                terms,
            );
            let base_environment = match normalizer.environment_for(implementation.substitutions())
            {
                Ok(environment) => environment,
                Err(source) => {
                    return Err(ConformanceProbeError::Normalization(Box::new(source)));
                }
            };
            let mut overlay = Vec::with_capacity(signature.parameters().len() * 2);
            for (parameter_index, parameter) in signature.parameters().iter().enumerate() {
                let candidate_type = match world.import_candidate_type_value(
                    self.types,
                    &normalizer,
                    &base_environment,
                    &overlay,
                    parameter.declared_type(),
                ) {
                    Ok(declared_type) => world.project_type(self.types, declared_type.term)?,
                    Err(CandidateTypeImportFailure::Unsupported) => {
                        return Ok(ConformanceCandidateDisposition::Indeterminate(
                            ConformanceCandidateIndeterminacy::UnsupportedCapability {
                                implementation,
                                capability:
                                    ConformanceResolutionCapability::GenericParameterDeclaredType {
                                        parameter_index,
                                    },
                            },
                        ));
                    }
                    Err(CandidateTypeImportFailure::Poisoned) => {
                        return Ok(ConformanceCandidateDisposition::Poisoned);
                    }
                    Err(
                        error @ (CandidateTypeImportFailure::Normalization(_)
                        | CandidateTypeImportFailure::Solver(_)),
                    ) => return Err(ConformanceProbeError::TypeImport(Box::new(error))),
                };
                let local = world.introduce_existential(
                    candidate_type,
                    SolutionPreference::Least,
                    origin,
                )?;
                let template_parameter = parameter.declaration();
                let contextual_parameter =
                    DeclRef::new(template_parameter.content(), implementation.substitutions());
                overlay.push((template_parameter, local));
                if contextual_parameter != template_parameter {
                    overlay.push((contextual_parameter, local));
                }
                locals.insert(template_parameter, local);
                locals.insert(contextual_parameter, local);
                requested_locals.push(local);
            }
        }

        // Structural matching records each provider-local substitution without
        // allocating solver structure. Only after the complete pattern has
        // matched do those authenticated ground values enter this candidate's
        // isolated world and constrain its generic telescope.
        for (parameter_index, binding) in ground_bindings.iter().enumerate() {
            let Some(binding) = binding else {
                continue;
            };
            let ground = self.import_ground_argument(&mut world, &binding.normal, None)?;
            match world.enforce_term_identity(
                self.types,
                requested_locals[parameter_index],
                ground,
                origin,
            )? {
                CandidateConstraintOutcome::Accepted => {}
                CandidateConstraintOutcome::Refuted => {
                    return Ok(Self::refuted_candidate(
                        implementation,
                        ConformanceCandidateRejectionReason::DifferentArgument {
                            argument_index: binding.argument_index,
                        },
                    ));
                }
                CandidateConstraintOutcome::Indeterminate => {
                    return Ok(ConformanceCandidateDisposition::Indeterminate(
                        ConformanceCandidateIndeterminacy::InferenceBoundary { implementation },
                    ));
                }
                CandidateConstraintOutcome::Poisoned => {
                    return Ok(ConformanceCandidateDisposition::Poisoned);
                }
            }
        }

        for (argument_index, (pattern_argument, goal_argument)) in pattern
            .arguments()
            .iter()
            .zip(goal.arguments.iter())
            .enumerate()
        {
            let local = match pattern_argument {
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(
                    parameter,
                )) => locals.get(parameter).copied(),
                _ => None,
            };
            let (left, right) = match goal_argument {
                ConformanceGoalArgument::Ground(_) => continue,
                ConformanceGoalArgument::Parent(parent) => {
                    let parent = world.import_parent_term(*parent)?;
                    let pattern = if let Some(local) = local {
                        local
                    } else {
                        self.import_ground_argument(&mut world, pattern_argument, None)?
                    };
                    (pattern, parent)
                }
            };
            match world.enforce_term_identity(self.types, left, right, origin)? {
                CandidateConstraintOutcome::Accepted => {}
                CandidateConstraintOutcome::Refuted => {
                    return Ok(Self::refuted_candidate(
                        implementation,
                        ConformanceCandidateRejectionReason::DifferentArgument { argument_index },
                    ));
                }
                CandidateConstraintOutcome::Indeterminate => {
                    return Ok(ConformanceCandidateDisposition::Indeterminate(
                        ConformanceCandidateIndeterminacy::InferenceBoundary { implementation },
                    ));
                }
                CandidateConstraintOutcome::Poisoned => {
                    return Ok(ConformanceCandidateDisposition::Poisoned);
                }
            }
        }

        if goal.ground_evidence.is_none() {
            let transaction = match world.finish(self.types)? {
                CandidateInferenceClosure::Viable(transaction) => transaction,
                CandidateInferenceClosure::Refuted => {
                    return Ok(Self::refuted_candidate(
                        implementation,
                        ConformanceCandidateRejectionReason::ContradictoryRequirements,
                    ));
                }
                CandidateInferenceClosure::Indeterminate if own_signature.is_some() => {
                    let parameters = own_signature
                        .as_ref()
                        .expect("the guarded generic signature is present")
                        .parameters()
                        .iter()
                        .map(|parameter| parameter.declaration())
                        .collect::<Vec<_>>()
                        .into_boxed_slice();
                    return Ok(Self::refuted_candidate(
                        implementation,
                        ConformanceCandidateRejectionReason::CouldNotInferGenericArguments {
                            parameters,
                        },
                    ));
                }
                CandidateInferenceClosure::Indeterminate => {
                    return Ok(ConformanceCandidateDisposition::Indeterminate(
                        ConformanceCandidateIndeterminacy::InferenceBoundary { implementation },
                    ));
                }
                CandidateInferenceClosure::Poisoned => {
                    return Ok(ConformanceCandidateDisposition::Poisoned);
                }
            };
            return Ok(ConformanceCandidateDisposition::Viable(Box::new(
                ProbedConformanceCandidate {
                    source_implementation: implementation,
                    evidence: ProbedConformanceEvidence::Flexible,
                    transaction,
                },
            )));
        }

        let (implementation_plan, transaction) = if let Some(signature) = own_signature {
            let (solved, inferred_arguments) =
                match world.solve_local_scope(self.types, &requested_locals)? {
                    CandidateLocalInferenceClosure::Solved {
                        world,
                        inferred_arguments,
                    } => (world, inferred_arguments),
                    CandidateLocalInferenceClosure::Unsolved { argument_indexes } => {
                        let parameters = argument_indexes
                            .iter()
                            .map(|index| signature.parameters()[*index].declaration())
                            .collect::<Vec<_>>()
                            .into_boxed_slice();
                        return Ok(Self::refuted_candidate(
                            implementation,
                            ConformanceCandidateRejectionReason::CouldNotInferGenericArguments {
                                parameters,
                            },
                        ));
                    }
                    CandidateLocalInferenceClosure::Refuted => {
                        return Ok(Self::refuted_candidate(
                            implementation,
                            ConformanceCandidateRejectionReason::ContradictoryRequirements,
                        ));
                    }
                    CandidateLocalInferenceClosure::Poisoned => {
                        return Ok(ConformanceCandidateDisposition::Poisoned);
                    }
                };
            let prepared = match prepare_generic_specialization_with_signature(
                SpecializationContext::new(
                    self.types,
                    self.declarations,
                    self.protocols,
                    self.semantic_database,
                    terms,
                ),
                signature.declaration(),
                &signature,
                inferred_arguments
                    .iter()
                    .copied()
                    .map(SpecializationArgument::CompileTime),
            ) {
                Ok(prepared) => prepared,
                Err(error) => {
                    return Self::specialization_failure(implementation, error);
                }
            };
            debug_assert_eq!(
                prepared.inner_content(),
                candidate
                    .implementation_signature
                    .implementation()
                    .content(),
                "the implementation header and its own generic layer select one inner content",
            );
            let transaction =
                match GroundCandidateInferenceWorld::solved(solved).finish(self.types)? {
                    CandidateInferenceClosure::Viable(transaction) => transaction,
                    CandidateInferenceClosure::Refuted => {
                        return Ok(Self::refuted_candidate(
                            implementation,
                            ConformanceCandidateRejectionReason::ContradictoryRequirements,
                        ));
                    }
                    CandidateInferenceClosure::Indeterminate => {
                        return Ok(ConformanceCandidateDisposition::Indeterminate(
                            ConformanceCandidateIndeterminacy::InferenceBoundary { implementation },
                        ));
                    }
                    CandidateInferenceClosure::Poisoned => {
                        return Ok(ConformanceCandidateDisposition::Poisoned);
                    }
                };
            (
                PreparedConformanceImplementation::Generic(Box::new(prepared)),
                transaction,
            )
        } else {
            let transaction = match GroundCandidateInferenceWorld::open(world).finish(self.types)? {
                CandidateInferenceClosure::Viable(transaction) => transaction,
                CandidateInferenceClosure::Refuted => {
                    return Ok(Self::refuted_candidate(
                        implementation,
                        ConformanceCandidateRejectionReason::ContradictoryRequirements,
                    ));
                }
                CandidateInferenceClosure::Indeterminate => {
                    return Ok(ConformanceCandidateDisposition::Indeterminate(
                        ConformanceCandidateIndeterminacy::InferenceBoundary { implementation },
                    ));
                }
                CandidateInferenceClosure::Poisoned => {
                    return Ok(ConformanceCandidateDisposition::Poisoned);
                }
            };
            (
                PreparedConformanceImplementation::Ordinary(
                    candidate.implementation_signature.implementation(),
                ),
                transaction,
            )
        };

        debug_assert!(goal.ground_evidence.is_some());
        Ok(ConformanceCandidateDisposition::Viable(Box::new(
            ProbedConformanceCandidate {
                source_implementation: implementation,
                evidence: ProbedConformanceEvidence::Ground(PreparedGroundConformanceProvider {
                    source_template: candidate.template.declaration(),
                    implementation: implementation_plan,
                    requirements: candidate
                        .template
                        .requirement_implementations()
                        .to_vec()
                        .into_boxed_slice(),
                }),
                transaction,
            },
        )))
    }

    /// Classifies one canonical goal value for read-only candidate import.
    ///
    /// A normalized type application is deliberately neutral rather than
    /// concrete. The type store nevertheless owns its exact semantic identity,
    /// so projection is the authority for admitting that application as a
    /// ground candidate term. Other compound computations remain outside this
    /// boundary until they can provide the same durable typing proof.
    fn classify_ground_argument(
        &self,
        argument: &CompileTimeNormalForm,
        argument_index: usize,
    ) -> ConformanceArgumentComparison {
        if Self::normal_form_contains_poison(argument) {
            return ConformanceArgumentComparison::Poisoned;
        }
        if self.types.project_type_normal_form(argument).is_some() {
            return ConformanceArgumentComparison::Equal;
        }
        match argument {
            CompileTimeNormalForm::Concrete(_)
            | CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(_)) => {
                ConformanceArgumentComparison::Equal
            }
            CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::IntrinsicApplication { .. }
                | NeutralCompileTimeTerm::Specialization { .. },
            ) => ConformanceArgumentComparison::Unsupported(
                ConformanceResolutionCapability::CompoundCompileTimeArgument { argument_index },
            ),
            CompileTimeNormalForm::Poisoned { .. } => ConformanceArgumentComparison::Poisoned,
        }
    }

    /// Matches one provider pattern against one durable ground argument.
    ///
    /// Provider-local rigid parameters are the only bindable leaves. Every
    /// other leaf and compound head retains exact canonical identity. Binding
    /// agreement is established here, before solver constraints, because two
    /// unequal ground compound handles are conservatively indeterminate to the
    /// general solver rather than proof of inequality.
    fn compare_ground_pattern(
        &self,
        pattern: &CompileTimeNormalForm,
        goal: &CompileTimeNormalForm,
        local_parameter_indexes: &HashMap<DeclRef, usize>,
        bindings: &mut [Option<GroundPatternBinding>],
        argument_index: usize,
    ) -> ConformanceArgumentComparison {
        if Self::normal_form_contains_poison(pattern) || Self::normal_form_contains_poison(goal) {
            return ConformanceArgumentComparison::Poisoned;
        }
        if let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) =
            pattern
        {
            if let Some(parameter_index) = local_parameter_indexes.get(parameter).copied() {
                let classification = self.classify_ground_argument(goal, argument_index);
                if classification != ConformanceArgumentComparison::Equal {
                    return classification;
                }
                let binding = &mut bindings[parameter_index];
                return match binding {
                    Some(existing) if existing.normal != *goal => {
                        ConformanceArgumentComparison::Different
                    }
                    Some(_) => ConformanceArgumentComparison::Equal,
                    empty @ None => {
                        *empty = Some(GroundPatternBinding {
                            normal: goal.clone(),
                            argument_index,
                        });
                        ConformanceArgumentComparison::Equal
                    }
                };
            }
        }

        match (pattern, goal) {
            (CompileTimeNormalForm::Concrete(pattern), CompileTimeNormalForm::Concrete(goal)) => {
                if pattern == goal {
                    ConformanceArgumentComparison::Equal
                } else {
                    ConformanceArgumentComparison::Different
                }
            }
            (
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(pattern)),
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(goal)),
            ) => {
                if pattern == goal {
                    ConformanceArgumentComparison::Equal
                } else {
                    ConformanceArgumentComparison::Different
                }
            }
            (
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                    declaration: pattern_declaration,
                    arguments: pattern_arguments,
                }),
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                    declaration: goal_declaration,
                    arguments: goal_arguments,
                }),
            ) => {
                if pattern_declaration != goal_declaration
                    || pattern_arguments.len() != goal_arguments.len()
                {
                    return ConformanceArgumentComparison::Different;
                }
                let children =
                    pattern_arguments
                        .iter()
                        .zip(goal_arguments.iter())
                        .map(|(pattern, goal)| {
                            self.compare_ground_pattern(
                                pattern,
                                goal,
                                local_parameter_indexes,
                                bindings,
                                argument_index,
                            )
                        });
                let comparison = Self::combine_argument_comparisons(children);
                if comparison == ConformanceArgumentComparison::Equal {
                    self.classify_ground_argument(goal, argument_index)
                } else {
                    comparison
                }
            }
            (
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                    intrinsic: pattern_intrinsic,
                    arguments: pattern_arguments,
                }),
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                    intrinsic: goal_intrinsic,
                    arguments: goal_arguments,
                }),
            ) => {
                if pattern_intrinsic != goal_intrinsic
                    || pattern_arguments.len() != goal_arguments.len()
                {
                    return ConformanceArgumentComparison::Different;
                }
                let children =
                    pattern_arguments
                        .iter()
                        .zip(goal_arguments.iter())
                        .map(|(pattern, goal)| {
                            self.compare_ground_pattern(
                                pattern,
                                goal,
                                local_parameter_indexes,
                                bindings,
                                argument_index,
                            )
                        });
                let comparison = Self::combine_argument_comparisons(children);
                if comparison == ConformanceArgumentComparison::Equal {
                    self.classify_ground_argument(goal, argument_index)
                } else {
                    comparison
                }
            }
            (CompileTimeNormalForm::Poisoned { .. }, _)
            | (_, CompileTimeNormalForm::Poisoned { .. }) => {
                ConformanceArgumentComparison::Poisoned
            }
            _ => ConformanceArgumentComparison::Different,
        }
    }

    /// Preserves provisional poison/capability failures while seeking a proof
    /// of inapplicability in later children.
    fn combine_argument_comparisons(
        comparisons: impl IntoIterator<Item = ConformanceArgumentComparison>,
    ) -> ConformanceArgumentComparison {
        let mut provisional = None;
        for comparison in comparisons {
            match comparison {
                ConformanceArgumentComparison::Equal => {}
                ConformanceArgumentComparison::Different => {
                    return ConformanceArgumentComparison::Different;
                }
                ConformanceArgumentComparison::Poisoned => {
                    provisional = Some(ConformanceArgumentComparison::Poisoned);
                }
                unsupported @ ConformanceArgumentComparison::Unsupported(_) => {
                    provisional.get_or_insert(unsupported);
                }
            }
        }
        provisional.unwrap_or(ConformanceArgumentComparison::Equal)
    }

    fn normal_form_contains_poison(argument: &CompileTimeNormalForm) -> bool {
        match argument {
            CompileTimeNormalForm::Concrete(_)
            | CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(_)) => false,
            CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::IntrinsicApplication { arguments, .. }
                | NeutralCompileTimeTerm::Specialization { arguments, .. },
            ) => arguments.iter().any(Self::normal_form_contains_poison),
            CompileTimeNormalForm::Poisoned { .. } => true,
        }
    }

    /// Accumulates provisional failures while allowing a later mismatch to refute.
    fn observe_candidate_argument_comparison(
        provisional: &mut Option<ProvisionalCandidateFailure>,
        implementation: DeclRef,
        argument_index: usize,
        comparison: ConformanceArgumentComparison,
    ) -> Option<ConformanceCandidateDisposition> {
        match comparison {
            ConformanceArgumentComparison::Equal => None,
            ConformanceArgumentComparison::Different => Some(Self::refuted_candidate(
                implementation,
                ConformanceCandidateRejectionReason::DifferentArgument { argument_index },
            )),
            ConformanceArgumentComparison::Poisoned => {
                *provisional = Some(ProvisionalCandidateFailure::Poisoned);
                None
            }
            ConformanceArgumentComparison::Unsupported(capability) => {
                provisional.get_or_insert(ProvisionalCandidateFailure::Unsupported(capability));
                None
            }
        }
    }

    fn import_ground_argument(
        &self,
        world: &mut CandidateInferenceWorld,
        argument: &CompileTimeNormalForm,
        expected_type: Option<CheckedTypeTerm>,
    ) -> Result<CandidateInferenceTerm, SolverError> {
        if let Some(checked_type) = self.types.project_type_normal_form(argument) {
            return world.import_type_value(self.types, checked_type);
        }
        match argument {
            CompileTimeNormalForm::Concrete(value) => {
                let term = CompileTimeTerm::Concrete(*value);
                if let Some(expected_type) = expected_type {
                    return world.import_compile_time_term(self.types, term, expected_type);
                }
                if value.as_type_value().is_some() {
                    let checked_type = self
                        .types
                        .project_type_term(term)
                        .map_err(|_| SolverError::GroundTermRequiresProof)?;
                    return world.import_type_value(self.types, checked_type);
                }
                if let Some((type_id, _, _)) = value.as_signed_integer() {
                    let checked_type = CheckedTypeTerm::new(
                        CompileTimeTerm::Concrete(ConcreteValue::type_value(type_id)),
                        type_id,
                    );
                    return world.import_compile_time_term(self.types, term, checked_type);
                }
                Err(SolverError::GroundTermRequiresProof)
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                let signature = self
                    .rigid_parameter_signature(*declaration)
                    .ok_or(SolverError::GroundTermRequiresProof)?;
                world.import_rigid_parameter(self.types, self.declarations, *declaration, signature)
            }
            CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::IntrinsicApplication { .. }
                | NeutralCompileTimeTerm::Specialization { .. },
            )
            | CompileTimeNormalForm::Poisoned { .. } => Err(SolverError::GroundTermRequiresProof),
        }
    }

    /// Recovers the immutable telescope proof for one exact rigid parameter.
    fn rigid_parameter_signature(&self, declaration: DeclRef) -> Option<GenericParameterSignature> {
        let parameter = match self.declarations.content(declaration.content())?.kind() {
            DeclContentKind::GenericParameter(parameter) => *parameter,
            _ => return None,
        };
        let generic = self
            .declarations
            .reference_to_content(parameter.generic_content());
        let record = self
            .semantic_database
            .record(SemanticQuery::GenericSignature(generic))?;
        let SemanticFact::GenericSignature(signature) = record.fact() else {
            return None;
        };
        signature
            .parameters()
            .get(parameter.ordinal())
            .copied()
            .filter(|signature| signature.declaration().content() == declaration.content())
    }

    /// Returns only a mismatch that remains certain without candidate facts.
    ///
    /// An unavailable generic parameter is a wildcard at any depth. Poison,
    /// unsupported structure, and an unknown parameter inventory are therefore
    /// conservative, but exact compound heads and non-local leaves can still
    /// prove an unrelated candidate inapplicable.
    fn unavailable_pattern_definitely_differs(
        pattern: &CompileTimeNormalForm,
        goal: &CompileTimeNormalForm,
        own_generic_parameters: Option<&[DeclRef]>,
    ) -> bool {
        if let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) =
            pattern
        {
            if own_generic_parameters.is_none_or(|parameters| parameters.contains(parameter)) {
                return false;
            }
        }

        match (pattern, goal) {
            (CompileTimeNormalForm::Poisoned { .. }, _)
            | (_, CompileTimeNormalForm::Poisoned { .. }) => false,
            (CompileTimeNormalForm::Concrete(pattern), CompileTimeNormalForm::Concrete(goal)) => {
                pattern != goal
            }
            (
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(pattern)),
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(goal)),
            ) => pattern != goal,
            (
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                    declaration: pattern_declaration,
                    arguments: pattern_arguments,
                }),
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                    declaration: goal_declaration,
                    arguments: goal_arguments,
                }),
            ) => {
                pattern_declaration != goal_declaration
                    || pattern_arguments.len() != goal_arguments.len()
                    || pattern_arguments
                        .iter()
                        .zip(goal_arguments.iter())
                        .any(|(pattern, goal)| {
                            Self::unavailable_pattern_definitely_differs(
                                pattern,
                                goal,
                                own_generic_parameters,
                            )
                        })
            }
            (
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                    intrinsic: pattern_intrinsic,
                    arguments: pattern_arguments,
                }),
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                    intrinsic: goal_intrinsic,
                    arguments: goal_arguments,
                }),
            ) => {
                pattern_intrinsic != goal_intrinsic
                    || pattern_arguments.len() != goal_arguments.len()
                    || pattern_arguments
                        .iter()
                        .zip(goal_arguments.iter())
                        .any(|(pattern, goal)| {
                            Self::unavailable_pattern_definitely_differs(
                                pattern,
                                goal,
                                own_generic_parameters,
                            )
                        })
            }
            _ => true,
        }
    }

    fn refuted_candidate(
        implementation: DeclRef,
        reason: ConformanceCandidateRejectionReason,
    ) -> ConformanceCandidateDisposition {
        ConformanceCandidateDisposition::Refuted(ConformanceCandidateRejection {
            implementation,
            reason,
        })
    }

    fn specialization_failure(
        implementation: DeclRef,
        error: GenericSpecializationError,
    ) -> Result<ConformanceCandidateDisposition, ConformanceProbeError> {
        match error {
            GenericSpecializationError::PoisonedParameterType { .. }
            | GenericSpecializationError::PoisonedArgument { .. }
            | GenericSpecializationError::PoisonedArgumentType { .. } => {
                Ok(ConformanceCandidateDisposition::Poisoned)
            }
            GenericSpecializationError::ArgumentTypeMismatch { .. } => Ok(Self::refuted_candidate(
                implementation,
                ConformanceCandidateRejectionReason::ContradictoryRequirements,
            )),
            GenericSpecializationError::ParameterTypeNormalization {
                source: CompileTimeNormalizationError::ConcreteSpecializationUnsupported { .. },
                ..
            }
            | GenericSpecializationError::ArgumentNormalization {
                source: CompileTimeNormalizationError::ConcreteSpecializationUnsupported { .. },
                ..
            }
            | GenericSpecializationError::ArgumentTypeNormalization {
                source: CompileTimeNormalizationError::ConcreteSpecializationUnsupported { .. },
                ..
            } => Ok(ConformanceCandidateDisposition::Indeterminate(
                ConformanceCandidateIndeterminacy::UnsupportedCapability {
                    implementation,
                    capability: ConformanceResolutionCapability::ConcreteSpecialization,
                },
            )),
            invariant => Err(ConformanceProbeError::Specialization(Box::new(invariant))),
        }
    }
}

impl ConformanceCommitContext<'_> {
    /// Materializes a solver-committed unique recipe into canonical durable evidence.
    fn commit_prepared_conformance(
        &mut self,
        witness: PreparedGroundConformanceWitness,
    ) -> ConformanceWitnessID {
        debug_assert!(
            self.declarations
                .contains_reference(witness.source_template),
            "a prepared witness retains its source conformance template",
        );
        let proposition = self.commit_prepared_protocol_proposition(witness.proposition);
        let implementation = match witness.implementation {
            PreparedConformanceImplementation::Ordinary(implementation) => implementation,
            PreparedConformanceImplementation::Generic(prepared) => prepared
                .commit(self.declarations)
                .expect("a validated unique conformance specialization remains committable"),
        };
        let proposition_data = self
            .protocols
            .proposition(proposition)
            .expect("a committed proposition immediately resolves");
        let proposition_substitutions = proposition_data.declaration().substitutions();
        let requirement_contents = self
            .protocols
            .constructor(proposition_data.constructor())
            .expect("a committed proposition retains its constructor")
            .requirements();
        assert_eq!(
            requirement_contents.len(),
            witness.requirements.len(),
            "a prepared provider retains one mapping per constructor requirement",
        );
        let requirements = witness
            .requirements
            .iter()
            .zip(requirement_contents.iter().copied())
            .map(|(mapping, requirement_content)| {
                assert_eq!(
                    mapping.requirement().content(),
                    requirement_content,
                    "a prepared provider retains mappings in constructor requirement order",
                );
                let requirement = DeclRef::new(requirement_content, proposition_substitutions);
                let satisfying_declaration = match mapping.provenance() {
                    RequirementImplementationProvenance::DirectMember => DeclRef::new(
                        mapping.implementation().content(),
                        implementation.substitutions(),
                    ),
                    RequirementImplementationProvenance::LexicalFallback => {
                        mapping.implementation()
                    }
                };
                RequirementImplementation::new(requirement, satisfying_declaration)
            })
            .collect();

        self.protocols
            .intern_witness(self.declarations, proposition, implementation, requirements)
            .expect("a validated unique conformance recipe forms one canonical witness")
    }

    /// Consumes one proposition plan after unique provider selection.
    fn commit_prepared_protocol_proposition(
        &mut self,
        proposition: PreparedProtocolProposition,
    ) -> ProtocolPropositionID {
        match proposition {
            PreparedProtocolProposition::Existing(proposition) => {
                assert!(
                    self.protocols.proposition(proposition).is_some(),
                    "a prepared existing proposition remains owned by this program",
                );
                proposition
            }
            PreparedProtocolProposition::Structural(proposition) => {
                let constructor = self
                    .protocols
                    .constructor(proposition.constructor)
                    .expect("a prepared structural proposition retains its constructor")
                    .clone();
                let generic_declaration = constructor.declaration();
                let generic_content = self
                    .declarations
                    .content(generic_declaration.content())
                    .expect("a protocol constructor retains generic declaration content");
                let DeclContentKind::Generic(generic) = generic_content.kind() else {
                    unreachable!("protocol constructors select generic declaration content")
                };
                let inner_content = generic.inner_content();
                let arguments = proposition.arguments;
                let substitutions = self
                    .declarations
                    .intern_substitution_environment(
                        generic_declaration,
                        arguments.clone(),
                        Box::new([]),
                    )
                    .expect("a validated structural proposition remains a valid generic frame");
                let declaration = DeclRef::new(inner_content, substitutions);

                self.protocols
                    .intern_proposition(
                        self.types,
                        self.declarations,
                        proposition.constructor,
                        declaration,
                        arguments,
                    )
                    .expect("a validated structural proposition remains internable")
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ConformanceArgumentComparison {
    Equal,
    Different,
    Poisoned,
    Unsupported(ConformanceResolutionCapability),
}

/// One exact substitution discovered while matching a provider pattern.
///
/// The source proposition argument is retained for a precise rejection reason
/// if the candidate-local solver later discovers a contradictory telescope.
#[derive(Clone)]
struct GroundPatternBinding {
    normal: CompileTimeNormalForm,
    argument_index: usize,
}

enum ProvisionalCandidateFailure {
    Poisoned,
    Unsupported(ConformanceResolutionCapability),
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};

    use super::*;

    /// Obtains the checked provider context paired with a program-owned scope.
    fn visibility_at(checked: &CheckedProgram, scope: ScopeID) -> ProviderVisibilityContext {
        checked
            .provider_visibility_context(scope)
            .expect("a conformance test scope belongs to the checked program")
    }

    #[test]
    fn ground_preparation_allocates_nothing_and_repeated_commit_is_canonical() {
        let mut checked = check(
            "interface Tagged<N: Int32> {}\n\
             implement<N: Int32> Tagged<N> for Int32 {}\n\
             implement Int32 {\n\
                 implement Tagged<4> for Int32 {}\n\
             }\n",
        );
        let conformances = conformance_implementations(&checked);
        let generic = *conformances
            .iter()
            .find(|implementation| {
                matches!(
                    checked
                        .declarations
                        .content(implementation.content())
                        .map(|content| content.kind()),
                    Some(DeclContentKind::Generic(_))
                )
            })
            .expect("the module candidate should expose one generic binder");
        let concrete = *conformances
            .iter()
            .find(|implementation| **implementation != generic)
            .expect("the nested concrete conformance should supply a ground proposition");
        let proposition = implementation_signature(&checked, concrete)
            .proposition()
            .expect("the concrete conformance should retain its proposition");
        let visibility = visibility_at(&checked, checked.module_scope());
        let environments_before = checked.declarations.substitution_environment_count();
        let witnesses_before = checked.protocols.witness_count();

        let first = checked
            .prepare_ground_conformance_resolution(visibility, proposition)
            .expect("ground preparation should select the generic template");
        let second = checked
            .prepare_ground_conformance_resolution(visibility, proposition)
            .expect("repeated preparation should remain independent");
        assert_eq!(
            checked.declarations.substitution_environment_count(),
            environments_before,
            "preparing an inferred specialization must not intern its substitution frame",
        );
        assert_eq!(
            checked.protocols.witness_count(),
            witnesses_before,
            "preparing a witness recipe must not allocate durable evidence",
        );

        let first = unique_ground_recipe(first);
        let second = unique_ground_recipe(second);
        let first_witness = checked.commit_prepared_ground_conformance(first);
        let environments_after_first = checked.declarations.substitution_environment_count();
        assert!(
            environments_after_first > environments_before,
            "committing the generic recipe should materialize its specialization frame",
        );
        let second_witness = checked.commit_prepared_ground_conformance(second);

        assert_eq!(first_witness, second_witness);
        assert_eq!(
            checked.declarations.substitution_environment_count(),
            environments_after_first,
            "the second commit must reuse the canonical specialization frame",
        );
        assert_eq!(checked.protocols.witness_count(), witnesses_before + 1);
    }

    #[test]
    fn poison_from_a_different_protocol_constructor_is_irrelevant() {
        let checked = check(
            "interface Left {}\n\
             interface Right {}\n\
             implement Left for Int32 {}\n\
             implement Right for Int32 {}\n",
        );
        let conformances = conformance_implementations(&checked);
        let left = conformances[0];
        let right = conformances[1];
        let left_proposition = implementation_signature(&checked, left)
            .proposition()
            .expect("Left should retain a proposition");
        let right_proposition = implementation_signature(&checked, right)
            .proposition()
            .expect("Right should retain a proposition");
        let left_constructor = checked
            .protocols
            .proposition(left_proposition)
            .expect("Left's proposition should resolve")
            .constructor();
        assert_ne!(
            left_constructor,
            checked
                .protocols
                .proposition(right_proposition)
                .expect("Right's proposition should resolve")
                .constructor()
        );
        let goal = checked
            .conformance_resolution_context()
            .prepare_ground_conformance_goal(
                visibility_at(&checked, checked.module_scope()),
                left_proposition,
            )
            .expect("Left should form a ground conformance goal");

        assert!(matches!(
            checked
                .conformance_resolution_context()
                .classify_unavailable_candidate(
                    right,
                    Some(right_proposition),
                    Some(&[]),
                    &goal,
                    true,
                ),
            ConformanceCandidateDisposition::Refuted(ConformanceCandidateRejection {
                reason: ConformanceCandidateRejectionReason::DifferentConstructor,
                ..
            })
        ));
    }

    #[test]
    fn unavailable_atomic_mismatch_does_not_suppress_a_unique_candidate() {
        let checked = check(
            "interface Tagged<N: Int32> {}\n\
             implement Tagged<1> for Unit {}\n\
             implement Tagged<2> for Unit {}\n",
        );
        let conformances = conformance_implementations(&checked);
        let selected = conformances[0];
        let unavailable = conformances[1];
        let selected_proposition = implementation_signature(&checked, selected)
            .proposition()
            .expect("the selected candidate should retain its proposition");
        let unavailable_proposition = implementation_signature(&checked, unavailable)
            .proposition()
            .expect("the unavailable candidate should retain its header proposition");
        let goal = checked
            .conformance_resolution_context()
            .prepare_ground_conformance_goal(
                visibility_at(&checked, checked.module_scope()),
                selected_proposition,
            )
            .expect("the selected proposition should form a ground goal");

        for poisoned in [true, false] {
            let GatheredConformanceCandidate::Ready(candidate) = checked
                .conformance_resolution_context()
                .gather_conformance_candidate(selected)
            else {
                panic!("the selected candidate should retain a complete template")
            };
            let mut solver = Solver::new(&checked.types);
            let mut root = solver
                .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
                .expect("the focused aggregate should own one fresh root");
            let child = solver
                .fork_candidate_world(&checked.types, &root)
                .expect("the selected candidate should fork unchanged state");
            let viable = checked
                .conformance_resolution_context()
                .probe_conformance_candidate(&CompileTimeTermStore::new(), &goal, *candidate, child)
                .expect("the selected candidate probe should complete");
            assert!(matches!(viable, ConformanceCandidateDisposition::Viable(_)));
            let unavailable = checked
                .conformance_resolution_context()
                .classify_unavailable_candidate(
                    unavailable,
                    Some(unavailable_proposition),
                    Some(&[]),
                    &goal,
                    poisoned,
                );
            assert!(matches!(
                unavailable,
                ConformanceCandidateDisposition::Refuted(ConformanceCandidateRejection {
                    reason: ConformanceCandidateRejectionReason::DifferentArgument {
                        argument_index: 1,
                    },
                    ..
                })
            ));
            assert!(matches!(
                ProbedConformanceResolution::from_dispositions(vec![viable, unavailable])
                    .into_ground(PreparedProtocolProposition::Existing(selected_proposition))
                    .expect("a refuted unavailable candidate should not suppress selection"),
                PreparedGroundConformanceResolution::Unique(_)
            ));
            solver
                .abandon_inference_root(&mut root)
                .expect("projecting the ground recipe should discard every child transaction");
        }
    }

    #[test]
    fn unavailable_own_generic_argument_remains_a_possible_overlap() {
        let checked = check(
            "interface Tagged<N: Int32> {}\n\
             implement<N: Int32> Tagged<N> for Unit {}\n\
             implement Unit { implement Tagged<2> for Unit {} }\n",
        );
        let conformances = conformance_implementations(&checked);
        let generic = *conformances
            .iter()
            .find(|implementation| {
                !implementation_signature(&checked, **implementation)
                    .parameters()
                    .is_empty()
            })
            .expect("one candidate should abstract over Tagged's argument");
        let concrete = *conformances
            .iter()
            .find(|implementation| **implementation != generic)
            .expect("one nested candidate should provide a ground request");
        let generic_signature_record = checked
            .semantic_database
            .record(SemanticQuery::GenericSignature(generic))
            .expect("the generic candidate should retain its telescope");
        let SemanticFact::GenericSignature(generic_signature) = generic_signature_record.fact()
        else {
            panic!("the generic query should retain its matching fact")
        };
        let generic_parameters = generic_signature
            .parameters()
            .iter()
            .map(|parameter| parameter.declaration())
            .collect::<Vec<_>>();
        let generic_proposition = implementation_signature(&checked, generic)
            .proposition()
            .expect("the generic header should retain its proposition shape");
        let concrete_proposition = implementation_signature(&checked, concrete)
            .proposition()
            .expect("the concrete header should retain its proposition");
        let goal = checked
            .conformance_resolution_context()
            .prepare_ground_conformance_goal(
                visibility_at(&checked, checked.module_scope()),
                concrete_proposition,
            )
            .expect("the concrete proposition should form a ground goal");

        assert!(matches!(
            checked
                .conformance_resolution_context()
                .classify_unavailable_candidate(
                    generic,
                    Some(generic_proposition),
                    Some(&generic_parameters),
                    &goal,
                    true,
                ),
            ConformanceCandidateDisposition::Poisoned
        ));
    }

    #[test]
    fn a_later_mismatch_refutes_an_earlier_capability_gap() {
        let checked = check(
            "interface Pair<N: Int32> {}\n\
             implement Pair<1> for Int32 {}\n",
        );
        let implementation = conformance_implementations(&checked)[0];
        let mut provisional = None;
        assert!(
            ConformanceResolutionContext::observe_candidate_argument_comparison(
                &mut provisional,
                implementation,
                0,
                ConformanceArgumentComparison::Unsupported(
                    ConformanceResolutionCapability::CompoundCompileTimeArgument {
                        argument_index: 0
                    },
                ),
            )
            .is_none()
        );
        let disposition = ConformanceResolutionContext::observe_candidate_argument_comparison(
            &mut provisional,
            implementation,
            1,
            ConformanceArgumentComparison::Different,
        );

        assert!(matches!(
            disposition,
            Some(ConformanceCandidateDisposition::Refuted(
                ConformanceCandidateRejection {
                    reason: ConformanceCandidateRejectionReason::DifferentArgument {
                        argument_index: 1,
                    },
                    ..
                }
            ))
        ));
    }

    #[test]
    fn solver_ownership_failure_is_not_candidate_indeterminacy() {
        let checked = check(
            "interface Marker {}\n\
             implement Marker for Int32 {}\n",
        );
        let implementation = conformance_implementations(&checked)[0];
        let proposition = implementation_signature(&checked, implementation)
            .proposition()
            .expect("the conformance should retain its proposition");
        let goal = checked
            .conformance_resolution_context()
            .prepare_ground_conformance_goal(
                visibility_at(&checked, checked.module_scope()),
                proposition,
            )
            .expect("the conformance should form a ground goal");
        let context = checked.conformance_resolution_context();
        let candidates = context
            .gather_visible_conformance_candidates(goal.visibility)
            .expect("the checked visibility scope should remain valid");
        let foreign_types = crate::TypeStore::new(crate::SemanticProgramID::fresh());
        let mut foreign_solver = Solver::new(&foreign_types);
        let mut foreign_root = foreign_solver
            .begin_inference_root(&foreign_types, None, InferenceRootBoundary::Synthetic)
            .expect("the foreign solver should own its own coherent root");

        assert!(matches!(
            context.probe_visible_conformance_candidates(
                &CompileTimeTermStore::new(),
                &foreign_solver,
                &foreign_root,
                &goal,
                candidates,
            ),
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));

        foreign_solver
            .abandon_inference_root(&mut foreign_root)
            .expect("the rejected cross-program probe must leave its foreign root unchanged");
    }

    #[test]
    fn telescope_capability_and_environment_invariant_keep_distinct_taxonomy() {
        let checked = check(
            "interface Marker {}\n\
             implement Marker for Int32 {}\n",
        );
        let implementation = conformance_implementations(&checked)[0];
        let capability = ConformanceCandidateIndeterminacy::UnsupportedCapability {
            implementation,
            capability: ConformanceResolutionCapability::GenericParameterDeclaredType {
                parameter_index: 2,
            },
        }
        .into_public_error();
        assert_eq!(
            capability,
            ConformanceResolutionError::UnsupportedCapability {
                capability: ConformanceResolutionCapability::GenericParameterDeclaredType {
                    parameter_index: 2,
                },
            }
        );

        let invariant = ConformanceProbeError::Normalization(Box::new(
            CompileTimeNormalizationError::ForeignEnvironment {
                environment: crate::SubstitutionEnvironmentID::new(
                    crate::SemanticProgramID::fresh(),
                    0,
                ),
            },
        ))
        .into_public_error(implementation);
        assert!(matches!(
            invariant,
            ConformanceResolutionError::CompilerInvariant { .. }
        ));
    }

    #[test]
    fn flexible_goal_ownership_is_validated_before_an_empty_inventory() {
        let checked = check("interface Marker {}\n");
        assert!(
            checked
                .declarations
                .conformance_implementation_bindings_in_scope(checked.module_scope())
                .is_empty(),
            "the adversarial fixture must have no candidate that could incidentally validate an argument",
        );
        let crate::NameLookup::Unique(marker) = checked
            .declarations
            .lookup(checked.module_scope(), "Marker")
        else {
            panic!("Marker should resolve to its interface declaration")
        };
        let constructor = checked
            .protocols
            .constructor_for_declaration(marker.declaration())
            .expect("the checked interface should retain its constructor");

        let mut provider_solver = Solver::new(&checked.types);
        let mut provider_root = provider_solver
            .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
            .expect("the provider should own one open root");
        let mut foreign_solver = Solver::new(&checked.types);
        let mut foreign_root = foreign_solver
            .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
            .expect("the foreign controller should own a distinct root");
        let foreign_argument = foreign_solver
            .import_type_value(&checked.types, &foreign_root, checked.types.unit())
            .expect("the foreign root should own a valid type value");

        let foreign_root_result = checked.provide_flexible_conformance_constraints(
            &CompileTimeTermStore::new(),
            &provider_solver,
            &foreign_root,
            FlexibleConformanceGoal::new(
                visibility_at(&checked, checked.module_scope()),
                constructor,
                [foreign_argument],
            ),
        );
        assert!(matches!(
            foreign_root_result,
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));

        let foreign_argument_result = checked.provide_flexible_conformance_constraints(
            &CompileTimeTermStore::new(),
            &provider_solver,
            &provider_root,
            FlexibleConformanceGoal::new(
                visibility_at(&checked, checked.module_scope()),
                constructor,
                [foreign_argument],
            ),
        );
        assert!(matches!(
            foreign_argument_result,
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));

        let foreign_types = crate::TypeStore::new(crate::SemanticProgramID::fresh());
        let mut foreign_program_solver = Solver::new(&foreign_types);
        let mut foreign_program_root = foreign_program_solver
            .begin_inference_root(&foreign_types, None, InferenceRootBoundary::Synthetic)
            .expect("the foreign program should own one internally coherent root");
        let foreign_program_argument = foreign_program_solver
            .import_type_value(&foreign_types, &foreign_program_root, foreign_types.unit())
            .expect("the foreign program should own one internally coherent argument");
        let foreign_program_result = checked.provide_flexible_conformance_constraints(
            &CompileTimeTermStore::new(),
            &foreign_program_solver,
            &foreign_program_root,
            FlexibleConformanceGoal::new(
                visibility_at(&checked, checked.module_scope()),
                constructor,
                [foreign_program_argument],
            ),
        );
        assert!(matches!(
            foreign_program_result,
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));

        let foreign_constructor = crate::ProtocolConstructorID::new(
            crate::SemanticProgramID::fresh(),
            constructor.index(),
        );
        let foreign_constructor_result = checked.provide_flexible_conformance_constraints(
            &CompileTimeTermStore::new(),
            &provider_solver,
            &provider_root,
            FlexibleConformanceGoal::new(
                visibility_at(&checked, checked.module_scope()),
                foreign_constructor,
                [],
            ),
        );
        assert!(matches!(
            foreign_constructor_result,
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));

        let wrong_arity_result = checked.provide_flexible_conformance_constraints(
            &CompileTimeTermStore::new(),
            &provider_solver,
            &provider_root,
            FlexibleConformanceGoal::new(
                visibility_at(&checked, checked.module_scope()),
                constructor,
                [],
            ),
        );
        assert!(matches!(
            wrong_arity_result,
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));

        let int32_type = provider_solver
            .import_checked_type(&checked.types, &provider_root, checked.types.int32())
            .expect("the provider should import the deliberately wrong declared type");
        let wrong_typed_argument = provider_solver
            .introduce_existential(
                &provider_root,
                int32_type,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .expect("the provider should own the deliberately wrong-typed argument");
        let provider_snapshot = provider_solver
            .snapshot_open_world(&provider_root)
            .expect("the provider root should be snapshot-able");
        let wrong_type_result = checked.provide_flexible_conformance_constraints(
            &CompileTimeTermStore::new(),
            &provider_solver,
            &provider_root,
            FlexibleConformanceGoal::new(
                visibility_at(&checked, checked.module_scope()),
                constructor,
                [wrong_typed_argument],
            ),
        );
        assert!(matches!(
            wrong_type_result,
            Err(ConformanceResolutionError::CompilerInvariant { .. })
        ));
        assert_eq!(
            provider_solver.snapshot_open_world(&provider_root).unwrap(),
            provider_snapshot,
            "validating a malformed telescope must leave the parent world exact",
        );

        foreign_solver
            .abandon_inference_root(&mut foreign_root)
            .expect("failed provider requests must leave the foreign root unchanged");
        foreign_program_solver
            .abandon_inference_root(&mut foreign_program_root)
            .expect("the rejected cross-program request must leave its root unchanged");
        provider_solver
            .abandon_inference_root(&mut provider_root)
            .expect("failed provider requests must leave the provider root unchanged");
    }

    #[test]
    fn flexible_goal_validation_follows_a_dependent_constructor_telescope() {
        let checked = check("interface Tagged<T: Type, N: T> {}\n");
        let crate::NameLookup::Unique(tagged) = checked
            .declarations
            .lookup(checked.module_scope(), "Tagged")
        else {
            panic!("Tagged should resolve to its interface declaration")
        };
        let constructor = checked
            .protocols
            .constructor_for_declaration(tagged.declaration())
            .expect("the dependent interface should retain its constructor");
        let mut solver = Solver::new(&checked.types);
        let mut root = solver
            .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
            .expect("the provider should own one open root");
        let subject = solver
            .import_type_value(&checked.types, &root, checked.types.unit())
            .expect("This should be a type-valued argument");
        let element_type = solver
            .import_type_value(&checked.types, &root, checked.types.int32())
            .expect("T should be a type-valued argument");
        let int32_type = solver
            .import_checked_type(&checked.types, &root, checked.types.int32())
            .expect("the dependent value should have type Int32");
        let value = solver
            .introduce_existential(
                &root,
                int32_type,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .expect("N should be a flexible value of the preceding T argument");
        let snapshot = solver
            .snapshot_open_world(&root)
            .expect("the dependent provider root should be snapshot-able");

        let resolution = checked
            .provide_flexible_conformance_constraints(
                &CompileTimeTermStore::new(),
                &solver,
                &root,
                FlexibleConformanceGoal::new(
                    visibility_at(&checked, checked.module_scope()),
                    constructor,
                    [subject, element_type, value],
                ),
            )
            .expect("the dependent telescope is well formed even without a provider");
        assert!(matches!(
            resolution,
            FlexibleConformanceConstraintResolution::Unsatisfied
        ));
        assert_eq!(solver.snapshot_open_world(&root).unwrap(), snapshot);

        solver
            .abandon_inference_root(&mut root)
            .expect("validation should leave the root open and unchanged");
    }

    #[test]
    fn post_solve_specialization_failures_preserve_their_semantic_taxonomy() {
        let checked = check(
            "interface Marker {}\n\
             implement Marker for Int32 {}\n",
        );
        let implementation = conformance_implementations(&checked)[0];
        let foreign_environment =
            crate::SubstitutionEnvironmentID::new(crate::SemanticProgramID::fresh(), 0);
        let invariant_failures = [
            GenericSpecializationError::ForeignDeclaration {
                declaration: implementation,
            },
            GenericSpecializationError::WrongArgumentCount {
                generic: implementation,
                expected: 1,
                actual: 0,
            },
            GenericSpecializationError::EnvironmentNormalization {
                generic: implementation,
                source: CompileTimeNormalizationError::ForeignEnvironment {
                    environment: foreign_environment,
                },
            },
            GenericSpecializationError::ArgumentNormalization {
                generic: implementation,
                parameter: implementation,
                argument_index: 0,
                source: CompileTimeNormalizationError::ForeignDeclaration {
                    declaration: implementation,
                },
            },
            GenericSpecializationError::RuntimeOnlyArgument {
                generic: implementation,
                parameter: implementation,
                argument_index: 0,
                checked_type: checked.types.int32(),
            },
        ];
        for failure in invariant_failures {
            let Err(error) =
                ConformanceResolutionContext::specialization_failure(implementation, failure)
            else {
                panic!("a post-solve structural or ownership failure must remain an invariant")
            };
            assert!(matches!(
                error.into_public_error(implementation),
                ConformanceResolutionError::CompilerInvariant { .. }
            ));
        }

        let capability = ConformanceResolutionContext::specialization_failure(
            implementation,
            GenericSpecializationError::ArgumentNormalization {
                generic: implementation,
                parameter: implementation,
                argument_index: 0,
                source: CompileTimeNormalizationError::ConcreteSpecializationUnsupported {
                    declaration: implementation,
                },
            },
        )
        .expect("the one explicit normalization capability gap should remain unsupported");
        assert!(matches!(
            capability,
            ConformanceCandidateDisposition::Indeterminate(
                ConformanceCandidateIndeterminacy::UnsupportedCapability {
                    capability: ConformanceResolutionCapability::ConcreteSpecialization,
                    ..
                }
            )
        ));

        let mismatch = ConformanceResolutionContext::specialization_failure(
            implementation,
            GenericSpecializationError::ArgumentTypeMismatch {
                generic: implementation,
                parameter: implementation,
                argument_index: 0,
                expected: CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                    checked.types.int32().type_id(),
                )),
                actual: CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                    checked.types.unit().type_id(),
                )),
            },
        )
        .expect("a proved type mismatch should refute only this candidate");
        assert!(matches!(
            mismatch,
            ConformanceCandidateDisposition::Refuted(ConformanceCandidateRejection {
                reason: ConformanceCandidateRejectionReason::ContradictoryRequirements,
                ..
            })
        ));

        let poison = ConformanceResolutionContext::specialization_failure(
            implementation,
            GenericSpecializationError::PoisonedArgument {
                generic: implementation,
                parameter: implementation,
                argument_index: 0,
                type_id: checked.types.int32().type_id(),
            },
        )
        .expect("recovery knowledge should remain poison rather than an invariant");
        assert!(matches!(poison, ConformanceCandidateDisposition::Poisoned));
    }

    #[test]
    fn structural_unique_preparation_is_inert_and_commit_is_canonical() {
        let mut checked = check(
            "interface Identity { func identity(this) -> This }\n\
             implement<T: Type> Identity for T {\n\
                 func identity(this) -> T { return this }\n\
             }\n",
        );
        let constructor = protocol_constructor_named(&checked, "Identity");
        let visibility = visibility_at(&checked, checked.module_scope());
        let terms = CompileTimeTermStore::new();
        let arguments = [CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
            checked.types.unit().type_id(),
        ))];
        let before = durable_resolution_counts(&checked);

        let first = checked
            .prepare_structural_conformance_resolution(
                &terms,
                visibility,
                StructuralProtocolProposition::new(constructor, arguments.clone()),
            )
            .expect("the generic Identity template should apply to Unit");
        let second = checked
            .prepare_structural_conformance_resolution(
                &terms,
                visibility,
                StructuralProtocolProposition::new(constructor, arguments),
            )
            .expect("repeated structural preparation should remain independent");
        assert_eq!(
            durable_resolution_counts(&checked),
            before,
            "unique structural preparation must not publish any durable identity",
        );

        let first_witness = checked.commit_prepared_ground_conformance(unique_ground_recipe(first));
        let after_first = durable_resolution_counts(&checked);
        assert!(after_first.0 > before.0);
        assert_eq!(after_first.1, before.1 + 1);
        assert_eq!(after_first.2, before.2 + 1);
        let second_witness =
            checked.commit_prepared_ground_conformance(unique_ground_recipe(second));
        assert_eq!(first_witness, second_witness);
        assert_eq!(durable_resolution_counts(&checked), after_first);

        let witness = checked.protocols.witness(first_witness).unwrap();
        let proposition = checked
            .protocols
            .proposition(witness.proposition())
            .unwrap();
        let [mapping] = witness.requirement_implementations() else {
            panic!("Identity should retain one requirement mapping")
        };
        assert_eq!(
            mapping.requirement().substitutions(),
            proposition.declaration().substitutions(),
            "the selected proposition frame must contextualize its requirement reference",
        );
        assert_eq!(
            mapping.implementation().substitutions(),
            witness.implementation().substitutions(),
            "a direct member must inherit the selected implementation frame",
        );
    }

    #[test]
    fn structural_unsatisfied_and_ambiguous_preparation_are_inert() {
        let unsatisfied = check("interface Marker {}\n");
        let constructor = protocol_constructor_named(&unsatisfied, "Marker");
        let terms = CompileTimeTermStore::new();
        let before = durable_resolution_counts(&unsatisfied);
        let unsatisfied_scope = unsatisfied.module_scope();
        let result = unsatisfied
            .prepare_structural_conformance_resolution(
                &terms,
                visibility_at(&unsatisfied, unsatisfied_scope),
                StructuralProtocolProposition::new(
                    constructor,
                    [CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                        unsatisfied.types.unit().type_id(),
                    ))],
                ),
            )
            .expect("absence should produce a language-level resolution");
        assert!(matches!(
            result,
            PreparedGroundConformanceResolution::Unsatisfied
        ));
        assert_eq!(durable_resolution_counts(&unsatisfied), before);

        let ambiguous = check(
            "interface Marker {}\n\
             implement<T: Type> Marker for T {}\n\
             implement<U: Type> Marker for U {}\n",
        );
        let constructor = protocol_constructor_named(&ambiguous, "Marker");
        let before = durable_resolution_counts(&ambiguous);
        let ambiguous_scope = ambiguous.module_scope();
        let result = ambiguous
            .prepare_structural_conformance_resolution(
                &terms,
                visibility_at(&ambiguous, ambiguous_scope),
                StructuralProtocolProposition::new(
                    constructor,
                    [CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                        ambiguous.types.unit().type_id(),
                    ))],
                ),
            )
            .expect("overlap should produce a language-level resolution");
        let PreparedGroundConformanceResolution::Ambiguous { implementations } = result else {
            panic!("the two generic templates should remain ambiguous")
        };
        assert_eq!(implementations.len(), 2);
        assert_eq!(durable_resolution_counts(&ambiguous), before);
    }

    #[test]
    fn existing_and_structural_ground_paths_commit_the_same_witness() {
        let mut checked = check(
            "interface Marker {}\n\
             implement<T: Type> Marker for T {}\n\
             implement Unit { implement Marker for Unit {} }\n",
        );
        let conformances = conformance_implementations(&checked);
        let concrete = *conformances
            .iter()
            .find(|implementation| {
                implementation_signature(&checked, **implementation)
                    .parameters()
                    .is_empty()
            })
            .expect("the nested implementation should supply an existing proposition");
        let proposition = implementation_signature(&checked, concrete)
            .proposition()
            .expect("the concrete header should retain its proposition");
        let proposition_data = checked.protocols.proposition(proposition).unwrap();
        let constructor = proposition_data.constructor();
        let arguments = proposition_data.arguments().to_vec().into_boxed_slice();
        let visibility = visibility_at(&checked, checked.module_scope());
        let terms = CompileTimeTermStore::new();
        let before = durable_resolution_counts(&checked);

        let existing = checked
            .prepare_ground_conformance_resolution(visibility, proposition)
            .expect("the existing proposition should select the generic template");
        let structural = checked
            .prepare_structural_conformance_resolution(
                &terms,
                visibility,
                StructuralProtocolProposition::new(constructor, arguments),
            )
            .expect("the same structural proposition should select the same template");
        assert_eq!(durable_resolution_counts(&checked), before);

        let existing = checked.commit_prepared_ground_conformance(unique_ground_recipe(existing));
        let structural =
            checked.commit_prepared_ground_conformance(unique_ground_recipe(structural));
        assert_eq!(existing, structural);
        assert_eq!(
            checked.protocols.witness(existing).unwrap().proposition(),
            proposition,
        );
    }

    #[test]
    fn semantic_checker_demands_visible_facts_before_structural_probing() {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the checker fixture");
        let source_id = sources.add_source(
            "checker-conformance-provider-test.lace",
            "implement<T: Type> Marker for T {}\n\
             interface Marker {}\n",
        );
        let source = sources.source(source_id).expect("test source should exist");
        let span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("test source should form one span");
        let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
            .expect("test source should parse");
        let mut checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        checker.index_declarations(0, 0, module.declarations());

        let constructor = checker.indexed_interfaces[0].constructor;
        let implementation = checker
            .declarations
            .reference_to_content(checker.indexed_implementations[0].exposed_content);
        for query in [
            SemanticQuery::ImplementationSignature(implementation),
            SemanticQuery::GenericSignature(implementation),
            SemanticQuery::ConformanceTemplate(implementation),
        ] {
            assert!(
                checker.semantic_database.record(query).is_none(),
                "the bridge fixture should begin before whole-module root checking",
            );
        }
        let propositions_before = checker.protocols.proposition_count();
        let witnesses_before = checker.protocols.witness_count();
        let visibility = checker.provider_visibility_context(checker.declarations.module_scope());
        let unit = checker.types.unit().type_id();

        let prepared = checker
            .prepare_structural_conformance_resolution(
                None,
                visibility,
                StructuralProtocolProposition::new(
                    constructor,
                    [CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                        unit,
                    ))],
                ),
            )
            .expect("the cold checker bridge should find the later interface and generic provider");
        for query in [
            SemanticQuery::ImplementationSignature(implementation),
            SemanticQuery::GenericSignature(implementation),
            SemanticQuery::ConformanceTemplate(implementation),
        ] {
            assert!(
                checker.semantic_database.record(query).is_some(),
                "all candidate shapes must be immutable before probing starts",
            );
        }
        assert_eq!(
            checker.protocols.proposition_count(),
            propositions_before + 1,
            "demanding the generic header publishes only its declaration-level pattern",
        );
        assert_eq!(
            checker.protocols.witness_count(),
            witnesses_before,
            "preparation must not publish evidence for the requested proposition",
        );

        checker.commit_prepared_ground_conformance(unique_ground_recipe(prepared));
        assert_eq!(
            checker.protocols.proposition_count(),
            propositions_before + 2,
            "selected commitment publishes the requested ground proposition",
        );
        assert_eq!(checker.protocols.witness_count(), witnesses_before + 1);
    }

    #[test]
    fn preflight_makes_ordered_and_rejected_structural_probes_inventory_inert() {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the preflight fixture");
        let source_id = sources.add_source(
            "cold-conversion-preflight-test.lace",
            "implement ConvertsTo<Int> for Int32 {}\n\
             implement ConvertsTo<Int32> for Int {}\n\
             interface ConvertsTo<Destination: Type> {}\n",
        );
        let source = sources.source(source_id).expect("test source should exist");
        let span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("test source should form one span");
        let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
            .expect("test source should parse");
        let mut checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        checker.index_declarations(0, 0, module.declarations());

        let constructor = checker.indexed_interfaces[0].constructor;
        let implementations = checker
            .indexed_implementations
            .iter()
            .map(|implementation| {
                checker
                    .declarations
                    .reference_to_content(implementation.exposed_content)
            })
            .collect::<Vec<_>>();
        let visibility = checker.provider_visibility_context(checker.declarations.module_scope());
        assert!(checker
            .semantic_database
            .record(SemanticQuery::ProtocolSignature(constructor))
            .is_none());
        for implementation in &implementations {
            assert!(checker
                .semantic_database
                .record(SemanticQuery::ImplementationSignature(*implementation))
                .is_none());
            assert!(checker
                .semantic_database
                .record(SemanticQuery::ConformanceTemplate(*implementation))
                .is_none());
        }

        checker
            .demand_structural_conformance_facts(None, visibility, constructor)
            .expect("the cold preflight should demand every visible conversion-provider fact");
        let semantic_snapshot = checker.semantic_database.clone();
        let proposition_count = checker.protocols.proposition_count();
        let witness_count = checker.protocols.witness_count();
        let int32 = checker.types.int32().type_id();
        let int = checker.types.int().type_id();
        let unit = checker.types.unit().type_id();
        let request = |source, destination| {
            StructuralProtocolProposition::new(
                constructor,
                [
                    CompileTimeNormalForm::Concrete(ConcreteValue::type_value(source)),
                    CompileTimeNormalForm::Concrete(ConcreteValue::type_value(destination)),
                ],
            )
        };

        for (proposition, expect_unique) in [
            (request(int32, int), true),
            (request(unit, int), false),
            (request(int, int32), true),
        ] {
            let prepared = checker
                .prepare_structural_conformance_resolution_from_demanded_facts(
                    visibility,
                    proposition,
                )
                .expect("a preflighted structural request should remain decidable");
            assert_eq!(
                matches!(prepared, PreparedGroundConformanceResolution::Unique(_)),
                expect_unique,
                "moving the viable provider before or after a rejected candidate must preserve the answer",
            );
            assert_eq!(
                checker.semantic_database, semantic_snapshot,
                "candidate order and rejection must not demand shared semantic facts",
            );
            assert_eq!(checker.protocols.proposition_count(), proposition_count);
            assert_eq!(checker.protocols.witness_count(), witness_count);
        }
    }

    #[test]
    fn flexible_candidate_contradiction_preserves_the_exact_parent_world() {
        let checked = check(
            "interface Marker {}\n\
             implement Marker for Int32 {}\n",
        );
        let [binding] = checked
            .declarations
            .conformance_implementation_bindings_in_scope(checked.module_scope())
        else {
            panic!("the fixture should contain one visible conformance");
        };
        let implementation = checked.declarations.reference_to_content(
            checked
                .declarations
                .binding(*binding)
                .expect("the conformance binding should remain indexed")
                .outermost_content(),
        );
        let record = checked
            .semantic_database
            .record(SemanticQuery::ImplementationSignature(implementation))
            .expect("the implementation header should be cached");
        let SemanticFact::ImplementationSignature(header) = record.fact() else {
            panic!("the implementation query should retain its header");
        };
        let proposition = checked
            .protocols
            .proposition(
                header
                    .proposition()
                    .expect("the conformance header should retain its proposition"),
            )
            .expect("the conformance proposition should remain interned");

        let mut solver = Solver::new(&checked.types);
        let mut root = solver
            .begin_inference_root(&checked.types, None, InferenceRootBoundary::Synthetic)
            .expect("the provider test should own one synthetic root");
        let declared_type = solver
            .import_checked_type(&checked.types, &root, checked.types.type_classifier())
            .expect("the outer question should range over types");
        let outer = solver
            .introduce_existential(
                &root,
                declared_type,
                SolutionPreference::Least,
                InferenceOrigin::candidate(None),
            )
            .expect("the outer type question should be well formed");
        let unit = solver
            .import_type_value(&checked.types, &root, checked.types.unit())
            .expect("Unit should import as a parent-owned type value");
        let _ = solver
            .enforce_type_convertibility(
                &checked.types,
                &root,
                outer,
                unit,
                InferenceOrigin::candidate(None),
            )
            .expect("the parent should retain the provisional upper bound");
        let parent_before = solver
            .snapshot_open_world(&root)
            .expect("the open parent should be snapshot-able");

        let prepared = checked
            .provide_flexible_conformance_constraints(
                &CompileTimeTermStore::new(),
                &solver,
                &root,
                FlexibleConformanceGoal::new(
                    visibility_at(&checked, checked.module_scope()),
                    proposition.constructor(),
                    [outer],
                ),
            )
            .expect("the flexible provider should classify the candidate");
        assert!(matches!(
            prepared,
            FlexibleConformanceConstraintResolution::Unsatisfied
        ));
        assert_eq!(
            solver.snapshot_open_world(&root).unwrap(),
            parent_before,
            "a contradictory candidate must leave every parent allocation and constraint unchanged",
        );
        assert_eq!(checked.protocols.witness_count(), 0);

        solver
            .abandon_inference_root(&mut root)
            .expect("the unchanged provider root should remain abandonable");
    }

    fn unique_ground_recipe(
        prepared: PreparedGroundConformanceResolution,
    ) -> PreparedGroundConformanceWitness {
        let PreparedGroundConformanceResolution::Unique(recipe) = prepared else {
            panic!("the fixture should prepare exactly one ground witness recipe")
        };
        *recipe
    }

    fn durable_resolution_counts(checked: &CheckedProgram) -> (usize, usize, usize) {
        (
            checked.declarations.substitution_environment_count(),
            checked.protocols.proposition_count(),
            checked.protocols.witness_count(),
        )
    }

    fn protocol_constructor_named(checked: &CheckedProgram, name: &str) -> ProtocolConstructorID {
        let crate::NameLookup::Unique(candidate) =
            checked.declarations.lookup(checked.module_scope(), name)
        else {
            panic!("`{name}` should resolve to one interface constructor")
        };
        checked
            .protocols
            .constructor_for_declaration(candidate.declaration())
            .expect("the interface declaration should retain its protocol constructor")
    }

    fn conformance_implementations(checked: &CheckedProgram) -> Vec<DeclRef> {
        checked
            .declarations
            .implementation_bindings()
            .iter()
            .filter_map(|binding| {
                let binding = checked
                    .declarations
                    .binding(*binding)
                    .expect("an implementation binding should remain indexed");
                let declaration = checked
                    .declarations
                    .reference_to_content(binding.outermost_content());
                (implementation_signature(checked, declaration).kind()
                    == ImplementationKind::Conformance)
                    .then_some(declaration)
            })
            .collect()
    }

    fn implementation_signature(
        checked: &CheckedProgram,
        implementation: DeclRef,
    ) -> &ImplementationSignature {
        let record = checked
            .semantic_database
            .record(SemanticQuery::ImplementationSignature(implementation))
            .expect("every implementation header should be checked as a semantic root");
        let SemanticFact::ImplementationSignature(signature) = record.fact() else {
            panic!("an implementation query should retain its matching fact")
        };
        signature
    }

    fn check(text: &str) -> CheckedProgram {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the conformance fixture");
        let source_id = sources.add_source("conformance-provider-test.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the test source should form one span");
        let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
            .expect("test source should parse");

        crate::check_module(crate::KernelSyntaxInput::new(kernel.module()), &module)
            .expect("the conformance provider fixture should check")
    }
}
