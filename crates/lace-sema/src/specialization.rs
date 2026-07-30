//! Transactional application of explicit arguments to generic declarations.
//!
//! Declaration indexing establishes generic binders and stable parameter
//! identities, while compile-time normalization establishes canonical argument
//! values.  This module joins those two forms of knowledge.  It checks one
//! complete telescope without mutating the declaration inventory, then commits
//! exactly one parent-linked substitution frame after every argument has
//! satisfied its contract.
//!
//! Keeping preparation separate from interning is semantically important.  A
//! later argument may depend on an earlier one, may fail normalization, or may
//! turn out to require runtime evaluation.  None of those failures is evidence
//! for a partial specialization, so no prefix of the telescope may become a
//! durable environment.

use std::error::Error;
use std::fmt;

use lace_target::LaceIntegerLayout;

use crate::callable_instantiation::{
    CallableSpecializationInstantiationError, PreparedCallableSpecialization,
};
use crate::{
    CallableSignature, CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm,
    CompileTimeNormalizationError, CompileTimeNormalizer, CompileTimeTerm, CompileTimeTermStore,
    ConformanceEvidence, DeclContentID, DeclContentKind, DeclRef, DeclarationIndex,
    GenericSignature, NormalizationEnvironment, ProtocolStore, SemanticDatabase, SemanticFact,
    SemanticQuery, SubstitutionEnvironmentError, TrueSubtypeRelation, TypeID, TypeStore,
    TypeStoreError,
};

/// Read-only semantic services needed to prepare one generic specialization.
///
/// Keeping these stores together makes owner coherence explicit and prevents
/// every overload path from growing another positional parameter whenever the
/// semantic kernel gains a program-owned service.
#[derive(Clone, Copy)]
pub(crate) struct SpecializationContext<'a> {
    types: &'a TypeStore,
    declarations: &'a DeclarationIndex,
    protocols: &'a ProtocolStore,
    semantic_database: &'a SemanticDatabase,
    terms: &'a CompileTimeTermStore,
}

impl<'a> SpecializationContext<'a> {
    pub(crate) fn new(
        types: &'a TypeStore,
        declarations: &'a DeclarationIndex,
        protocols: &'a ProtocolStore,
        semantic_database: &'a SemanticDatabase,
        terms: &'a CompileTimeTermStore,
    ) -> Self {
        Self {
            types,
            declarations,
            protocols,
            semantic_database,
            terms,
        }
    }

    pub(crate) fn normalizer(self) -> CompileTimeNormalizer<'a> {
        CompileTimeNormalizer::new(
            self.types,
            self.declarations,
            self.protocols,
            self.semantic_database,
            self.terms,
        )
    }

    pub(crate) fn types(self) -> &'a TypeStore {
        self.types
    }

    pub(crate) fn declarations(self) -> &'a DeclarationIndex {
        self.declarations
    }

    pub(crate) fn semantic_database(self) -> &'a SemanticDatabase {
        self.semantic_database
    }
}

/// One argument presented to explicit generic specialization.
///
/// Type-valued and value-valued arguments deliberately share the
/// [`CompileTime`](Self::CompileTime) case.  Whether `Int32` supplies a type
/// parameter or `4` supplies an integer parameter follows from the checked
/// type of the term and the corresponding telescope slot, not from a
/// categorical distinction in generic-argument syntax.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpecializationArgument {
    /// An argument represented in Lace's compile-time term language.
    CompileTime(CompileTimeTerm),
    /// A checked term that cannot be evaluated in the compile-time category.
    ///
    /// The type is retained so a source-facing caller can produce a precise
    /// diagnostic without pretending that matching a parameter type makes a
    /// runtime term suitable for specialization.
    RuntimeOnly { checked_type: CheckedTypeTerm },
}

/// Candidate-independent source meaning for one explicit generic argument.
///
/// Most arguments already have a checked compile-time term before a candidate
/// telescope is known. An integer spelling is intentionally different: the
/// same source value may denote target-selected `Int` for one candidate and
/// fixed `Int32` for another. Retaining its mathematical value and any selected
/// language-layout evidence lets telescope preparation materialize the exact
/// concrete value only after the corresponding parameter type has normalized.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SourceSpecializationArgument {
    /// Candidate-independent checked semantic meaning.
    Resolved(SpecializationArgument),
    /// A source integer value awaiting an `Int` or `Int32` telescope slot.
    SignedInteger {
        value: i128,
        int_layout: Option<LaceIntegerLayout>,
    },
}

/// A fully checked generic application that has not acquired durable identity.
///
/// Preparation normalizes the complete telescope without interpreting the
/// declaration kind wrapped by it. The private fields seal those proofs inside
/// this module: clients can instantiate an appropriate inner fact or consume
/// [`Self::commit`] to intern its substitution frame. This separation lets
/// overload resolution discard any number of prepared plans without rollback
/// or semantic-state leakage, while protocol and later declaration kinds use
/// the same specialization core without pretending to be callable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedGenericSpecialization {
    generic: DeclRef,
    inner_content: DeclContentID,
    canonical_arguments: Box<[CompileTimeNormalForm]>,
    telescope_environment: NormalizationEnvironment,
    requirements: Box<[crate::GenericConformanceRequirement]>,
    evidence: Box<[ConformanceEvidence]>,
}

/// A validated written prefix whose hidden telescope suffix remains unapplied.
///
/// Argument-position `some` keeps its synthesized parameters out of explicit
/// call syntax. A mixed call must therefore establish the written arguments
/// before candidate inference can interpret the hidden parameters' declared
/// types. This value retains that canonical prefix environment without
/// claiming that the generic application is complete or permitting a partial
/// substitution frame to be committed.
pub(crate) struct PreparedGenericArgumentPrefix {
    generic: DeclRef,
    canonical_arguments: Box<[CompileTimeNormalForm]>,
    telescope_environment: NormalizationEnvironment,
}

impl PreparedGenericArgumentPrefix {
    /// Returns the generic declaration whose written prefix was prepared.
    pub(crate) fn generic(&self) -> DeclRef {
        self.generic
    }

    /// Returns the canonical values supplied by explicit source syntax.
    pub(crate) fn canonical_arguments(&self) -> &[CompileTimeNormalForm] {
        &self.canonical_arguments
    }

    /// Returns the environment in which the hidden suffix must be inferred.
    pub(crate) fn telescope_environment(&self) -> &NormalizationEnvironment {
        &self.telescope_environment
    }
}

impl PreparedGenericSpecialization {
    /// Returns the generic declaration whose telescope was prepared.
    pub(crate) fn generic(&self) -> DeclRef {
        self.generic
    }

    /// Returns the wrapped declaration content selected by a successful commit.
    pub(crate) fn inner_content(&self) -> DeclContentID {
        self.inner_content
    }

    /// Returns the fully validated canonical telescope arguments.
    ///
    /// Protocol proposition interning uses the same values as the declaration
    /// specialization frame. Exposing the immutable slice keeps those two
    /// identities aligned without re-normalizing source expressions.
    pub(crate) fn canonical_arguments(&self) -> &[CompileTimeNormalForm] {
        &self.canonical_arguments
    }

    /// Returns the normalization environment established by this telescope.
    pub(crate) fn telescope_environment(&self) -> &NormalizationEnvironment {
        &self.telescope_environment
    }

    /// Instantiates canonical requirement knowledge through this uncommitted
    /// telescope without publishing a substitution frame.
    ///
    /// Conformance selection is speculative whenever this plan belongs to an
    /// overload candidate. Exposing only this pure projection lets the caller
    /// form structural protocol goals while preserving the rule that rejected
    /// candidates leave every append-only semantic store unchanged.
    pub(crate) fn instantiate_normal_form(
        &self,
        context: SpecializationContext<'_>,
        normal: &CompileTimeNormalForm,
    ) -> Result<CompileTimeNormalForm, CompileTimeNormalizationError> {
        context
            .normalizer()
            .normalize_normal_form(normal, &self.telescope_environment)
    }

    /// Attaches the complete implicit proof tuple after validating its shape.
    ///
    /// Consuming `self` prevents a caller from retaining both an evidenced and
    /// evidence-free version of one plan. Validation happens against the same
    /// declaration inventory that will own the frame and precedes every arena
    /// mutation performed by [`Self::commit`].
    #[allow(
        clippy::result_large_err,
        reason = "the public specialization error retains normalized dependent types for diagnostics"
    )]
    pub(crate) fn with_evidence(
        mut self,
        context: SpecializationContext<'_>,
        evidence: Box<[ConformanceEvidence]>,
    ) -> Result<Self, GenericSpecializationError> {
        self.validate_evidence(context, &evidence)?;
        self.evidence = evidence;
        Ok(self)
    }

    #[allow(
        clippy::result_large_err,
        reason = "the structured specialization error retains normalized terms needed by public diagnostics"
    )]
    fn validate_evidence(
        &self,
        context: SpecializationContext<'_>,
        evidence: &[ConformanceEvidence],
    ) -> Result<(), GenericSpecializationError> {
        if evidence.len() != self.requirements.len() {
            return Err(GenericSpecializationError::WrongEvidenceCount {
                generic: self.generic,
                expected: self.requirements.len(),
                actual: evidence.len(),
            });
        }
        context
            .declarations
            .validate_substitution_evidence(evidence)
            .map_err(
                |source| GenericSpecializationError::InvalidSpecializationEnvironment {
                    generic: self.generic,
                    source,
                },
            )?;

        let normalizer = context.normalizer();
        for (evidence_index, (requirement, evidence)) in self
            .requirements
            .iter()
            .zip(evidence.iter().copied())
            .enumerate()
        {
            let expected = context
                .protocols
                .proposition(requirement.proposition())
                .ok_or(GenericSpecializationError::InvalidRequirementProposition {
                    generic: self.generic,
                    requirement_index: evidence_index,
                })?;
            let expected_constructor = expected.constructor();
            let expected_arguments = expected
                .arguments()
                .iter()
                .map(|argument| {
                    normalizer
                        .normalize_normal_form(argument, &self.telescope_environment)
                        .map_err(
                            |source| GenericSpecializationError::RequirementNormalization {
                                generic: self.generic,
                                requirement_index: evidence_index,
                                source,
                            },
                        )
                })
                .collect::<Result<Vec<_>, _>>()?;

            let actual_proposition = match evidence {
                ConformanceEvidence::Abstract(requirement) => {
                    let record = context
                        .semantic_database
                        .record(SemanticQuery::GenericSignature(requirement.generic()));
                    let Some(SemanticFact::GenericSignature(signature)) =
                        record.map(|record| record.fact())
                    else {
                        return Err(GenericSpecializationError::InvalidConformanceEvidence {
                            generic: self.generic,
                            evidence_index,
                        });
                    };
                    let Some(actual_requirement) =
                        signature.requirements().get(requirement.ordinal())
                    else {
                        return Err(GenericSpecializationError::InvalidConformanceEvidence {
                            generic: self.generic,
                            evidence_index,
                        });
                    };
                    if actual_requirement.reference() != requirement {
                        return Err(GenericSpecializationError::InvalidConformanceEvidence {
                            generic: self.generic,
                            evidence_index,
                        });
                    }
                    actual_requirement.proposition()
                }
                ConformanceEvidence::Concrete(witness) => context
                    .protocols
                    .witness(witness)
                    .ok_or(GenericSpecializationError::InvalidConformanceEvidence {
                        generic: self.generic,
                        evidence_index,
                    })?
                    .proposition(),
            };
            let actual = context.protocols.proposition(actual_proposition).ok_or(
                GenericSpecializationError::InvalidConformanceEvidence {
                    generic: self.generic,
                    evidence_index,
                },
            )?;
            if actual.constructor() != expected_constructor
                || actual.arguments() != expected_arguments
            {
                return Err(GenericSpecializationError::MismatchedConformanceEvidence {
                    generic: self.generic,
                    evidence_index,
                });
            }
        }

        Ok(())
    }

    /// Instantiates a separately checked callable fact under this telescope.
    ///
    /// Consuming the generic plan makes the resulting wrapper the sole owner
    /// of the eventual commit. Candidate ranking can inspect existing checked
    /// endpoints while pending structural and nominal types remain immutable
    /// recipes. External labels copy exactly because only checked types depend
    /// on the telescope.
    pub(crate) fn instantiate_callable(
        self,
        context: SpecializationContext<'_>,
        template: &CallableSignature,
    ) -> Result<PreparedCallableSpecialization, CallableSpecializationInstantiationError> {
        PreparedCallableSpecialization::prepare(self, context, template)
    }

    /// Consumes this proof and interns its one canonical substitution frame.
    ///
    /// The declaration layer revalidates ownership and frame structure at the
    /// mutation boundary. A prepared plan cannot be committed twice because
    /// committing takes ownership of the only value that carries its canonical
    /// arguments.
    #[allow(
        clippy::result_large_err,
        reason = "the public specialization error retains normalized dependent types for diagnostics"
    )]
    pub(crate) fn commit(
        self,
        declarations: &mut DeclarationIndex,
    ) -> Result<DeclRef, GenericSpecializationError> {
        if self.evidence.len() != self.requirements.len() {
            return Err(GenericSpecializationError::WrongEvidenceCount {
                generic: self.generic,
                expected: self.requirements.len(),
                actual: self.evidence.len(),
            });
        }
        let substitutions = declarations
            .intern_substitution_environment(self.generic, self.canonical_arguments, self.evidence)
            .map_err(
                |source| GenericSpecializationError::InvalidSpecializationEnvironment {
                    generic: self.generic,
                    source,
                },
            )?;

        Ok(DeclRef::new(self.inner_content, substitutions))
    }
}

/// Structured failure to apply explicit arguments to a generic declaration.
///
/// These errors contain semantic identities and zero-based argument positions,
/// but no source spans.  Expression checking owns the source syntax and is
/// therefore responsible for translating a failure into a contextual
/// diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GenericSpecializationError {
    /// The declaration content or its substitution environment does not
    /// resolve in the checked program.
    ForeignDeclaration { declaration: DeclRef },
    /// The selected declaration content is not a generic binder.
    NotGeneric { declaration: DeclRef },
    /// No completed parametric signature exists for the generic content.
    MissingGenericSignature { generic: DeclRef },
    /// The supplied argument list does not parallel the expected telescope
    /// segment, whether a written prefix or a complete application.
    WrongArgumentCount {
        generic: DeclRef,
        expected: usize,
        actual: usize,
    },
    /// The implicit proof list does not parallel the generic requirements.
    WrongEvidenceCount {
        generic: DeclRef,
        expected: usize,
        actual: usize,
    },
    /// A requirement retained by the checked generic signature no longer
    /// resolves to protocol knowledge in the active semantic program.
    InvalidRequirementProposition {
        generic: DeclRef,
        requirement_index: usize,
    },
    /// Instantiating a requirement through the validated explicit telescope
    /// failed before evidence comparison could begin.
    RequirementNormalization {
        generic: DeclRef,
        requirement_index: usize,
        source: CompileTimeNormalizationError,
    },
    /// An implicit proof does not name an existing abstract requirement slot
    /// or concrete witness in the active semantic program.
    InvalidConformanceEvidence {
        generic: DeclRef,
        evidence_index: usize,
    },
    /// An existing implicit proof establishes a proposition other than the
    /// corresponding instantiated generic requirement.
    MismatchedConformanceEvidence {
        generic: DeclRef,
        evidence_index: usize,
    },
    /// One argument requires runtime evaluation even though all generic
    /// arguments must belong to the compile-time category.
    RuntimeOnlyArgument {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        checked_type: CheckedTypeTerm,
    },
    /// A source integer argument was supplied to a non-integer telescope slot.
    ContextualIntegerTypeMismatch {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        expected: CompileTimeNormalForm,
    },
    /// A source integer argument does not fit its contextual signed type.
    ContextualIntegerOutOfRange {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        expected_type: TypeID,
        value: i128,
    },
    /// An `Int` slot was selected for a target without audited language layout.
    ContextualIntegerLayoutUnavailable {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
    },
    /// The active parent environment could not be used for normalization.
    EnvironmentNormalization {
        generic: DeclRef,
        source: CompileTimeNormalizationError,
    },
    /// A dependent parameter type could not be normalized after substituting
    /// the arguments for earlier telescope slots.
    ParameterTypeNormalization {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        source: CompileTimeNormalizationError,
    },
    /// A dependent parameter type propagated recovery knowledge.
    PoisonedParameterType {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        type_id: TypeID,
    },
    /// The argument value could not be reduced to canonical compile-time
    /// knowledge.
    ArgumentNormalization {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        source: CompileTimeNormalizationError,
    },
    /// The argument value propagated recovery knowledge from an earlier
    /// diagnostic.
    PoisonedArgument {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        type_id: TypeID,
    },
    /// The semantic type of the supplied argument could not be normalized.
    ArgumentTypeNormalization {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        source: CompileTimeNormalizationError,
    },
    /// The semantic type of the supplied argument propagated recovery
    /// knowledge.
    PoisonedArgumentType {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        type_id: TypeID,
    },
    /// The argument's normalized type does not satisfy the parameter's
    /// normalized expected type.
    ArgumentTypeMismatch {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        expected: CompileTimeNormalForm,
        actual: CompileTimeNormalForm,
    },
    /// The type store rejected a concrete true-subtyping comparison.
    TypeRelationFailed {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        source: TypeStoreError,
    },
    /// A callable type normalized to semantic structure for which the compiler
    /// cannot yet build a complete immutable materialization recipe.
    CallableTypeInstantiation {
        generic: DeclRef,
        normal: CompileTimeNormalForm,
    },
    /// Substitution made an array count in the callable contract negative.
    NegativeCallableArrayCount {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        count: i128,
    },
    /// Substitution made an array element in the callable contract non-data.
    CallableArrayElementIsNotDataType {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
    },
    /// The declaration arena rejected the fully prepared substitution frame.
    ///
    /// The declaration layer rechecks ownership and structural frame
    /// invariants at its mutation boundary.  Reaching this case therefore
    /// leaves the arena unchanged and reports that the semantic preparation
    /// and declaration inventory did not agree.
    InvalidSpecializationEnvironment {
        generic: DeclRef,
        source: SubstitutionEnvironmentError,
    },
}

impl GenericSpecializationError {
    /// Returns whether this failure merely propagates earlier recovery knowledge.
    ///
    /// Poison is not evidence that a candidate's generic arguments are
    /// inapplicable. It records that an earlier diagnostic already prevented a
    /// meaningful answer. Overload resolution uses this distinction to recover
    /// without adding a misleading no-match diagnostic at the call site.
    pub(crate) fn is_poisoned(&self) -> bool {
        matches!(
            self,
            Self::PoisonedParameterType { .. }
                | Self::PoisonedArgument { .. }
                | Self::PoisonedArgumentType { .. }
        )
    }

    /// Returns the source argument position responsible for this failure.
    ///
    /// Whole-application and declaration-identity failures have no single
    /// argument. Keeping this projection beside the error representation lets
    /// overload diagnostics retain precise spans without duplicating an
    /// exhaustive classification of specialization failures.
    pub(crate) fn argument_index(&self) -> Option<usize> {
        match self {
            Self::RuntimeOnlyArgument { argument_index, .. }
            | Self::ContextualIntegerTypeMismatch { argument_index, .. }
            | Self::ContextualIntegerOutOfRange { argument_index, .. }
            | Self::ContextualIntegerLayoutUnavailable { argument_index, .. }
            | Self::ParameterTypeNormalization { argument_index, .. }
            | Self::PoisonedParameterType { argument_index, .. }
            | Self::ArgumentNormalization { argument_index, .. }
            | Self::PoisonedArgument { argument_index, .. }
            | Self::ArgumentTypeNormalization { argument_index, .. }
            | Self::PoisonedArgumentType { argument_index, .. }
            | Self::ArgumentTypeMismatch { argument_index, .. }
            | Self::TypeRelationFailed { argument_index, .. }
            | Self::NegativeCallableArrayCount { argument_index, .. }
            | Self::CallableArrayElementIsNotDataType { argument_index, .. } => {
                Some(*argument_index)
            }
            Self::ForeignDeclaration { .. }
            | Self::NotGeneric { .. }
            | Self::MissingGenericSignature { .. }
            | Self::WrongArgumentCount { .. }
            | Self::WrongEvidenceCount { .. }
            | Self::InvalidRequirementProposition { .. }
            | Self::RequirementNormalization { .. }
            | Self::InvalidConformanceEvidence { .. }
            | Self::MismatchedConformanceEvidence { .. }
            | Self::EnvironmentNormalization { .. }
            | Self::CallableTypeInstantiation { .. }
            | Self::InvalidSpecializationEnvironment { .. } => None,
        }
    }
}

impl fmt::Display for GenericSpecializationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignDeclaration { .. } => formatter
                .write_str("generic declaration reference does not resolve in this program"),
            Self::NotGeneric { .. } => {
                formatter.write_str("selected declaration content is not generic")
            }
            Self::MissingGenericSignature { .. } => {
                formatter.write_str("generic declaration has no completed parametric signature")
            }
            Self::WrongArgumentCount {
                expected, actual, ..
            } => write!(
                formatter,
                "generic declaration expects {expected} arguments but received {actual}"
            ),
            Self::WrongEvidenceCount {
                expected, actual, ..
            } => write!(
                formatter,
                "generic declaration expects {expected} conformance proofs but received {actual}"
            ),
            Self::InvalidRequirementProposition {
                requirement_index, ..
            } => write!(
                formatter,
                "generic requirement {} has no valid protocol proposition",
                requirement_index + 1
            ),
            Self::RequirementNormalization {
                requirement_index, ..
            } => write!(
                formatter,
                "could not instantiate generic requirement {}",
                requirement_index + 1
            ),
            Self::InvalidConformanceEvidence { evidence_index, .. } => write!(
                formatter,
                "conformance proof {} does not resolve in this program",
                evidence_index + 1
            ),
            Self::MismatchedConformanceEvidence { evidence_index, .. } => write!(
                formatter,
                "conformance proof {} establishes the wrong proposition",
                evidence_index + 1
            ),
            Self::RuntimeOnlyArgument { argument_index, .. } => write!(
                formatter,
                "generic argument {} requires runtime evaluation",
                argument_index + 1
            ),
            Self::ContextualIntegerTypeMismatch { argument_index, .. } => write!(
                formatter,
                "integer generic argument {} requires an `Int` or `Int32` parameter",
                argument_index + 1
            ),
            Self::ContextualIntegerOutOfRange { argument_index, .. } => write!(
                formatter,
                "integer generic argument {} is outside its contextual type's range",
                argument_index + 1
            ),
            Self::ContextualIntegerLayoutUnavailable { argument_index, .. } => write!(
                formatter,
                "integer generic argument {} requires an audited Lace `Int` layout",
                argument_index + 1
            ),
            Self::EnvironmentNormalization { .. } => {
                formatter.write_str("generic declaration has an invalid normalization environment")
            }
            Self::ParameterTypeNormalization { argument_index, .. } => write!(
                formatter,
                "could not normalize the parameter type for generic argument {}",
                argument_index + 1
            ),
            Self::PoisonedParameterType { argument_index, .. } => write!(
                formatter,
                "the parameter type for generic argument {} contains poisoned semantic knowledge",
                argument_index + 1
            ),
            Self::ArgumentNormalization { argument_index, .. } => write!(
                formatter,
                "could not normalize generic argument {}",
                argument_index + 1
            ),
            Self::PoisonedArgument { argument_index, .. } => write!(
                formatter,
                "generic argument {} contains poisoned semantic knowledge",
                argument_index + 1
            ),
            Self::ArgumentTypeNormalization { argument_index, .. } => write!(
                formatter,
                "could not normalize the type of generic argument {}",
                argument_index + 1
            ),
            Self::PoisonedArgumentType { argument_index, .. } => write!(
                formatter,
                "the type of generic argument {} contains poisoned semantic knowledge",
                argument_index + 1
            ),
            Self::ArgumentTypeMismatch { argument_index, .. } => write!(
                formatter,
                "generic argument {} has the wrong type",
                argument_index + 1
            ),
            Self::TypeRelationFailed { argument_index, .. } => write!(
                formatter,
                "could not compare the type of generic argument {} with its parameter type",
                argument_index + 1
            ),
            Self::CallableTypeInstantiation { .. } => formatter.write_str(
                "specializing this callable requires unsupported prepared type structure",
            ),
            Self::NegativeCallableArrayCount { argument_index, .. } => write!(
                formatter,
                "generic argument {} makes a fixed-array count negative",
                argument_index + 1,
            ),
            Self::CallableArrayElementIsNotDataType { argument_index, .. } => write!(
                formatter,
                "generic argument {} makes a fixed-array element cease to be a data type",
                argument_index + 1,
            ),
            Self::InvalidSpecializationEnvironment { .. } => formatter.write_str(
                "checked generic arguments do not form a valid substitution environment",
            ),
        }
    }
}

impl Error for GenericSpecializationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::EnvironmentNormalization { source, .. }
            | Self::RequirementNormalization { source, .. }
            | Self::ParameterTypeNormalization { source, .. }
            | Self::ArgumentNormalization { source, .. }
            | Self::ArgumentTypeNormalization { source, .. } => Some(source),
            Self::TypeRelationFailed { source, .. } => Some(source),
            Self::InvalidSpecializationEnvironment { source, .. } => Some(source),
            Self::ForeignDeclaration { .. }
            | Self::NotGeneric { .. }
            | Self::MissingGenericSignature { .. }
            | Self::WrongArgumentCount { .. }
            | Self::CallableTypeInstantiation { .. }
            | Self::NegativeCallableArrayCount { .. }
            | Self::CallableArrayElementIsNotDataType { .. }
            | Self::WrongEvidenceCount { .. }
            | Self::InvalidRequirementProposition { .. }
            | Self::InvalidConformanceEvidence { .. }
            | Self::MismatchedConformanceEvidence { .. }
            | Self::RuntimeOnlyArgument { .. }
            | Self::ContextualIntegerTypeMismatch { .. }
            | Self::ContextualIntegerOutOfRange { .. }
            | Self::ContextualIntegerLayoutUnavailable { .. }
            | Self::PoisonedParameterType { .. }
            | Self::PoisonedArgument { .. }
            | Self::PoisonedArgumentType { .. }
            | Self::ArgumentTypeMismatch { .. } => None,
        }
    }
}

impl CheckedProgram {
    /// Applies explicit compile-time arguments to one generic content layer.
    ///
    /// The cached empty-context signature is the canonical parametric template
    /// for a source generic.  Its parameter *content* identities remain stable
    /// when the generic is selected beneath an outer specialization, while the
    /// complete parameter references are recontextualized under `generic`'s
    /// parent environment.  This distinction makes an inner parameter such as
    /// `N` in `Foo<Int32>.Bar<4>` identify `N@Foo<Int32>` rather than either an
    /// empty-context `N` or a name-based binding.
    ///
    /// Arguments are prepared in telescope order.  Earlier canonical values
    /// are visible while normalizing later parameter types, but the declaration
    /// index is not mutated until every argument has normalized, belonged to
    /// the compile-time category, and satisfied its expected type.  Equivalent
    /// normal arguments therefore reach the declaration interner as equivalent
    /// frame keys, while every error leaves the durable environment arena
    /// untouched.
    #[allow(
        clippy::result_large_err,
        reason = "the structured error deliberately retains both normalized dependent types for diagnostics"
    )]
    pub fn specialize_generic(
        &mut self,
        terms: &CompileTimeTermStore,
        generic: DeclRef,
        arguments: impl IntoIterator<Item = SpecializationArgument>,
    ) -> Result<DeclRef, GenericSpecializationError> {
        if !self.declarations.contains_reference(generic) {
            return Err(GenericSpecializationError::ForeignDeclaration {
                declaration: generic,
            });
        }
        if !matches!(
            self.declarations
                .content(generic.content())
                .expect("a validated declaration reference should resolve")
                .kind(),
            DeclContentKind::Generic(_)
        ) {
            return Err(GenericSpecializationError::NotGeneric {
                declaration: generic,
            });
        }

        let template_declaration =
            DeclRef::new(generic.content(), self.declarations.empty_substitutions());
        let Some(template_record) = self
            .semantic_database
            .record(SemanticQuery::GenericSignature(template_declaration))
        else {
            return Err(GenericSpecializationError::MissingGenericSignature { generic });
        };
        let SemanticFact::GenericSignature(template_signature) = template_record.fact() else {
            unreachable!("a generic-signature query must store a generic signature fact")
        };
        let template_signature = template_signature.clone();

        let prepared = prepare_generic_specialization_with_signature(
            SpecializationContext::new(
                &self.types,
                &self.declarations,
                &self.protocols,
                &self.semantic_database,
                terms,
            ),
            generic,
            &template_signature,
            arguments,
        )?;

        prepared.commit(&mut self.declarations)
    }
}

/// Prepares one complete generic telescope using immutable program stores.
///
/// Semantic checking owns the stores before it can construct a
/// [`CheckedProgram`], while public semantic clients operate on that completed
/// owner. Both paths use this operation so source checking cannot drift from
/// the public specialization contract. The supplied signature is the
/// already-demanded empty-context template; obtaining it remains the caller's
/// query dependency rather than an unrecorded database read here. Success is a
/// sealed plan rather than a declaration reference, so callers can still reject
/// the application without allocating an environment.
#[allow(
    clippy::result_large_err,
    reason = "the structured error deliberately retains both normalized dependent types for diagnostics"
)]
pub(crate) fn prepare_generic_specialization_with_signature(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    template_signature: &GenericSignature,
    arguments: impl IntoIterator<Item = SpecializationArgument>,
) -> Result<PreparedGenericSpecialization, GenericSpecializationError> {
    prepare_generic_specialization_with_known_argument_types(
        context,
        generic,
        template_signature,
        arguments.into_iter().map(|argument| (argument, None)),
    )
}

/// Prepares one complete telescope from candidate-independent source meaning.
///
/// Unlike the public semantic specialization operation, this source-facing
/// seam can retain an integer's mathematical value until the telescope fixes
/// its exact type. All other arguments enter through the ordinary checked-term
/// path, so contextual integer handling does not weaken normalization or
/// substitution invariants.
#[allow(
    clippy::result_large_err,
    reason = "the structured error deliberately retains normalized dependent types for diagnostics"
)]
pub(crate) fn prepare_source_generic_specialization_with_signature(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    template_signature: &GenericSignature,
    arguments: impl IntoIterator<Item = SourceSpecializationArgument>,
) -> Result<PreparedGenericSpecialization, GenericSpecializationError> {
    let expected_count = template_signature.parameters().len();
    let prepared = prepare_generic_argument_sequence(
        context,
        generic,
        template_signature,
        expected_count,
        arguments.into_iter().map(|argument| (argument, None)),
    )?;

    Ok(PreparedGenericSpecialization {
        generic,
        inner_content: prepared.inner_content,
        canonical_arguments: prepared.canonical_arguments,
        telescope_environment: prepared.telescope_environment,
        requirements: template_signature
            .requirements()
            .to_vec()
            .into_boxed_slice(),
        evidence: Box::new([]),
    })
}

/// Validates the source-visible prefix of a generic telescope.
///
/// A successful prefix is deliberately weaker than a specialization: it has
/// no inner declaration, requirement evidence, or commit operation. Its sole
/// purpose is to make written arguments available while a candidate-local
/// solver infers the hidden suffix introduced by parameter-position `some`.
#[allow(
    clippy::result_large_err,
    reason = "the structured error deliberately retains both normalized dependent types for diagnostics"
)]
#[cfg_attr(
    not(test),
    allow(
        dead_code,
        reason = "semantic API tests retain the already-checked prefix seam while source calls use its contextual extension"
    )
)]
pub(crate) fn prepare_generic_argument_prefix_with_signature(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    template_signature: &GenericSignature,
    arguments: impl IntoIterator<Item = SpecializationArgument>,
) -> Result<PreparedGenericArgumentPrefix, GenericSpecializationError> {
    let written_parameter_count = template_signature.written_parameter_count();
    let prepared = prepare_generic_argument_sequence(
        context,
        generic,
        template_signature,
        written_parameter_count,
        arguments
            .into_iter()
            .map(SourceSpecializationArgument::Resolved)
            .map(|argument| (argument, None)),
    )?;

    Ok(PreparedGenericArgumentPrefix {
        generic,
        canonical_arguments: prepared.canonical_arguments,
        telescope_environment: prepared.telescope_environment,
    })
}

/// Validates a source-visible telescope prefix with contextual integers.
#[allow(
    clippy::result_large_err,
    reason = "the structured error deliberately retains normalized dependent types for diagnostics"
)]
pub(crate) fn prepare_source_generic_argument_prefix_with_signature(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    template_signature: &GenericSignature,
    arguments: impl IntoIterator<Item = SourceSpecializationArgument>,
) -> Result<PreparedGenericArgumentPrefix, GenericSpecializationError> {
    let written_parameter_count = template_signature.written_parameter_count();
    let prepared = prepare_generic_argument_sequence(
        context,
        generic,
        template_signature,
        written_parameter_count,
        arguments.into_iter().map(|argument| (argument, None)),
    )?;

    Ok(PreparedGenericArgumentPrefix {
        generic,
        canonical_arguments: prepared.canonical_arguments,
        telescope_environment: prepared.telescope_environment,
    })
}

/// Prepares a telescope while accepting already-checked argument types.
///
/// Most callers can recover a compile-time term's type from durable semantic
/// facts. A generic signature provider is the important exception: its newly
/// introduced rigid parameters are valid checked terms before that same
/// signature can be published in the query database. The optional type beside
/// an argument carries that local judgment across the specialization boundary
/// without weakening any ordinary telescope validation.
#[allow(
    clippy::result_large_err,
    reason = "the structured error deliberately retains both normalized dependent types for diagnostics"
)]
pub(crate) fn prepare_generic_specialization_with_known_argument_types(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    template_signature: &GenericSignature,
    arguments: impl IntoIterator<Item = (SpecializationArgument, Option<CheckedTypeTerm>)>,
) -> Result<PreparedGenericSpecialization, GenericSpecializationError> {
    let expected_count = template_signature.parameters().len();
    let prepared = prepare_generic_argument_sequence(
        context,
        generic,
        template_signature,
        expected_count,
        arguments.into_iter().map(|(argument, known_type)| {
            (SourceSpecializationArgument::Resolved(argument), known_type)
        }),
    )?;

    Ok(PreparedGenericSpecialization {
        generic,
        inner_content: prepared.inner_content,
        canonical_arguments: prepared.canonical_arguments,
        telescope_environment: prepared.telescope_environment,
        requirements: template_signature
            .requirements()
            .to_vec()
            .into_boxed_slice(),
        evidence: Box::new([]),
    })
}

/// Canonical knowledge accumulated by validating one telescope prefix.
///
/// The same representation backs a complete specialization and the written
/// prefix of a mixed explicit/inferred application. Centralizing the sequence
/// judgment here ensures that value parameters, dependent parameter types,
/// normalization, and true-subtype acceptance do not acquire a weaker path
/// merely because hidden parameters follow the source arguments.
struct PreparedGenericArgumentSequence {
    inner_content: DeclContentID,
    canonical_arguments: Box<[CompileTimeNormalForm]>,
    telescope_environment: NormalizationEnvironment,
}

#[allow(
    clippy::result_large_err,
    reason = "the structured error deliberately retains both normalized dependent types for diagnostics"
)]
fn prepare_generic_argument_sequence(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    template_signature: &GenericSignature,
    expected_argument_count: usize,
    arguments: impl IntoIterator<Item = (SourceSpecializationArgument, Option<CheckedTypeTerm>)>,
) -> Result<PreparedGenericArgumentSequence, GenericSpecializationError> {
    let types = context.types;
    let declarations = context.declarations;
    if !declarations.contains_reference(generic) {
        return Err(GenericSpecializationError::ForeignDeclaration {
            declaration: generic,
        });
    }

    let generic_content = declarations
        .content(generic.content())
        .expect("a validated declaration reference should resolve")
        .kind()
        .clone();
    let DeclContentKind::Generic(generic_content) = generic_content else {
        return Err(GenericSpecializationError::NotGeneric {
            declaration: generic,
        });
    };

    // Semantic checking records one source-level parametric template. A
    // nested selection changes the complete DeclRefs of its parameters, not
    // the parameter content or telescope structure stored by that template.
    // This crate-private boundary trusts its caller to pass the signature fact
    // it demanded for this exact content, and keeps assertions close to the
    // identity assumptions used below.
    debug_assert_eq!(
        template_signature.declaration().content(),
        generic.content()
    );
    debug_assert_eq!(
        template_signature.declaration().substitutions(),
        declarations.empty_substitutions(),
        "specialization must instantiate the canonical empty-context signature",
    );
    let (arguments, known_argument_types): (Vec<_>, Vec<_>) = arguments.into_iter().unzip();

    if arguments.len() != expected_argument_count {
        return Err(GenericSpecializationError::WrongArgumentCount {
            generic,
            expected: expected_argument_count,
            actual: arguments.len(),
        });
    }

    debug_assert_eq!(
        generic_content.parameters().len(),
        template_signature.parameters().len(),
        "indexed generic content and its checked signature must describe one telescope",
    );
    assert!(
        expected_argument_count <= template_signature.parameters().len(),
        "an explicit generic prefix cannot extend beyond the complete telescope",
    );

    let normalizer = context.normalizer();
    let base_environment = normalizer
        .environment_for(generic.substitutions())
        .map_err(
            |source| GenericSpecializationError::EnvironmentNormalization { generic, source },
        )?;
    let mut telescope_environment = base_environment.clone();
    let mut canonical_arguments = Vec::with_capacity(expected_argument_count);

    for (argument_index, (parameter, argument)) in template_signature
        .parameters()
        .iter()
        .copied()
        .take(expected_argument_count)
        .zip(arguments.into_iter().zip(known_argument_types))
        .enumerate()
    {
        let (source_argument, known_argument_type) = argument;
        let template_parameter = parameter.declaration();
        let contextual_parameter =
            DeclRef::new(template_parameter.content(), generic.substitutions());

        // A later parameter may mention an earlier binder.  The expected type
        // therefore uses the evolving telescope overlay, while the argument
        // itself is evaluated solely in the caller's base environment: target
        // parameters are not in scope at a use site.
        let expected_type = normalizer
            .normalize(
                parameter.declared_type().as_compile_time_term(),
                &telescope_environment,
            )
            .map_err(
                |source| GenericSpecializationError::ParameterTypeNormalization {
                    generic,
                    parameter: contextual_parameter,
                    argument_index,
                    source,
                },
            )?;
        if let Some(type_id) = poison_type(&expected_type) {
            return Err(GenericSpecializationError::PoisonedParameterType {
                generic,
                parameter: contextual_parameter,
                argument_index,
                type_id,
            });
        }

        let argument = match source_argument {
            SourceSpecializationArgument::Resolved(argument) => argument,
            SourceSpecializationArgument::SignedInteger { value, int_layout } => {
                materialize_contextual_integer_argument(
                    context,
                    generic,
                    contextual_parameter,
                    argument_index,
                    &expected_type,
                    value,
                    int_layout,
                )?
            }
        };
        let SpecializationArgument::CompileTime(argument) = argument else {
            let SpecializationArgument::RuntimeOnly { checked_type } = argument else {
                unreachable!("specialization arguments have two exhaustive categories")
            };

            return Err(GenericSpecializationError::RuntimeOnlyArgument {
                generic,
                parameter: contextual_parameter,
                argument_index,
                checked_type,
            });
        };

        let canonical_argument =
            normalizer
                .normalize(argument, &base_environment)
                .map_err(|source| GenericSpecializationError::ArgumentNormalization {
                    generic,
                    parameter: contextual_parameter,
                    argument_index,
                    source,
                })?;
        if let Some(type_id) = poison_type(&canonical_argument) {
            return Err(GenericSpecializationError::PoisonedArgument {
                generic,
                parameter: contextual_parameter,
                argument_index,
                type_id,
            });
        }

        let actual_type = if let Some(known_argument_type) = known_argument_type {
            normalizer
                .normalize(
                    known_argument_type.as_compile_time_term(),
                    &base_environment,
                )
                .map_err(
                    |source| GenericSpecializationError::ArgumentTypeNormalization {
                        generic,
                        parameter: contextual_parameter,
                        argument_index,
                        source,
                    },
                )?
        } else {
            normalizer
                .normalize_type_of(argument, &base_environment)
                .map_err(
                    |source| GenericSpecializationError::ArgumentTypeNormalization {
                        generic,
                        parameter: contextual_parameter,
                        argument_index,
                        source,
                    },
                )?
        };
        if let Some(type_id) = poison_type(&actual_type) {
            return Err(GenericSpecializationError::PoisonedArgumentType {
                generic,
                parameter: contextual_parameter,
                argument_index,
                type_id,
            });
        }

        if actual_type != expected_type {
            let relation = concrete_type_terms(&actual_type, &expected_type)
                .map(|(actual_type, expected_type)| {
                    types
                        .classify_true_subtyping(actual_type, expected_type)
                        .map_err(|source| GenericSpecializationError::TypeRelationFailed {
                            generic,
                            parameter: contextual_parameter,
                            argument_index,
                            source,
                        })
                })
                .transpose()?;

            if !matches!(
                relation,
                Some(TrueSubtypeRelation::Identity(_) | TrueSubtypeRelation::ProperSubtype(_))
            ) {
                return Err(GenericSpecializationError::ArgumentTypeMismatch {
                    generic,
                    parameter: contextual_parameter,
                    argument_index,
                    expected: expected_type,
                    actual: actual_type,
                });
            }
        }

        // The canonical template may mention its empty-context parameter
        // identities, while a selected inner generic must expose the same
        // slots under its actual parent.  Supplying both exact keys lets
        // dependent template types normalize correctly and ensures that
        // subsequent checked terms use the contextually correct identity.
        telescope_environment = telescope_environment
            .with_substitution(template_parameter, canonical_argument.clone())
            .with_substitution(contextual_parameter, canonical_argument.clone());
        canonical_arguments.push(canonical_argument);
    }

    Ok(PreparedGenericArgumentSequence {
        inner_content: generic_content.inner_content(),
        canonical_arguments: canonical_arguments.into_boxed_slice(),
        telescope_environment,
    })
}

/// Materializes a source integer after its telescope slot has fixed the type.
///
/// This helper recognizes semantic identities rather than source spellings.
/// The `Int` width comes only from selected-target language evidence carried by
/// the source argument; the independent `Int32` path remains fixed by that
/// built-in type's contract.
#[allow(
    clippy::result_large_err,
    reason = "the shared specialization error preserves normalized telescope evidence for source diagnostics"
)]
fn materialize_contextual_integer_argument(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    parameter: DeclRef,
    argument_index: usize,
    expected: &CompileTimeNormalForm,
    value: i128,
    int_layout: Option<LaceIntegerLayout>,
) -> Result<SpecializationArgument, GenericSpecializationError> {
    let CompileTimeNormalForm::Concrete(expected_value) = expected else {
        return Err(GenericSpecializationError::ContextualIntegerTypeMismatch {
            generic,
            parameter,
            argument_index,
            expected: expected.clone(),
        });
    };
    let Some(expected_type) = expected_value.as_type_value() else {
        return Err(GenericSpecializationError::ContextualIntegerTypeMismatch {
            generic,
            parameter,
            argument_index,
            expected: expected.clone(),
        });
    };

    let concrete = if expected_type == context.types.int().type_id() {
        let Some(int_layout) = int_layout else {
            return Err(
                GenericSpecializationError::ContextualIntegerLayoutUnavailable {
                    generic,
                    parameter,
                    argument_index,
                },
            );
        };
        context.types.int_value(value, int_layout)
    } else if expected_type == context.types.int32().type_id() {
        i32::try_from(value)
            .ok()
            .map(|value| context.types.int32_value(value))
    } else {
        return Err(GenericSpecializationError::ContextualIntegerTypeMismatch {
            generic,
            parameter,
            argument_index,
            expected: expected.clone(),
        });
    };
    let Some(concrete) = concrete else {
        return Err(GenericSpecializationError::ContextualIntegerOutOfRange {
            generic,
            parameter,
            argument_index,
            expected_type,
            value,
        });
    };

    Ok(SpecializationArgument::CompileTime(
        CompileTimeTerm::Concrete(concrete),
    ))
}

fn poison_type(normal: &CompileTimeNormalForm) -> Option<TypeID> {
    if let CompileTimeNormalForm::Poisoned { type_id } = normal {
        Some(*type_id)
    } else {
        None
    }
}

/// Projects two normalized concrete type values for true-subtype comparison.
///
/// Neutral type knowledge is compared only by structural normal-form identity.
/// Asking the current concrete type lattice to decide a relationship between
/// two different neutral terms would discard the rigid structure that made
/// them distinct and would pre-empt the later solver's constraint discipline.
fn concrete_type_terms(
    actual: &CompileTimeNormalForm,
    expected: &CompileTimeNormalForm,
) -> Option<(CheckedTypeTerm, CheckedTypeTerm)> {
    let (
        CompileTimeNormalForm::Concrete(actual_value),
        CompileTimeNormalForm::Concrete(expected_value),
    ) = (actual, expected)
    else {
        return None;
    };
    let actual_type_id = actual_value.as_type_value()?;
    let expected_type_id = expected_value.as_type_value()?;

    Some((
        CheckedTypeTerm::new(CompileTimeTerm::Concrete(*actual_value), actual_type_id),
        CheckedTypeTerm::new(CompileTimeTerm::Concrete(*expected_value), expected_type_id),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::SourceManager;

    use crate::{
        CallableEffects, ConformanceResolution, GenericConformanceRequirement,
        GenericConformanceRequirementRef, ImplementationSignature, NameLookup,
        NeutralCompileTimeTerm, SemanticProgramID,
    };

    #[test]
    fn written_prefix_validation_stops_before_the_hidden_suffix() {
        let (checked, _) = check_test_source(
            "interface Marker {}\n\
             func tagged<N: Int32>(value: some Marker) -> Int32 { return 0 }\n",
        );
        let generic = unique_declaration_named(&checked, "tagged");
        let signature = generic_signature(&checked, generic);
        assert_eq!(signature.written_parameter_count(), 1);
        assert_eq!(signature.parameters().len(), 2);
        let terms = CompileTimeTermStore::new();
        let value = checked.types().int32_value(4);
        let argument = SpecializationArgument::CompileTime(CompileTimeTerm::Concrete(value));
        let frame_count = checked.declarations().substitution_environment_count();

        let prefix = prepare_generic_argument_prefix_with_signature(
            test_context(&checked, &terms),
            generic,
            signature,
            [argument],
        )
        .expect("the written value argument should validate independently of the hidden suffix");
        assert_eq!(
            prefix.canonical_arguments(),
            &[CompileTimeNormalForm::Concrete(value)]
        );
        let normalizer = test_context(&checked, &terms).normalizer();
        assert_eq!(
            normalizer
                .normalize(
                    signature.parameters()[0].term(),
                    prefix.telescope_environment(),
                )
                .unwrap(),
            CompileTimeNormalForm::Concrete(value),
        );
        assert_eq!(
            normalizer
                .normalize(
                    signature.parameters()[1].term(),
                    prefix.telescope_environment(),
                )
                .unwrap(),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(
                signature.parameters()[1].declaration(),
            )),
            "prefix preparation must not pretend that the hidden parameter is applied",
        );
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            frame_count,
            "preparing a written prefix must not allocate a partial specialization frame",
        );

        let missing = match prepare_generic_argument_prefix_with_signature(
            test_context(&checked, &terms),
            generic,
            signature,
            [],
        ) {
            Err(error) => error,
            Ok(_) => panic!("the written source parameter cannot be omitted"),
        };
        assert_eq!(
            missing,
            GenericSpecializationError::WrongArgumentCount {
                generic,
                expected: 1,
                actual: 0,
            }
        );

        let hidden_was_exposed = match prepare_generic_argument_prefix_with_signature(
            test_context(&checked, &terms),
            generic,
            signature,
            [argument, argument],
        ) {
            Err(error) => error,
            Ok(_) => panic!("explicit syntax cannot supply the hidden suffix"),
        };
        assert_eq!(
            hidden_was_exposed,
            GenericSpecializationError::WrongArgumentCount {
                generic,
                expected: 1,
                actual: 2,
            }
        );

        let wrong_type =
            SpecializationArgument::CompileTime(checked.types().int32().as_compile_time_term());
        let mismatch = match prepare_generic_argument_prefix_with_signature(
            test_context(&checked, &terms),
            generic,
            signature,
            [wrong_type],
        ) {
            Err(error) => error,
            Ok(_) => panic!("the mixed path must retain generic value-parameter validation"),
        };
        assert!(matches!(
            mismatch,
            GenericSpecializationError::ArgumentTypeMismatch {
                argument_index: 0,
                ..
            }
        ));
    }

    #[test]
    fn contextual_int32_does_not_depend_on_target_int_layout_evidence() {
        let (checked, _) = check_test_source(
            "func target_value<N: Int>() -> Int { return N }\n\
             func fixed_value<N: Int32>() -> Int32 { return N }\n",
        );
        let terms = CompileTimeTermStore::new();
        let source = SourceSpecializationArgument::SignedInteger {
            value: 4,
            int_layout: None,
        };

        let fixed = unique_declaration_named(&checked, "fixed_value");
        let fixed_specialization = prepare_source_generic_specialization_with_signature(
            test_context(&checked, &terms),
            fixed,
            generic_signature(&checked, fixed),
            [source],
        )
        .expect("a fixed-width slot needs no target-selected Int layout");
        assert_eq!(
            fixed_specialization.canonical_arguments(),
            &[CompileTimeNormalForm::Concrete(
                checked.types().int32_value(4)
            )],
        );

        let target = unique_declaration_named(&checked, "target_value");
        let target_signature = generic_signature(&checked, target);
        let error = prepare_source_generic_specialization_with_signature(
            test_context(&checked, &terms),
            target,
            target_signature,
            [source],
        )
        .expect_err("an Int slot must require its target-selected language layout");
        assert_eq!(
            error,
            GenericSpecializationError::ContextualIntegerLayoutUnavailable {
                generic: target,
                parameter: target_signature.parameters()[0].declaration(),
                argument_index: 0,
            },
        );
    }

    #[test]
    fn structural_callable_instantiation_failures_are_not_refutable_capabilities() {
        let (checked, _) =
            check_test_source("func identity<Value>(value: Value) -> Value { return value }\n");
        let (foreign, _) = check_test_source("func unrelated() -> Unit { return () }\n");
        let generic = unique_declaration_named(&checked, "identity");
        let signature = generic_signature(&checked, generic);
        let terms = CompileTimeTermStore::new();
        let prepared = prepare(
            &checked,
            &terms,
            generic,
            signature,
            SpecializationArgument::CompileTime(checked.types().int32().as_compile_time_term()),
        );
        let structurally_invalid_template = CallableSignature {
            parameters: Vec::new(),
            effects: CallableEffects::SAFE,
            return_type: foreign.types().int32(),
            poisoned: false,
        };

        let error = match prepared.instantiate_callable(
            test_context(&checked, &terms),
            &structurally_invalid_template,
        ) {
            Ok(_) => panic!("a foreign checked type must violate specialization invariants"),
            Err(error) => error,
        };
        assert!(matches!(
            error,
            CallableSpecializationInstantiationError::Invariant { .. }
        ));
    }

    #[test]
    fn prepared_specialization_rejects_bad_evidence_before_committing_a_frame() {
        let (mut checked, declaration_spans) = check_test_source(
            "interface Marker {}\n\
             implement Marker for Int32 {}\n\
             func value<T: Type>(input: T) -> T { return input }\n",
        );
        let generic = unique_declaration_named(&checked, "value");
        let mut signature = generic_signature(&checked, generic).clone();
        let proposition = only_implementation_signature(&checked)
            .proposition()
            .expect("the conformance header should retain its proposition");
        signature.requirements = vec![GenericConformanceRequirement::new(
            GenericConformanceRequirementRef::new(generic, 0),
            proposition,
            declaration_spans[2],
        )];
        let terms = CompileTimeTermStore::new();
        let argument =
            SpecializationArgument::CompileTime(checked.types().int32().as_compile_time_term());
        let count_before = checked.declarations().substitution_environment_count();

        let wrong_count = match prepare(&checked, &terms, generic, &signature, argument)
            .with_evidence(test_context(&checked, &terms), Box::new([]))
        {
            Err(error) => error,
            Ok(_) => panic!("an absent proof must not satisfy one requirement"),
        };
        assert_eq!(
            wrong_count,
            GenericSpecializationError::WrongEvidenceCount {
                generic,
                expected: 1,
                actual: 0,
            }
        );

        let unknown_abstract =
            ConformanceEvidence::Abstract(GenericConformanceRequirementRef::new(generic, 0));
        let abstract_error = match prepare(&checked, &terms, generic, &signature, argument)
            .with_evidence(test_context(&checked, &terms), Box::new([unknown_abstract]))
        {
            Err(error) => error,
            Ok(_) => panic!("a nonexistent abstract slot must not satisfy a requirement"),
        };
        assert_eq!(
            abstract_error,
            GenericSpecializationError::InvalidConformanceEvidence {
                generic,
                evidence_index: 0,
            }
        );

        let foreign = ConformanceEvidence::Concrete(crate::ConformanceWitnessID::new(
            SemanticProgramID::fresh(),
            0,
        ));
        let foreign_error = match prepare(&checked, &terms, generic, &signature, argument)
            .with_evidence(test_context(&checked, &terms), Box::new([foreign]))
        {
            Err(error) => error,
            Ok(_) => panic!("foreign evidence must not enter a prepared specialization"),
        };
        assert!(matches!(
            foreign_error,
            GenericSpecializationError::InvalidSpecializationEnvironment {
                source: SubstitutionEnvironmentError::ForeignConformanceEvidence {
                    evidence_index: 0
                },
                ..
            }
        ));
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            count_before,
            "evidence validation must finish before specialization identity is allocated"
        );

        let scope = checked.module_scope();
        let witness = match checked
            .resolve_conformance(
                &terms,
                checked
                    .provider_visibility_context(scope)
                    .expect("the specialization test scope belongs to the checked program"),
                proposition,
            )
            .expect("the concrete proposition should be resolvable")
        {
            ConformanceResolution::Unique(witness) => witness,
            resolution => panic!("expected one concrete witness, got {resolution:?}"),
        };
        let selected = prepare(&checked, &terms, generic, &signature, argument)
            .with_evidence(
                test_context(&checked, &terms),
                Box::new([ConformanceEvidence::Concrete(witness)]),
            )
            .expect("valid evidence should attach to the prepared specialization")
            .commit(&mut checked.declarations)
            .expect("valid evidence should commit the prepared specialization");
        assert_eq!(
            checked
                .declarations()
                .substitution_environment(selected.substitutions())
                .unwrap()
                .evidence(),
            &[ConformanceEvidence::Concrete(witness)]
        );
    }

    #[test]
    fn prepared_specialization_rejects_a_witness_for_another_proposition() {
        let (mut checked, declaration_spans) = check_test_source(
            "interface Marker {}\n\
             interface Other {}\n\
             implement Marker for Int32 {}\n\
             implement Other for Int32 {}\n\
             func value<T: Type>(input: T) -> T { return input }\n",
        );
        let generic = unique_declaration_named(&checked, "value");
        let mut signature = generic_signature(&checked, generic).clone();
        let marker = implementation_signature(&checked, 0)
            .proposition()
            .expect("the Marker implementation should retain its proposition");
        let other = implementation_signature(&checked, 1)
            .proposition()
            .expect("the Other implementation should retain its proposition");
        signature.requirements = vec![GenericConformanceRequirement::new(
            GenericConformanceRequirementRef::new(generic, 0),
            marker,
            declaration_spans[4],
        )];
        let terms = CompileTimeTermStore::new();
        let argument =
            SpecializationArgument::CompileTime(checked.types().int32().as_compile_time_term());
        let frame_count = checked.declarations().substitution_environment_count();
        let other_witness = match checked
            .resolve_conformance(
                &terms,
                checked
                    .provider_visibility_context(checked.module_scope())
                    .expect("the module scope belongs to the checked program"),
                other,
            )
            .expect("the Other proposition should be resolvable")
        {
            ConformanceResolution::Unique(witness) => witness,
            resolution => panic!("expected one Other witness, got {resolution:?}"),
        };

        let error = match prepare(&checked, &terms, generic, &signature, argument).with_evidence(
            test_context(&checked, &terms),
            Box::new([ConformanceEvidence::Concrete(other_witness)]),
        ) {
            Err(error) => error,
            Ok(_) => panic!("a witness for Other must not satisfy Marker"),
        };
        assert_eq!(
            error,
            GenericSpecializationError::MismatchedConformanceEvidence {
                generic,
                evidence_index: 0,
            }
        );
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            frame_count,
            "evidence mismatch must be detected before the callee frame is allocated",
        );
    }

    fn prepare(
        checked: &CheckedProgram,
        terms: &CompileTimeTermStore,
        generic: DeclRef,
        signature: &GenericSignature,
        argument: SpecializationArgument,
    ) -> PreparedGenericSpecialization {
        prepare_generic_specialization_with_signature(
            SpecializationContext::new(
                checked.types(),
                checked.declarations(),
                checked.protocols(),
                checked.semantic_database(),
                terms,
            ),
            generic,
            signature,
            [argument],
        )
        .expect("the ordinary generic argument should prepare")
    }

    fn test_context<'a>(
        checked: &'a CheckedProgram,
        terms: &'a CompileTimeTermStore,
    ) -> SpecializationContext<'a> {
        SpecializationContext::new(
            checked.types(),
            checked.declarations(),
            checked.protocols(),
            checked.semantic_database(),
            terms,
        )
    }

    fn generic_signature(checked: &CheckedProgram, generic: DeclRef) -> &GenericSignature {
        let record = checked
            .semantic_database()
            .record(SemanticQuery::GenericSignature(generic))
            .unwrap();
        let SemanticFact::GenericSignature(signature) = record.fact() else {
            panic!("the generic query should retain its signature");
        };
        signature
    }

    fn implementation_signature(
        checked: &CheckedProgram,
        index: usize,
    ) -> &ImplementationSignature {
        let binding = *checked
            .declarations()
            .implementation_bindings()
            .get(index)
            .unwrap_or_else(|| panic!("the fixture should contain implementation {index}"));
        let declaration = checked.declarations().reference_to_content(
            checked
                .declarations()
                .binding(binding)
                .unwrap()
                .outermost_content(),
        );
        let record = checked
            .semantic_database()
            .record(SemanticQuery::ImplementationSignature(declaration))
            .unwrap();
        let SemanticFact::ImplementationSignature(signature) = record.fact() else {
            panic!("the implementation query should retain its signature");
        };
        signature
    }

    fn only_implementation_signature(checked: &CheckedProgram) -> &ImplementationSignature {
        assert_eq!(checked.declarations().implementation_bindings().len(), 1);
        implementation_signature(checked, 0)
    }

    fn unique_declaration_named(checked: &CheckedProgram, name: &str) -> DeclRef {
        let NameLookup::Unique(candidate) =
            checked.declarations().lookup(checked.module_scope(), name)
        else {
            panic!("`{name}` should resolve uniquely");
        };
        candidate.declaration()
    }

    fn check_test_source(text: &str) -> (crate::CheckedProgram, Vec<lace_source::Span>) {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the specialization fixture");
        let module = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            "specialization-test.lace",
            text,
        )
        .expect("the specialization fixture should parse in the kernel source manager");

        let declaration_spans = module
            .module()
            .declarations()
            .iter()
            .map(lace_syntax::DeclarationSyntax::span)
            .collect();
        let checked = crate::check_module(
            crate::KernelSyntaxInput::new(kernel.module()),
            module.module(),
        )
        .expect("the specialization fixture should check");

        (checked, declaration_spans)
    }
}
