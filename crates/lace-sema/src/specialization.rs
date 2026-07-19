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

use crate::{
    CallableSignature, CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm,
    CompileTimeNormalizationError, CompileTimeNormalizer, CompileTimeTerm, CompileTimeTermStore,
    DeclContentID, DeclContentKind, DeclRef, DeclarationIndex, GenericSignature,
    NormalizationEnvironment, ProtocolStore, SemanticDatabase, SemanticFact, SemanticQuery,
    SubstitutionEnvironmentError, TrueSubtypeRelation, TypeID, TypeStore, TypeStoreError,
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

    fn normalizer(self) -> CompileTimeNormalizer<'a> {
        CompileTimeNormalizer::new(
            self.types,
            self.declarations,
            self.protocols,
            self.semantic_database,
            self.terms,
        )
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

/// A fully checked generic application that has not acquired durable identity.
///
/// Preparation normalizes the complete telescope without interpreting the
/// declaration kind wrapped by it. The private fields seal those proofs inside
/// this module: clients can instantiate an appropriate inner fact or consume
/// [`Self::commit`] to intern its substitution frame. This separation lets
/// overload resolution discard any number of prepared plans without rollback
/// or semantic-state leakage, while protocol and later declaration kinds use
/// the same specialization core without pretending to be callable.
pub(crate) struct PreparedGenericSpecialization {
    generic: DeclRef,
    inner_content: DeclContentID,
    canonical_arguments: Box<[CompileTimeNormalForm]>,
    telescope_environment: NormalizationEnvironment,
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

    /// Instantiates a separately checked callable fact under this telescope.
    ///
    /// Consuming the generic plan makes the resulting wrapper the sole owner
    /// of the eventual commit. Candidate ranking can inspect the instantiated
    /// signature while the declaration inventory remains unchanged.
    pub(crate) fn instantiate_callable(
        self,
        context: SpecializationContext<'_>,
        template: &CallableSignature,
    ) -> PreparedCallableSpecialization {
        let normalizer = context.normalizer();
        let instantiate = |checked_type| {
            normalizer
                .normalize_checked_type(checked_type, &self.telescope_environment)
                .expect("a validated specialization must instantiate its inner callable types")
        };
        let callable_signature = CallableSignature {
            parameter_types: template
                .parameter_types()
                .iter()
                .copied()
                .map(instantiate)
                .collect(),
            return_type: instantiate(template.return_type()),
            poisoned: template.contains_error(),
        };

        PreparedCallableSpecialization {
            specialization: self,
            callable_signature,
        }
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
        let substitutions = declarations
            .intern_substitution_environment(self.generic, self.canonical_arguments)
            .map_err(
                |source| GenericSpecializationError::InvalidSpecializationEnvironment {
                    generic: self.generic,
                    source,
                },
            )?;

        Ok(DeclRef::new(self.inner_content, substitutions))
    }
}

/// A callable fact instantiated by one still-uncommitted generic application.
///
/// This is deliberately a composition rather than a field on
/// [`PreparedGenericSpecialization`]. It records that the selected inner
/// declaration happens to be callable while preserving the content-neutral
/// specialization boundary.
pub(crate) struct PreparedCallableSpecialization {
    specialization: PreparedGenericSpecialization,
    callable_signature: CallableSignature,
}

impl PreparedCallableSpecialization {
    pub(crate) fn generic(&self) -> DeclRef {
        self.specialization.generic()
    }

    pub(crate) fn inner_content(&self) -> DeclContentID {
        self.specialization.inner_content()
    }

    pub(crate) fn callable_signature(&self) -> &CallableSignature {
        &self.callable_signature
    }

    #[allow(
        clippy::result_large_err,
        reason = "the public specialization error retains normalized dependent types for diagnostics"
    )]
    pub(crate) fn commit(
        self,
        declarations: &mut DeclarationIndex,
    ) -> Result<DeclRef, GenericSpecializationError> {
        self.specialization.commit(declarations)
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
    /// The explicit argument list does not parallel the complete telescope.
    WrongArgumentCount {
        generic: DeclRef,
        expected: usize,
        actual: usize,
    },
    /// One argument requires runtime evaluation even though all generic
    /// arguments must belong to the compile-time category.
    RuntimeOnlyArgument {
        generic: DeclRef,
        parameter: DeclRef,
        argument_index: usize,
        checked_type: CheckedTypeTerm,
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
            | Self::ParameterTypeNormalization { argument_index, .. }
            | Self::PoisonedParameterType { argument_index, .. }
            | Self::ArgumentNormalization { argument_index, .. }
            | Self::PoisonedArgument { argument_index, .. }
            | Self::ArgumentTypeNormalization { argument_index, .. }
            | Self::PoisonedArgumentType { argument_index, .. }
            | Self::ArgumentTypeMismatch { argument_index, .. }
            | Self::TypeRelationFailed { argument_index, .. } => Some(*argument_index),
            Self::ForeignDeclaration { .. }
            | Self::NotGeneric { .. }
            | Self::MissingGenericSignature { .. }
            | Self::WrongArgumentCount { .. }
            | Self::EnvironmentNormalization { .. }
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
            Self::RuntimeOnlyArgument { argument_index, .. } => write!(
                formatter,
                "generic argument {} requires runtime evaluation",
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
            | Self::ParameterTypeNormalization { source, .. }
            | Self::ArgumentNormalization { source, .. }
            | Self::ArgumentTypeNormalization { source, .. } => Some(source),
            Self::TypeRelationFailed { source, .. } => Some(source),
            Self::InvalidSpecializationEnvironment { source, .. } => Some(source),
            Self::ForeignDeclaration { .. }
            | Self::NotGeneric { .. }
            | Self::MissingGenericSignature { .. }
            | Self::WrongArgumentCount { .. }
            | Self::RuntimeOnlyArgument { .. }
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
    let arguments = arguments.into_iter().collect::<Vec<_>>();
    let expected_count = template_signature.parameters().len();

    if arguments.len() != expected_count {
        return Err(GenericSpecializationError::WrongArgumentCount {
            generic,
            expected: expected_count,
            actual: arguments.len(),
        });
    }

    debug_assert_eq!(
        generic_content.parameters().len(),
        expected_count,
        "indexed generic content and its checked signature must describe one telescope",
    );

    let normalizer = context.normalizer();
    let base_environment = normalizer
        .environment_for(generic.substitutions())
        .map_err(
            |source| GenericSpecializationError::EnvironmentNormalization { generic, source },
        )?;
    let mut telescope_environment = base_environment.clone();
    let mut canonical_arguments = Vec::with_capacity(expected_count);

    for (argument_index, (parameter, argument)) in template_signature
        .parameters()
        .iter()
        .copied()
        .zip(arguments)
        .enumerate()
    {
        let template_parameter = parameter.declaration();
        let contextual_parameter =
            DeclRef::new(template_parameter.content(), generic.substitutions());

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

        let actual_type = normalizer
            .normalize_type_of(argument, &base_environment)
            .map_err(
                |source| GenericSpecializationError::ArgumentTypeNormalization {
                    generic,
                    parameter: contextual_parameter,
                    argument_index,
                    source,
                },
            )?;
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

    Ok(PreparedGenericSpecialization {
        generic,
        inner_content: generic_content.inner_content(),
        canonical_arguments: canonical_arguments.into_boxed_slice(),
        telescope_environment,
    })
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
