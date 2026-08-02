//! Shared materialization of declaration-sealed nominal applications.
//!
//! # Problem
//!
//! A rigid generic signature may contain nested nominal types whose concrete
//! applications do not exist until the signature is substituted. The
//! compile-time normalizer deliberately remains pure: it reports the exact
//! unsupported normal form rather than mutating declaration and type stores.
//! Struct fields, enum payloads, and specialized callable signatures all need
//! the same bridge from that normalized knowledge to canonical semantic type
//! identity.
//!
//! # Ownership and boundary
//!
//! This module owns that bridge for both structs and enums. It accepts only an
//! unconstrained source generic specialization whose arguments are already
//! canonical normal forms, commits its exact declaration environment, and
//! interns the selected inner nominal type through the ordinary declaration
//! selection and presentation policies. It does not re-resolve source syntax,
//! infer arguments, or manufacture conformance evidence.
//!
//! Healthy normalized forms outside that deliberately narrow capability return
//! [`AppliedNominalInstantiationCapability`]. Broken relationships between
//! already-checked identities return [`AppliedNominalInstantiationInvariant`]
//! and remain compiler failures at their callers. Successful publication must
//! immediately make the original normal form projectable, which gives the
//! retry loop in [`SemanticChecker::instantiate_checked_type`] a monotonic
//! progress invariant.

use super::*;
use crate::compile_time::CheckedTypeNormalizationError;

/// A deliberate prototype boundary reached while instantiating nominal types.
///
/// These cases describe healthy checked type structure that nominal
/// instantiation cannot materialize. Construction and projection may translate
/// them into source-facing capability diagnostics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum AppliedNominalInstantiationCapability {
    /// A normalized type form is valid but is not a supported nominal application.
    UnsupportedNormalForm { normal: CompileTimeNormalForm },
    /// Materializing this application requires conformance evidence.
    ConstrainedNominalApplication { generic: DeclRef },
}

impl std::fmt::Display for AppliedNominalInstantiationCapability {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedNormalForm { .. } => formatter.write_str(
                "this normalized component type is outside the current applied-nominal capability",
            ),
            Self::ConstrainedNominalApplication { .. } => formatter.write_str(
                "conformance evidence for this nested generic nominal application is not materialized yet",
            ),
        }
    }
}

/// A violated checked-program invariant during applied-nominal instantiation.
///
/// Unlike [`AppliedNominalInstantiationCapability`], these variants are not
/// source limitations and must never be softened into a diagnostic that lets
/// checking continue with different meaning.
#[derive(Debug)]
pub(super) enum AppliedNominalInstantiationInvariant {
    ExpectedStructType {
        checked_type: CheckedTypeTerm,
    },
    ExpectedEnumType {
        checked_type: CheckedTypeTerm,
    },
    NormalizationEnvironment {
        source: CompileTimeNormalizationError,
    },
    CheckedTypeNormalization {
        source: CheckedTypeNormalizationError,
    },
    UnknownGenericContent {
        generic: DeclRef,
    },
    MissingNominalContent {
        generic: DeclRef,
    },
    PoisonedGenericSignature {
        generic: DeclRef,
    },
    SpecializationEnvironment {
        generic: DeclRef,
        source: SubstitutionEnvironmentError,
    },
    NominalSelection {
        generic: DeclRef,
        source: DeclarationSelectionError,
    },
    MaterializationDidNotPublish {
        normal: CompileTimeNormalForm,
    },
}

impl std::fmt::Display for AppliedNominalInstantiationInvariant {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExpectedStructType { checked_type } => write!(
                formatter,
                "struct-signature instantiation received non-struct type {checked_type:?}"
            ),
            Self::ExpectedEnumType { checked_type } => write!(
                formatter,
                "enum-signature instantiation received non-enum type {checked_type:?}"
            ),
            Self::NormalizationEnvironment { source } => {
                write!(
                    formatter,
                    "could not recover the selected environment: {source}"
                )
            }
            Self::CheckedTypeNormalization { source } => {
                write!(
                    formatter,
                    "canonical checked-type normalization failed: {source}"
                )
            }
            Self::UnknownGenericContent { generic } => {
                write!(
                    formatter,
                    "normalization selected unknown generic content {generic:?}"
                )
            }
            Self::MissingNominalContent { generic } => {
                write!(
                    formatter,
                    "generic declaration {generic:?} does not wrap nominal type content"
                )
            }
            Self::PoisonedGenericSignature { generic } => {
                write!(
                    formatter,
                    "generic declaration {generic:?} has a poisoned signature"
                )
            }
            Self::SpecializationEnvironment { generic, source } => write!(
                formatter,
                "could not publish the normalized frame for {generic:?}: {source}"
            ),
            Self::NominalSelection { generic, source } => write!(
                formatter,
                "normalized frame for {generic:?} did not select its nominal type: {source}"
            ),
            Self::MaterializationDidNotPublish { normal } => write!(
                formatter,
                "materializing {normal:?} did not publish a projectable nominal type"
            ),
        }
    }
}

/// Typed outcome of deriving a substituted nominal signature component.
#[derive(Debug)]
pub(super) enum AppliedNominalInstantiationError {
    Capability(Box<AppliedNominalInstantiationCapability>),
    Invariant(Box<AppliedNominalInstantiationInvariant>),
}

impl AppliedNominalInstantiationError {
    fn capability(capability: AppliedNominalInstantiationCapability) -> Self {
        Self::Capability(Box::new(capability))
    }

    pub(super) fn invariant(invariant: AppliedNominalInstantiationInvariant) -> Self {
        Self::Invariant(Box::new(invariant))
    }
}

impl SemanticChecker<'_> {
    /// Substitutes one checked type through the canonical normalization kernel.
    ///
    /// The kernel remains the sole authority for traversing function, tuple,
    /// and atomic type structure. When it reaches one valid nominal normal form
    /// with no canonical type yet, this loop materializes exactly that
    /// declaration-sealed application and retries. Every retry therefore makes
    /// one monotonic type-store advance; no parallel structural normalizer can
    /// drift from the kernel's rules.
    pub(super) fn instantiate_checked_type(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        checked_type: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> Result<CheckedTypeTerm, AppliedNominalInstantiationError> {
        loop {
            let normalized = CompileTimeNormalizer::new(
                &self.types,
                &self.declarations,
                &self.protocols,
                &self.semantic_database,
                &self.compile_time_terms,
            )
            .normalize_checked_type(checked_type, environment);
            match normalized {
                Ok(normalized) => return Ok(normalized),
                Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal }) => {
                    self.materialize_normalized_nominal_type(parent_root, &normal)?;
                }
                Err(source) => {
                    return Err(AppliedNominalInstantiationError::invariant(
                        AppliedNominalInstantiationInvariant::CheckedTypeNormalization { source },
                    ));
                }
            }
        }
    }

    /// Publishes one declaration-sealed nominal type requested by normalization.
    ///
    /// This is the only mutation outside the canonical checked-type normalizer.
    /// It accepts only an unconstrained source generic whose normalized
    /// arguments already form canonical knowledge. The resulting reverse map
    /// must immediately project the same normal form, which proves that the
    /// retry in [`Self::instantiate_checked_type`] will advance.
    fn materialize_normalized_nominal_type(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        normal: &CompileTimeNormalForm,
    ) -> Result<(), AppliedNominalInstantiationError> {
        let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: generic,
            arguments,
        }) = normal
        else {
            return Err(AppliedNominalInstantiationError::capability(
                AppliedNominalInstantiationCapability::UnsupportedNormalForm {
                    normal: normal.clone(),
                },
            ));
        };
        let generic_content = self.declarations.content(generic.content()).ok_or({
            AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::UnknownGenericContent { generic: *generic },
            )
        })?;
        let DeclContentKind::Generic(generic_data) = generic_content.kind() else {
            return Err(AppliedNominalInstantiationError::capability(
                AppliedNominalInstantiationCapability::UnsupportedNormalForm {
                    normal: normal.clone(),
                },
            ));
        };
        let inner_content = generic_data.inner_content();
        let inner_kind = self
            .declarations
            .content(inner_content)
            .ok_or({
                AppliedNominalInstantiationError::invariant(
                    AppliedNominalInstantiationInvariant::MissingNominalContent {
                        generic: *generic,
                    },
                )
            })?
            .kind()
            .clone();
        let generic_signature = self.query_generic_signature(parent_root, *generic);
        if generic_signature.contains_error() {
            return Err(AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::PoisonedGenericSignature {
                    generic: *generic,
                },
            ));
        }
        if !generic_signature.requirements().is_empty() {
            return Err(AppliedNominalInstantiationError::capability(
                AppliedNominalInstantiationCapability::ConstrainedNominalApplication {
                    generic: *generic,
                },
            ));
        }

        let substitutions = self
            .declarations
            .intern_substitution_environment(*generic, arguments.clone(), Box::new([]))
            .map_err(|source| {
                AppliedNominalInstantiationError::invariant(
                    AppliedNominalInstantiationInvariant::SpecializationEnvironment {
                        generic: *generic,
                        source,
                    },
                )
            })?;
        let declaration = DeclRef::new(inner_content, substitutions);
        match inner_kind {
            DeclContentKind::Struct(struct_data) => {
                let structure = struct_data.struct_id();
                if let Some(existing) = self
                    .types
                    .struct_type_for_declaration(structure, declaration)
                {
                    debug_assert_eq!(
                        self.types.project_type_normal_form(normal),
                        Some(existing),
                        "an existing nominal application retains its normal-form reverse map",
                    );
                    return Ok(());
                }
                let selection = self
                    .declarations
                    .select_struct_type(structure, declaration)
                    .map_err(|source| {
                        AppliedNominalInstantiationError::invariant(
                            AppliedNominalInstantiationInvariant::NominalSelection {
                                generic: *generic,
                                source,
                            },
                        )
                    })?;
                let canonical_name =
                    self.type_presentation
                        .struct_name(&self.types, &self.declarations, &selection);
                self.types.intern_struct_type(
                    selection,
                    canonical_name,
                    &mut self.compile_time_terms,
                );
            }
            DeclContentKind::Enum(enum_data) => {
                let enumeration = enum_data.enum_id();
                if let Some(existing) = self
                    .types
                    .enum_type_for_declaration(enumeration, declaration)
                {
                    debug_assert_eq!(
                        self.types.project_type_normal_form(normal),
                        Some(existing),
                        "an existing nominal application retains its normal-form reverse map",
                    );
                    return Ok(());
                }
                let selection = self
                    .declarations
                    .select_enum_type(enumeration, declaration)
                    .map_err(|source| {
                        AppliedNominalInstantiationError::invariant(
                            AppliedNominalInstantiationInvariant::NominalSelection {
                                generic: *generic,
                                source,
                            },
                        )
                    })?;
                let canonical_name =
                    self.type_presentation
                        .enum_name(&self.types, &self.declarations, &selection);
                self.types.intern_enum_type(
                    selection,
                    canonical_name,
                    &mut self.compile_time_terms,
                );
            }
            _ => {
                return Err(AppliedNominalInstantiationError::capability(
                    AppliedNominalInstantiationCapability::UnsupportedNormalForm {
                        normal: normal.clone(),
                    },
                ));
            }
        }
        if self.types.project_type_normal_form(normal).is_none() {
            return Err(AppliedNominalInstantiationError::invariant(
                AppliedNominalInstantiationInvariant::MaterializationDidNotPublish {
                    normal: normal.clone(),
                },
            ));
        }
        Ok(())
    }
}
