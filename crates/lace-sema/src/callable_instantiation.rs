//! Pure callable-type instantiation and selected-candidate materialization.
//!
//! Generic telescope solving produces canonical compile-time arguments before
//! overload ranking knows which candidate will win. Substituting those
//! arguments can expose a function, tuple, authenticated fixed array, or
//! applied nominal type that has no durable `TypeID` yet. Publishing that
//! identity during preparation would let rejected candidates change later
//! program meaning; refusing the type would instead make valid calls depend on
//! an unrelated earlier annotation.
//!
//! This module bridges those constraints with a **prepared checked type**: a
//! typed tree containing existing checked leaves and immutable recipes for
//! pending structure. Preparation only reads the normalizer, declaration
//! graph, semantic facts, and type-store reverse maps. Ranking projects a tree
//! to an existing checked type only when every dependency is already durable.
//! After selection, one consuming materializer walks nested structural and
//! nominal recipes dependency-first and then invokes the existing declaration,
//! compile-time term, and type interners. The durable callable query runs only
//! after that commit and can therefore recover the exact concrete signature.

use std::collections::HashSet;
use std::error::Error;
use std::fmt;

use crate::compile_time::CheckedTypeNormalizationError;
use crate::specialization::{
    GenericSpecializationError, PreparedGenericSpecialization, SpecializationContext,
};
use crate::type_presentation::NominalTypePresentation;
use crate::{
    CallableEffects, CallableParameterSignature, CallableSignature, CheckedTypeTerm,
    CompileTimeNormalForm, CompileTimeNormalizationError, CompileTimeTerm, CompileTimeTermStore,
    ConcreteValue, ConformanceEvidence, DeclContentID, DeclContentKind, DeclRef, DeclarationIndex,
    DeclarationSelectionError, EnumID, NeutralCompileTimeTerm, NormalizationEnvironment,
    ParameterPassingMode, SemanticFact, SemanticQuery, StructID, TypeData, TypeStore,
    TypeStoreError,
};

/// One checked type instantiated without publishing canonical type identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PreparedCheckedType {
    /// A canonical checked type that already belongs to the semantic program.
    Existing {
        checked_type: CheckedTypeTerm,
        /// The normalized value under the pending callable telescope.
        ///
        /// Nongeneric callable facts do not need this witness. Prepared
        /// generic arguments retain it so an enclosing nominal application
        /// can be assembled without reifying the normal form into the term DAG.
        normal: Option<CompileTimeNormalForm>,
    },
    /// A function type whose normalized children may still be pending.
    Function {
        parameters: Box<[PreparedCallableParameter]>,
        effects: CallableEffects,
        result_type: Box<PreparedCheckedType>,
    },
    /// A nonempty tuple type whose normalized elements may still be pending.
    Tuple(Box<[PreparedCheckedType]>),
    /// An authenticated fixed array awaiting selected-candidate commit.
    Array(Box<PreparedArrayType>),
    /// A validated applied nominal type awaiting selected-candidate commit.
    AppliedNominal(Box<PreparedAppliedNominalType>),
}

/// One callable parameter whose type is prepared but not necessarily interned.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedCallableParameter {
    external_label: Option<String>,
    passing_mode: ParameterPassingMode,
    checked_type: PreparedCheckedType,
}

impl PreparedCallableParameter {
    fn new(
        external_label: Option<String>,
        passing_mode: ParameterPassingMode,
        checked_type: PreparedCheckedType,
    ) -> Self {
        Self {
            external_label,
            passing_mode,
            checked_type,
        }
    }

    /// Returns the external label used by argument matching.
    pub(crate) fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the canonical transfer contract of this parameter slot.
    pub(crate) fn passing_mode(&self) -> ParameterPassingMode {
        self.passing_mode
    }

    /// Returns the prepared checked type of this parameter slot.
    pub(crate) fn checked_type(&self) -> &PreparedCheckedType {
        &self.checked_type
    }
}

/// A callable signature normalized without acquiring speculative type IDs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedCallableSignature {
    parameters: Box<[PreparedCallableParameter]>,
    effects: CallableEffects,
    return_type: PreparedCheckedType,
    poisoned: bool,
}

impl PreparedCallableSignature {
    /// Wraps a nongeneric callable whose complete signature is already durable.
    pub(crate) fn existing(signature: &CallableSignature) -> Self {
        Self {
            parameters: signature
                .parameters()
                .iter()
                .map(|parameter| {
                    PreparedCallableParameter::new(
                        parameter.external_label().map(str::to_owned),
                        parameter.passing_mode(),
                        PreparedCheckedType::Existing {
                            checked_type: parameter.checked_type(),
                            normal: None,
                        },
                    )
                })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            effects: signature.effects(),
            return_type: PreparedCheckedType::Existing {
                checked_type: signature.return_type(),
                normal: None,
            },
            poisoned: signature.contains_error(),
        }
    }

    /// Returns prepared parameter contracts in declaration order.
    pub(crate) fn parameters(&self) -> &[PreparedCallableParameter] {
        &self.parameters
    }

    /// Returns the prepared result type.
    pub(crate) fn return_type(&self) -> &PreparedCheckedType {
        &self.return_type
    }

    /// Publishes every pending type and returns one concrete callable signature.
    pub(crate) fn materialize(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CallableSignature, CallableMaterializationError> {
        let parameters = self
            .parameters
            .into_vec()
            .into_iter()
            .map(|parameter| {
                Ok(CallableParameterSignature::new(
                    parameter.external_label,
                    parameter.passing_mode,
                    parameter
                        .checked_type
                        .materialize(presentation, types, declarations, terms)?,
                ))
            })
            .collect::<Result<Vec<_>, CallableMaterializationError>>()?;
        let return_type = self
            .return_type
            .materialize(presentation, types, declarations, terms)?;
        Ok(CallableSignature {
            parameters,
            effects: self.effects,
            return_type,
            poisoned: self.poisoned,
        })
    }
}

/// A callable fact instantiated by one still-uncommitted generic application.
///
/// Composition preserves the declaration-kind-neutral specialization core:
/// generic telescope evidence commits one callee frame, while this module
/// separately commits the prepared types needed by that callable fact.
pub(crate) struct PreparedCallableSpecialization {
    specialization: PreparedGenericSpecialization,
    callable_signature: PreparedCallableSignature,
}

impl PreparedCallableSpecialization {
    /// Instantiates a callable template beneath one validated generic telescope.
    pub(crate) fn prepare(
        specialization: PreparedGenericSpecialization,
        context: SpecializationContext<'_>,
        template: &CallableSignature,
    ) -> Result<Self, CallableSpecializationInstantiationError> {
        let generic = specialization.generic();
        let environment = specialization.telescope_environment();
        let instantiate = |checked_type| {
            prepare_checked_type(context, checked_type, environment).map_err(
                |source| match source {
                    CheckedTypeNormalizationError::UnsupportedNormalForm { normal } => {
                        CallableSpecializationInstantiationError::Capability(Box::new(
                            GenericSpecializationError::CallableTypeInstantiation {
                                generic,
                                normal,
                            },
                        ))
                    }
                    CheckedTypeNormalizationError::NegativeArrayCount {
                        count,
                        source_parameter: Some(parameter),
                    } if let Some(argument_index) =
                        generic_parameter_index(context, generic, parameter) =>
                    {
                        CallableSpecializationInstantiationError::Refuted(Box::new(
                            GenericSpecializationError::NegativeCallableArrayCount {
                                generic,
                                parameter,
                                argument_index,
                                count,
                            },
                        ))
                    }
                    CheckedTypeNormalizationError::ArrayElementIsNotDataType {
                        source_parameter: Some(parameter),
                    } if let Some(argument_index) =
                        generic_parameter_index(context, generic, parameter) =>
                    {
                        CallableSpecializationInstantiationError::Refuted(Box::new(
                            GenericSpecializationError::CallableArrayElementIsNotDataType {
                                generic,
                                parameter,
                                argument_index,
                            },
                        ))
                    }
                    source @ (CheckedTypeNormalizationError::Normalization(_)
                    | CheckedTypeNormalizationError::NegativeArrayCount { .. }
                    | CheckedTypeNormalizationError::ArrayElementIsNotDataType {
                        ..
                    }
                    | CheckedTypeNormalizationError::TypeProjection { .. }
                    | CheckedTypeNormalizationError::TypeConstruction { .. }) => {
                        CallableSpecializationInstantiationError::Invariant {
                            generic,
                            source: Box::new(source),
                        }
                    }
                },
            )
        };
        let callable_signature = PreparedCallableSignature {
            parameters: template
                .parameters()
                .iter()
                .map(|parameter| {
                    Ok(PreparedCallableParameter::new(
                        parameter.external_label().map(str::to_owned),
                        parameter.passing_mode(),
                        instantiate(parameter.checked_type())?,
                    ))
                })
                .collect::<Result<Vec<_>, CallableSpecializationInstantiationError>>()?
                .into_boxed_slice(),
            effects: template.effects(),
            return_type: instantiate(template.return_type())?,
            poisoned: template.contains_error(),
        };
        Ok(Self {
            specialization,
            callable_signature,
        })
    }

    /// Returns the generic declaration whose application is still pending.
    pub(crate) fn generic(&self) -> DeclRef {
        self.specialization.generic()
    }

    /// Returns the selected inner callable content.
    pub(crate) fn inner_content(&self) -> DeclContentID {
        self.specialization.inner_content()
    }

    /// Returns the pure signature inspected by candidate ranking.
    pub(crate) fn callable_signature(&self) -> &PreparedCallableSignature {
        &self.callable_signature
    }

    /// Instantiates requirement structure under the same pending telescope.
    pub(crate) fn instantiate_normal_form(
        &self,
        context: SpecializationContext<'_>,
        normal: &CompileTimeNormalForm,
    ) -> Result<CompileTimeNormalForm, CompileTimeNormalizationError> {
        self.specialization.instantiate_normal_form(context, normal)
    }

    /// Attaches the selected candidate's complete conformance proof tuple.
    #[allow(
        clippy::result_large_err,
        reason = "the public specialization error retains normalized dependent types for diagnostics"
    )]
    pub(crate) fn with_evidence(
        self,
        context: SpecializationContext<'_>,
        evidence: Box<[ConformanceEvidence]>,
    ) -> Result<Self, GenericSpecializationError> {
        Ok(Self {
            specialization: self.specialization.with_evidence(context, evidence)?,
            callable_signature: self.callable_signature,
        })
    }

    /// Commits the callee frame, then materializes its prepared callable types.
    ///
    /// The selected solver world and concrete conformance witnesses must
    /// already be committed by the caller. This operation is consequently the
    /// first point where the pending callable may extend semantic stores.
    pub(crate) fn commit(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<(DeclRef, CallableSignature), CallableMaterializationError> {
        let declaration = self
            .specialization
            .commit(declarations)
            .map_err(|source| CallableMaterializationError::Specialization(Box::new(source)))?;
        let signature =
            self.callable_signature
                .materialize(presentation, types, declarations, terms)?;
        Ok((declaration, signature))
    }
}

/// Failure to produce a typed prepared callable from checked structural facts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CallableSpecializationInstantiationError {
    /// A concrete source argument violates a structural callable contract.
    Refuted(Box<GenericSpecializationError>),
    /// The normalized shape is a deliberate unsupported compiler capability.
    Capability(Box<GenericSpecializationError>),
    /// Canonical normalization or projection violated checked-program facts.
    Invariant {
        generic: DeclRef,
        source: Box<CheckedTypeNormalizationError>,
    },
}

impl fmt::Display for CallableSpecializationInstantiationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refuted(error) | Self::Capability(error) => error.fmt(formatter),
            Self::Invariant { generic, source } => write!(
                formatter,
                "callable specialization for {generic:?} violated checked-type normalization invariants: {source}"
            ),
        }
    }
}

/// One authenticated fixed-array application prepared without interning it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedArrayType {
    constructor: crate::CoreArrayConstructorID,
    count: CompileTimeNormalForm,
    element: PreparedCheckedType,
}

/// Failure after selection while publishing one prepared callable.
///
/// Preparation validates all structural ownership it can inspect without
/// mutation, so every variant represents an invariant at the final commit
/// seam rather than a reason to reconsider overload ranking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CallableMaterializationError {
    /// The existing generic specialization interner rejected a sealed recipe.
    Specialization(Box<GenericSpecializationError>),
    /// A prepared function, tuple, or fixed array could not be constructed.
    TypeConstruction(TypeStoreError),
    /// The declaration graph rejected a validated nominal type selection.
    InvalidAppliedNominalSelection {
        generic: DeclRef,
        source: DeclarationSelectionError,
    },
}

impl fmt::Display for CallableMaterializationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Specialization(source) => source.fmt(formatter),
            Self::TypeConstruction(_) => {
                formatter.write_str("could not publish a prepared structural callable type")
            }
            Self::InvalidAppliedNominalSelection { .. } => {
                formatter.write_str("could not publish a prepared applied nominal type")
            }
        }
    }
}

impl Error for CallableMaterializationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Specialization(source) => Some(source),
            Self::TypeConstruction(source) => Some(source),
            Self::InvalidAppliedNominalSelection { source, .. } => Some(source),
        }
    }
}

/// A validated nominal application retained until candidate selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedAppliedNominalType {
    source: PreparedNominalSource,
    generic: DeclRef,
    inner_content: DeclContentID,
    arguments: Box<[PreparedNominalArgument]>,
}

/// One generic argument whose normalized type identity may still be pending.
///
/// Ordinary compile-time values are already canonical after pure
/// normalization. Type-valued arguments retain a structural recipe instead:
/// encoding a tuple or function as a normal form requires a durable `TypeID`,
/// and preparation is expressly forbidden from allocating that identity.
#[derive(Clone, Debug, Eq, PartialEq)]
enum PreparedNominalArgument {
    CompileTime(CompileTimeNormalForm),
    Type(PreparedCheckedType),
}

/// Source nominal identity retained by one pending applied type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PreparedNominalSource {
    Struct(StructID),
    Enum(EnumID),
}

impl PreparedCheckedType {
    /// Returns whether every possible materialization is runtime data.
    ///
    /// Nominal applications and arrays are data by construction. Function
    /// types are classifiers rather than data, while tuples preserve the
    /// ordinary element-wise data contract. This pure predicate lets array
    /// substitution reject a non-data element before candidate selection.
    fn denotes_data_type(&self, types: &TypeStore) -> bool {
        match self {
            Self::Existing { checked_type, .. } => types.is_data_type(*checked_type),
            Self::Function { .. } => false,
            Self::Tuple(elements) => elements
                .iter()
                .all(|element| element.denotes_data_type(types)),
            Self::Array(_) | Self::AppliedNominal(_) => true,
        }
    }

    /// Finds this exact type when every dependency already has canonical identity.
    ///
    /// The lookup is deliberately read-only: a miss keeps the candidate
    /// pending instead of populating a `TypeStore` interior-mutability cache.
    pub(crate) fn find_existing(&self, types: &TypeStore) -> Option<CheckedTypeTerm> {
        match self {
            Self::Existing { checked_type, .. } => Some(*checked_type),
            Self::Function {
                parameters,
                effects,
                result_type,
            } => {
                let parameters = parameters
                    .iter()
                    .map(|parameter| {
                        Some(CallableParameterSignature::new(
                            parameter.external_label().map(str::to_owned),
                            parameter.passing_mode(),
                            parameter.checked_type().find_existing(types)?,
                        ))
                    })
                    .collect::<Option<Vec<_>>>()?;
                types.find_function_type(parameters, *effects, result_type.find_existing(types)?)
            }
            Self::Tuple(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| element.find_existing(types))
                    .collect::<Option<Vec<_>>>()?;
                types.find_tuple_type(elements)
            }
            Self::Array(array) => array.find_existing(types),
            Self::AppliedNominal(application) => application.find_existing(types),
        }
    }

    /// Finds this type together with its canonical compile-time representation.
    ///
    /// This stricter projection is used only when the type is itself a generic
    /// argument. Every successful result can therefore be embedded directly
    /// into an enclosing specialization normal form without publishing a term.
    fn find_existing_with_normal(
        &self,
        types: &TypeStore,
    ) -> Option<(CheckedTypeTerm, CompileTimeNormalForm)> {
        match self {
            Self::Existing {
                checked_type,
                normal: Some(normal),
            } => Some((*checked_type, normal.clone())),
            Self::Existing { normal: None, .. } => None,
            Self::Function { .. } | Self::Tuple(_) => {
                let checked_type = self.find_existing(types)?;
                Some((
                    checked_type,
                    CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                        checked_type.type_id(),
                    )),
                ))
            }
            Self::Array(array) => array.find_existing_with_normal(types),
            Self::AppliedNominal(application) => application.find_existing_with_normal(types),
        }
    }

    /// Publishes one selected type after recursively committing its dependencies.
    fn materialize(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CheckedTypeTerm, CallableMaterializationError> {
        if let Some(existing) = self.find_existing(types) {
            return Ok(existing);
        }
        match self {
            Self::Existing { checked_type, .. } => Ok(checked_type),
            Self::Function {
                parameters,
                effects,
                result_type,
            } => {
                let parameters = parameters
                    .into_vec()
                    .into_iter()
                    .map(|parameter| {
                        Ok(CallableParameterSignature::new(
                            parameter.external_label,
                            parameter.passing_mode,
                            parameter.checked_type.materialize(
                                presentation,
                                types,
                                declarations,
                                terms,
                            )?,
                        ))
                    })
                    .collect::<Result<Vec<_>, CallableMaterializationError>>()?;
                let result_type =
                    result_type.materialize(presentation, types, declarations, terms)?;
                types
                    .intern_function_type(parameters, effects, result_type)
                    .map_err(CallableMaterializationError::TypeConstruction)
            }
            Self::Tuple(elements) => {
                let elements = elements
                    .into_vec()
                    .into_iter()
                    .map(|element| element.materialize(presentation, types, declarations, terms))
                    .collect::<Result<Vec<_>, _>>()?;
                types
                    .intern_tuple_type(elements)
                    .map_err(CallableMaterializationError::TypeConstruction)
            }
            Self::Array(array) => (*array).materialize(presentation, types, declarations, terms),
            Self::AppliedNominal(application) => {
                (*application).materialize(presentation, types, declarations, terms)
            }
        }
    }

    /// Publishes this type and returns the exact normal form that denotes it.
    ///
    /// Structural types acquire their concrete type-value normal only after
    /// their children have committed. Applied nominal types instead retain
    /// their specialization normal, preserving the language-level generic
    /// identity rather than replacing it with an implementation `TypeID`.
    fn materialize_with_normal(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<(CheckedTypeTerm, CompileTimeNormalForm), CallableMaterializationError> {
        if let Some(existing) = self.find_existing_with_normal(types) {
            return Ok(existing);
        }
        match self {
            Self::Existing {
                checked_type,
                normal: Some(normal),
            } => Ok((checked_type, normal)),
            Self::Existing { normal: None, .. } => {
                unreachable!("only generic preparation embeds an existing type as an argument")
            }
            Self::AppliedNominal(application) => {
                (*application).materialize_with_normal(presentation, types, declarations, terms)
            }
            Self::Array(array) => {
                (*array).materialize_with_normal(presentation, types, declarations, terms)
            }
            recipe @ (Self::Function { .. } | Self::Tuple(_)) => {
                let checked_type = recipe.materialize(presentation, types, declarations, terms)?;
                Ok((
                    checked_type,
                    CompileTimeNormalForm::Concrete(ConcreteValue::type_value(
                        checked_type.type_id(),
                    )),
                ))
            }
        }
    }
}

impl PreparedArrayType {
    /// Returns the normalized cardinality retained by this unpublished Array.
    ///
    /// Candidate applicability may compare this value with literal arity, but
    /// it must not turn the enclosing Array recipe into durable type identity.
    pub(crate) fn count(&self) -> &CompileTimeNormalForm {
        &self.count
    }

    /// Returns the prepared element contract of this unpublished Array.
    ///
    /// Structural literal probing descends through this borrowed recipe. The
    /// selected callable remains the sole owner allowed to materialize it.
    pub(crate) fn element(&self) -> &PreparedCheckedType {
        &self.element
    }

    /// Reassembles the exact structural normal when the element already exists.
    fn find_existing_with_normal(
        &self,
        types: &TypeStore,
    ) -> Option<(CheckedTypeTerm, CompileTimeNormalForm)> {
        let (_, element) = self.element.find_existing_with_normal(types)?;
        let normal = CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: self.constructor.declaration(),
            arguments: [self.count.clone(), element].into(),
        });
        Some((types.project_type_normal_form(&normal)?, normal))
    }

    /// Finds a previously published array without extending the type store.
    fn find_existing(&self, types: &TypeStore) -> Option<CheckedTypeTerm> {
        self.find_existing_with_normal(types)
            .map(|(checked_type, _)| checked_type)
    }

    /// Commits the element first, then publishes one authenticated array.
    fn materialize_with_normal(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<(CheckedTypeTerm, CompileTimeNormalForm), CallableMaterializationError> {
        let (element, element_normal) =
            self.element
                .materialize_with_normal(presentation, types, declarations, terms)?;
        let normal = CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: self.constructor.declaration(),
            arguments: [self.count.clone(), element_normal].into(),
        });
        if let Some(existing) = types.project_type_normal_form(&normal) {
            return Ok((existing, normal));
        }
        let checked = types
            .intern_array_type(self.constructor, self.count, element, terms)
            .map_err(CallableMaterializationError::TypeConstruction)?;
        assert_eq!(
            types.project_type_normal_form(&normal),
            Some(checked),
            "selected array materialization publishes its exact canonical normal form",
        );
        Ok((checked, normal))
    }

    /// Publishes one selected array and discards its compile-time witness.
    fn materialize(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CheckedTypeTerm, CallableMaterializationError> {
        self.materialize_with_normal(presentation, types, declarations, terms)
            .map(|(checked_type, _)| checked_type)
    }
}

impl PreparedAppliedNominalType {
    /// Finds an already-published application without mutating semantic stores.
    fn find_existing(&self, types: &TypeStore) -> Option<CheckedTypeTerm> {
        self.find_existing_with_normal(types)
            .map(|(checked_type, _)| checked_type)
    }

    /// Reassembles the application normal only when all type arguments exist.
    fn find_existing_with_normal(
        &self,
        types: &TypeStore,
    ) -> Option<(CheckedTypeTerm, CompileTimeNormalForm)> {
        let arguments = self
            .arguments
            .iter()
            .map(|argument| argument.find_existing_normal(types))
            .collect::<Option<Vec<_>>>()?;
        let normal = CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: self.generic,
            arguments: arguments.into_boxed_slice(),
        });
        Some((types.project_type_normal_form(&normal)?, normal))
    }

    /// Commits type-valued arguments before publishing this nominal type.
    fn materialize_with_normal(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<(CheckedTypeTerm, CompileTimeNormalForm), CallableMaterializationError> {
        let Self {
            source,
            generic,
            inner_content,
            arguments,
        } = self;
        let arguments = arguments
            .into_vec()
            .into_iter()
            .map(|argument| argument.materialize_normal(presentation, types, declarations, terms))
            .collect::<Result<Vec<_>, _>>()?
            .into_boxed_slice();
        let normal = CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: generic,
            arguments: arguments.clone(),
        });
        if let Some(existing) = types.project_type_normal_form(&normal) {
            return Ok((existing, normal));
        }

        let substitutions = declarations
            .intern_substitution_environment(generic, arguments, Box::new([]))
            .map_err(|source| {
                CallableMaterializationError::Specialization(Box::new(
                    GenericSpecializationError::InvalidSpecializationEnvironment {
                        generic,
                        source,
                    },
                ))
            })?;
        let declaration = DeclRef::new(inner_content, substitutions);
        let checked_type = match source {
            PreparedNominalSource::Struct(structure) => {
                let selection = declarations
                    .select_struct_type(structure, declaration)
                    .map_err(|source| {
                        CallableMaterializationError::InvalidAppliedNominalSelection {
                            generic,
                            source,
                        }
                    })?;
                let canonical_name = presentation.struct_name(types, declarations, &selection);
                types.intern_struct_type(selection, canonical_name, terms)
            }
            PreparedNominalSource::Enum(enumeration) => {
                let selection = declarations
                    .select_enum_type(enumeration, declaration)
                    .map_err(|source| {
                        CallableMaterializationError::InvalidAppliedNominalSelection {
                            generic,
                            source,
                        }
                    })?;
                let canonical_name = presentation.enum_name(types, declarations, &selection);
                types.intern_enum_type(selection, canonical_name, terms)
            }
        };
        assert_eq!(
            types.project_type_normal_form(&normal),
            Some(checked_type),
            "selected nominal materialization publishes its exact canonical normal form",
        );
        Ok((checked_type, normal))
    }

    /// Publishes one selected nominal and discards its compile-time witness.
    fn materialize(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CheckedTypeTerm, CallableMaterializationError> {
        self.materialize_with_normal(presentation, types, declarations, terms)
            .map(|(checked_type, _)| checked_type)
    }
}

impl PreparedNominalArgument {
    /// Returns one argument normal when it already has durable type identity.
    fn find_existing_normal(&self, types: &TypeStore) -> Option<CompileTimeNormalForm> {
        match self {
            Self::CompileTime(normal) => Some(normal.clone()),
            Self::Type(checked_type) => checked_type
                .find_existing_with_normal(types)
                .map(|(_, normal)| normal),
        }
    }

    /// Materializes a type-valued recipe before yielding its enclosing value.
    fn materialize_normal(
        self,
        presentation: &NominalTypePresentation,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CompileTimeNormalForm, CallableMaterializationError> {
        match self {
            Self::CompileTime(normal) => Ok(normal),
            Self::Type(checked_type) => checked_type
                .materialize_with_normal(presentation, types, declarations, terms)
                .map(|(_, normal)| normal),
        }
    }
}

/// Recursively instantiates one checked type without allocating canonical IDs.
fn prepare_checked_type(
    context: SpecializationContext<'_>,
    checked_type: CheckedTypeTerm,
    environment: &NormalizationEnvironment,
) -> Result<PreparedCheckedType, CheckedTypeNormalizationError> {
    if let Some(function_type) = context.types().function_type_data(checked_type) {
        let parameters = function_type
            .parameters()
            .iter()
            .map(|parameter| {
                Ok(PreparedCallableParameter::new(
                    parameter.external_label().map(str::to_owned),
                    parameter.passing_mode(),
                    prepare_checked_type(context, parameter.checked_type(), environment)?,
                ))
            })
            .collect::<Result<Vec<_>, CheckedTypeNormalizationError>>()?;
        let result_type = prepare_checked_type(context, function_type.result_type(), environment)?;
        return Ok(PreparedCheckedType::Function {
            parameters: parameters.into_boxed_slice(),
            effects: function_type.effects(),
            result_type: Box::new(result_type),
        });
    }
    if let Some(tuple_type) = context.types().tuple_type_data(checked_type) {
        let elements = tuple_type
            .elements()
            .iter()
            .map(|element| prepare_checked_type(context, *element, environment))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(PreparedCheckedType::Tuple(elements.into_boxed_slice()));
    }

    let normal = context
        .normalizer()
        .normalize(checked_type.as_compile_time_term(), environment)
        .map_err(CheckedTypeNormalizationError::Normalization)?;
    // A generic nominal needs argument-wise preparation even when this shallow
    // normal still projects to the unspecialized template application.
    // Normalization deliberately treats concrete type values atomically, so a
    // tuple or function hidden inside an argument can still contain rigid
    // parameters that the active callable telescope replaces.
    let is_generic_application = matches!(
        normal,
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization { .. })
    );
    if let Some(TypeData::Array(array_id)) = context.types().data(checked_type.type_id()) {
        let array = context
            .types()
            .array_type(array_id)
            .expect("a checked array identity retains its structural descriptor");
        let constructor = context
            .types()
            .array_constructor(checked_type)
            .expect("a checked array retains authenticated Core provenance");
        let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration,
            arguments,
        }) = &normal
        else {
            return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
        };
        if *declaration != constructor.declaration() || arguments.len() != 2 {
            return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
        }
        match &arguments[0] {
            CompileTimeNormalForm::Concrete(value) => {
                let Some((_, _, count)) = value.as_signed_integer() else {
                    return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
                };
                if count < 0 {
                    return Err(CheckedTypeNormalizationError::NegativeArrayCount {
                        count,
                        source_parameter: rigid_parameter_from_normal(array.count()),
                    });
                }
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(_)) => {}
            CompileTimeNormalForm::Poisoned { .. } => {
                return Ok(PreparedCheckedType::Existing {
                    checked_type: context.types().error(),
                    normal: Some(normal),
                });
            }
            CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::IntrinsicApplication { .. }
                | NeutralCompileTimeTerm::Specialization { .. },
            ) => {
                return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
            }
        }
        let element = prepare_checked_type(context, array.element(), environment)?;
        if !element.denotes_data_type(context.types()) {
            return Err(CheckedTypeNormalizationError::ArrayElementIsNotDataType {
                source_parameter: non_data_source_parameter(context, array.element(), &element),
            });
        }
        return Ok(PreparedCheckedType::Array(Box::new(PreparedArrayType {
            constructor,
            count: arguments[0].clone(),
            element,
        })));
    }
    if let (true, Some(TypeData::Struct(struct_type))) = (
        is_generic_application,
        context.types().data(checked_type.type_id()),
    ) {
        let original_arguments = context
            .declarations()
            .substitution_environment(struct_type.declaration().substitutions())
            .expect("a checked applied struct retains its declaration frame")
            .arguments()
            .to_vec();
        return Ok(PreparedCheckedType::AppliedNominal(Box::new(
            prepare_applied_nominal_type(
                context,
                PreparedNominalSource::Struct(struct_type.structure()),
                &original_arguments,
                environment,
                normal,
            )?,
        )));
    }
    if let (true, Some(TypeData::Enum(enum_type))) = (
        is_generic_application,
        context.types().data(checked_type.type_id()),
    ) {
        let original_arguments = context
            .declarations()
            .substitution_environment(enum_type.declaration().substitutions())
            .expect("a checked applied enum retains its declaration frame")
            .arguments()
            .to_vec();
        return Ok(PreparedCheckedType::AppliedNominal(Box::new(
            prepare_applied_nominal_type(
                context,
                PreparedNominalSource::Enum(enum_type.enum_id()),
                &original_arguments,
                environment,
                normal,
            )?,
        )));
    }
    if let Some(existing) = context.types().project_type_normal_form(&normal) {
        return Ok(PreparedCheckedType::Existing {
            checked_type: existing,
            normal: Some(normal),
        });
    }

    let term = match normal {
        CompileTimeNormalForm::Concrete(value) => CompileTimeTerm::Concrete(value),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
            CompileTimeTerm::RigidParameter(declaration)
        }
        CompileTimeNormalForm::Poisoned { .. } => {
            return Ok(PreparedCheckedType::Existing {
                checked_type: context.types().error(),
                normal: Some(normal),
            });
        }
        normal @ CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::IntrinsicApplication { .. }
            | NeutralCompileTimeTerm::Specialization { .. },
        ) => {
            return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
        }
    };
    let projected = context.types().project_type_term(term).map_err(|source| {
        let normal = match term {
            CompileTimeTerm::Concrete(value) => CompileTimeNormalForm::Concrete(value),
            CompileTimeTerm::RigidParameter(declaration) => {
                CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration))
            }
            CompileTimeTerm::Compound(_) | CompileTimeTerm::Error { .. } => {
                unreachable!("only atomic normal forms reach checked-type projection")
            }
        };
        CheckedTypeNormalizationError::TypeProjection { normal, source }
    })?;
    Ok(PreparedCheckedType::Existing {
        checked_type: projected,
        normal: Some(normal),
    })
}

/// Finds the written telescope slot represented by one rigid declaration.
fn generic_parameter_index(
    context: SpecializationContext<'_>,
    generic: DeclRef,
    parameter: DeclRef,
) -> Option<usize> {
    let record = context
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))?;
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        unreachable!("a generic-signature query stores its matching fact")
    };
    signature
        .parameters()
        .iter()
        .position(|candidate| candidate.declaration() == parameter)
}

/// Projects the rigid parameter named directly by one array-count normal.
fn rigid_parameter_from_normal(normal: &CompileTimeNormalForm) -> Option<DeclRef> {
    let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) = normal
    else {
        return None;
    };
    Some(*parameter)
}

/// Finds the rigid parameter whose substitution made a prepared type non-data.
///
/// Structural preparation preserves child order, so this walk compares the
/// original and prepared trees in lockstep and skips children that remain
/// valid data. Merely selecting the first rigid parameter from the original
/// type would blame `A` when `Tuple<A, B>` failed because only `B` became a
/// function. The returned declaration therefore identifies the actual source
/// argument responsible for the failed array-element contract.
fn non_data_source_parameter(
    context: SpecializationContext<'_>,
    original: CheckedTypeTerm,
    prepared: &PreparedCheckedType,
) -> Option<DeclRef> {
    if prepared.denotes_data_type(context.types()) {
        return None;
    }
    if let CompileTimeTerm::RigidParameter(parameter) = original.as_compile_time_term() {
        return Some(parameter);
    }
    match prepared {
        PreparedCheckedType::Tuple(prepared_elements) => {
            let original_tuple = context.types().tuple_type_data(original)?;
            debug_assert_eq!(original_tuple.elements().len(), prepared_elements.len());
            original_tuple
                .elements()
                .iter()
                .zip(prepared_elements.iter())
                .find_map(|(original, prepared)| {
                    non_data_source_parameter(context, *original, prepared)
                })
        }
        PreparedCheckedType::Function { .. } | PreparedCheckedType::Existing { .. } => {
            first_rigid_parameter_in_type(context, original, &mut HashSet::new())
        }
        PreparedCheckedType::Array(_) | PreparedCheckedType::AppliedNominal(_) => None,
    }
}

/// Finds a rigid type argument nested beneath one original checked type.
fn first_rigid_parameter_in_type(
    context: SpecializationContext<'_>,
    checked_type: CheckedTypeTerm,
    visited: &mut HashSet<crate::TypeID>,
) -> Option<DeclRef> {
    if let CompileTimeTerm::RigidParameter(parameter) = checked_type.as_compile_time_term() {
        return Some(parameter);
    }
    if !visited.insert(checked_type.type_id()) {
        return None;
    }
    if let Some(function) = context.types().function_type_data(checked_type) {
        return function
            .parameters()
            .iter()
            .find_map(|parameter| {
                first_rigid_parameter_in_type(context, parameter.checked_type(), visited)
            })
            .or_else(|| first_rigid_parameter_in_type(context, function.result_type(), visited));
    }
    if let Some(tuple) = context.types().tuple_type_data(checked_type) {
        return tuple
            .elements()
            .iter()
            .find_map(|element| first_rigid_parameter_in_type(context, *element, visited));
    }
    match context.types().data(checked_type.type_id())? {
        TypeData::Array(array) => {
            let array = context.types().array_type(array)?;
            first_rigid_parameter_in_type(context, array.element(), visited)
        }
        TypeData::Struct(application) => context
            .declarations()
            .substitution_environment(application.declaration().substitutions())?
            .arguments()
            .iter()
            .filter_map(|argument| project_prepared_type_argument(context.types(), argument))
            .find_map(|argument| first_rigid_parameter_in_type(context, argument, visited)),
        TypeData::Enum(application) => context
            .declarations()
            .substitution_environment(application.declaration().substitutions())?
            .arguments()
            .iter()
            .filter_map(|argument| project_prepared_type_argument(context.types(), argument))
            .find_map(|argument| first_rigid_parameter_in_type(context, argument, visited)),
        TypeData::Error
        | TypeData::Builtin(_)
        | TypeData::CoreByte
        | TypeData::CoreString
        | TypeData::Universe(_)
        | TypeData::Function(_)
        | TypeData::Tuple(_)
        | TypeData::ProtocolProposition(_)
        | TypeData::TargetCarrier(_)
        | TypeData::TargetPointer(_)
        | TypeData::ForeignByteRegion(_)
        | TypeData::RigidParameterType(_) => None,
    }
}

/// Validates one normalized application against its source nominal template.
fn prepare_applied_nominal_type(
    context: SpecializationContext<'_>,
    expected_source: PreparedNominalSource,
    original_arguments: &[CompileTimeNormalForm],
    environment: &NormalizationEnvironment,
    normal: CompileTimeNormalForm,
) -> Result<PreparedAppliedNominalType, CheckedTypeNormalizationError> {
    let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
        declaration: generic,
        arguments,
    }) = &normal
    else {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    };
    let Some(DeclContentKind::Generic(generic_content)) = context
        .declarations()
        .content(generic.content())
        .map(|content| content.kind())
    else {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    };
    let source_matches = match (
        expected_source,
        context
            .declarations()
            .content(generic_content.inner_content())
            .map(|content| content.kind()),
    ) {
        (PreparedNominalSource::Struct(expected), Some(DeclContentKind::Struct(actual))) => {
            expected == actual.struct_id()
        }
        (PreparedNominalSource::Enum(expected), Some(DeclContentKind::Enum(actual))) => {
            expected == actual.enum_id()
        }
        _ => false,
    };
    if !source_matches {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    }
    let Some(record) = context
        .semantic_database()
        .record(SemanticQuery::GenericSignature(*generic))
    else {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    };
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        unreachable!("a generic-signature query stores its matching fact")
    };
    // Requirements need a selected conformance proof tuple before their
    // specialized nominal frame is meaningful. Constrained generic nominal
    // applications are rejected here because assigning an evidence-free
    // identity would discard that required proof.
    if signature.parameters().len() != arguments.len()
        || original_arguments.len() != arguments.len()
        || !signature.requirements().is_empty()
    {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    }

    let arguments = original_arguments
        .iter()
        .zip(arguments.iter())
        .map(|(original, normalized)| {
            if let Some(argument_type) = project_prepared_type_argument(context.types(), original) {
                Ok(PreparedNominalArgument::Type(prepare_checked_type(
                    context,
                    argument_type,
                    environment,
                )?))
            } else {
                Ok(PreparedNominalArgument::CompileTime(normalized.clone()))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(PreparedAppliedNominalType {
        source: expected_source,
        generic: *generic,
        inner_content: generic_content.inner_content(),
        arguments: arguments.into_boxed_slice(),
    })
}

/// Recovers the checked type denoted by one original generic argument.
///
/// Nominal applications live in dedicated reverse maps, while atomic type
/// values and rigid type parameters project through the ordinary checked-term
/// boundary. Keeping the two cases explicit prevents a concrete tuple or
/// function `TypeID` from being mistaken for an ordinary non-type argument.
fn project_prepared_type_argument(
    types: &TypeStore,
    normal: &CompileTimeNormalForm,
) -> Option<CheckedTypeTerm> {
    match normal {
        CompileTimeNormalForm::Concrete(value) => types
            .project_type_term(CompileTimeTerm::Concrete(*value))
            .ok(),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
            types
                .project_type_term(CompileTimeTerm::RigidParameter(*declaration))
                .ok()
        }
        CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::IntrinsicApplication { .. }
            | NeutralCompileTimeTerm::Specialization { .. },
        ) => types.project_type_normal_form(normal),
        CompileTimeNormalForm::Poisoned { .. } => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::SourceManager;

    use crate::{
        check_module, GenericSignature, KernelSyntaxInput, NameLookup, SpecializationArgument,
    };

    #[test]
    fn preparation_is_pure_and_repeated_commit_is_canonical_across_all_type_shapes() {
        let mut checked = check_test_source(
            "struct Box<Value> { let value: Value }\n\
             struct Envelope<Value> { let value: Value }\n\
             func shape<Value>(operation: Func (Value) -> Box<Value>, value: Value, \
                 hidden_tuple: Envelope<Tuple<Value, Unit>>, \
                 hidden_function: Envelope<Func (Value) -> Unit>) \
                 -> Tuple<Box<Value>, Box<Value>> {\n\
                 return (Box<Value>(value: value), Box<Value>(value: value))\n\
             }\n",
        );
        let generic = unique_declaration_named(&checked, "shape");
        let generic_signature = generic_signature(&checked, generic).clone();
        let callable_template =
            callable_signature(&checked, generic_signature.inner_declaration()).clone();
        let type_argument =
            SpecializationArgument::CompileTime(checked.types().int32().as_compile_time_term());
        let types_before = checked.types().clone();
        let frames_before = checked.declarations().substitution_environment_count();
        let terms_before = checked.compile_time_terms.compound_term_count();

        let first = prepare_callable(
            &checked,
            generic,
            &generic_signature,
            &callable_template,
            type_argument,
        );
        let second = prepare_callable(
            &checked,
            generic,
            &generic_signature,
            &callable_template,
            type_argument,
        );

        assert_eq!(
            checked.types(),
            &types_before,
            "preparation must not populate nominal, function, or tuple type interners",
        );
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            frames_before,
            "preparation must not intern a declaration substitution frame",
        );
        assert_eq!(
            checked.compile_time_terms.compound_term_count(),
            terms_before,
            "preparation must not reify a pending normal form into the term DAG",
        );
        assert!(
            first
                .callable_signature()
                .return_type()
                .find_existing(checked.types())
                .is_none(),
            "the prepared tuple result should remain pending before selection",
        );
        for (parameter_index, description) in [
            (2, "nominal argument hiding a tuple"),
            (3, "nominal argument hiding a function"),
        ] {
            assert!(
                first.callable_signature().parameters()[parameter_index]
                    .checked_type()
                    .find_existing(checked.types())
                    .is_none(),
                "{description} should remain wholly unpublished during preparation",
            );
        }

        let first = first
            .with_evidence(test_context(&checked), Box::new([]))
            .expect("the unconstrained specialization needs no evidence");
        let second = second
            .with_evidence(test_context(&checked), Box::new([]))
            .expect("the repeated specialization needs no evidence");
        let (first_declaration, first_signature) = commit_callable(&mut checked, first);
        let types_after_first = checked.types().clone();
        let frames_after_first = checked.declarations().substitution_environment_count();
        let terms_after_first = checked.compile_time_terms.compound_term_count();

        for (parameter_index, description) in [
            (2, "nominal argument hiding a tuple"),
            (3, "nominal argument hiding a function"),
        ] {
            assert!(
                second.callable_signature().parameters()[parameter_index]
                    .checked_type()
                    .find_existing(checked.types())
                    .is_some(),
                "the first commit should publish the complete {description} recipe",
            );
        }
        let (second_declaration, second_signature) = commit_callable(&mut checked, second);

        assert_eq!(second_declaration, first_declaration);
        assert_eq!(second_signature, first_signature);
        assert_eq!(
            checked.types(),
            &types_after_first,
            "repeated commit must reuse nominal, function, and tuple type identities",
        );
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            frames_after_first,
            "repeated commit must reuse every specialization frame",
        );
        assert_eq!(
            checked.compile_time_terms.compound_term_count(),
            terms_after_first,
            "repeated commit must reuse every compound normal-form node",
        );
        assert!(frames_after_first > frames_before);
        assert!(terms_after_first > terms_before);
    }

    fn prepare_callable(
        checked: &crate::CheckedProgram,
        generic: DeclRef,
        generic_signature: &GenericSignature,
        callable_template: &CallableSignature,
        argument: SpecializationArgument,
    ) -> PreparedCallableSpecialization {
        let specialization = crate::specialization::prepare_generic_specialization_with_signature(
            test_context(checked),
            generic,
            generic_signature,
            [argument],
        )
        .expect("the type argument should prepare");
        specialization
            .instantiate_callable(test_context(checked), callable_template)
            .expect("all substituted callable shapes should prepare")
    }

    fn commit_callable(
        checked: &mut crate::CheckedProgram,
        prepared: PreparedCallableSpecialization,
    ) -> (DeclRef, CallableSignature) {
        prepared
            .commit(
                &checked.type_presentation,
                &mut checked.types,
                &mut checked.declarations,
                &mut checked.compile_time_terms,
            )
            .expect("selected materialization should commit")
    }

    fn test_context(checked: &crate::CheckedProgram) -> SpecializationContext<'_> {
        SpecializationContext::new(
            checked.types(),
            checked.declarations(),
            checked.protocols(),
            checked.semantic_database(),
            &checked.compile_time_terms,
        )
    }

    fn generic_signature(checked: &crate::CheckedProgram, generic: DeclRef) -> &GenericSignature {
        let record = checked
            .semantic_database()
            .record(SemanticQuery::GenericSignature(generic))
            .expect("the generic signature should be cached");
        let SemanticFact::GenericSignature(signature) = record.fact() else {
            panic!("the generic query should retain its matching fact");
        };
        signature
    }

    fn callable_signature(
        checked: &crate::CheckedProgram,
        callable: DeclRef,
    ) -> &CallableSignature {
        let record = checked
            .semantic_database()
            .record(SemanticQuery::CallableSignature(callable))
            .expect("the callable signature should be cached");
        let SemanticFact::CallableSignature(signature) = record.fact() else {
            panic!("the callable query should retain its matching fact");
        };
        signature
    }

    fn unique_declaration_named(checked: &crate::CheckedProgram, name: &str) -> DeclRef {
        let NameLookup::Unique(candidate) =
            checked.declarations().lookup(checked.module_scope(), name)
        else {
            panic!("`{name}` should resolve uniquely");
        };
        candidate.declaration()
    }

    fn check_test_source(text: &str) -> crate::CheckedProgram {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the embedded kernel should parse");
        let module = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            "callable-instantiation-test.lace",
            text,
        )
        .expect("the callable-instantiation fixture should parse");
        check_module(KernelSyntaxInput::new(kernel.module()), module.module())
            .expect("the callable-instantiation fixture should check")
    }
}
