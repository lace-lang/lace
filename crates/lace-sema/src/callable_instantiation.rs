//! Pure callable-type instantiation and selected-candidate materialization.
//!
//! Generic telescope solving produces canonical compile-time arguments before
//! overload ranking knows which candidate will win. Substituting those
//! arguments can expose a function, tuple, or applied nominal type that has no
//! durable `TypeID` yet. Publishing that identity during preparation would let
//! rejected candidates change later program meaning; refusing the type would
//! instead make valid calls depend on an unrelated earlier annotation.
//!
//! This module bridges those constraints with a **prepared checked type**: a
//! typed tree containing existing checked leaves and immutable recipes for
//! pending structure. Preparation only reads the normalizer, declaration
//! graph, semantic facts, and type-store reverse maps. Ranking projects a tree
//! to an existing checked type only when every dependency is already durable.
//! After selection, one consuming materializer walks nested nominal recipes
//! dependency-first and then invokes the existing declaration, compile-time
//! term, and type interners. The durable callable query runs only after that
//! commit and can therefore recover the exact concrete signature.

use std::error::Error;
use std::fmt;

use crate::compile_time::CheckedTypeNormalizationError;
use crate::specialization::{
    GenericSpecializationError, PreparedGenericSpecialization, SpecializationContext,
};
use crate::{
    CallableEffects, CallableParameterSignature, CallableSignature, CheckedTypeTerm,
    CompileTimeNormalForm, CompileTimeNormalizationError, CompileTimeTerm, CompileTimeTermStore,
    ConformanceEvidence, DeclContentID, DeclContentKind, DeclRef, DeclarationIndex,
    DeclarationSelectionError, NeutralCompileTimeTerm, NormalizationEnvironment, SemanticFact,
    SemanticQuery, StructID, TypeData, TypeStore, TypeStoreError,
};

/// One checked type instantiated without publishing canonical type identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PreparedCheckedType {
    /// A canonical checked type that already belongs to the semantic program.
    Existing(CheckedTypeTerm),
    /// A function type whose normalized children may still be pending.
    Function {
        parameters: Box<[PreparedCallableParameter]>,
        effects: CallableEffects,
        result_type: Box<PreparedCheckedType>,
    },
    /// A nonempty tuple type whose normalized elements may still be pending.
    Tuple(Box<[PreparedCheckedType]>),
    /// A validated applied nominal type awaiting selected-candidate commit.
    AppliedNominal(Box<PreparedAppliedNominalType>),
}

/// One callable parameter whose type is prepared but not necessarily interned.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedCallableParameter {
    external_label: Option<String>,
    checked_type: PreparedCheckedType,
}

impl PreparedCallableParameter {
    fn new(external_label: Option<String>, checked_type: PreparedCheckedType) -> Self {
        Self {
            external_label,
            checked_type,
        }
    }

    /// Returns the external label used by argument matching.
    pub(crate) fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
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
                        PreparedCheckedType::Existing(parameter.checked_type()),
                    )
                })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            effects: signature.effects(),
            return_type: PreparedCheckedType::Existing(signature.return_type()),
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
                    parameter
                        .checked_type
                        .materialize(types, declarations, terms)?,
                ))
            })
            .collect::<Result<Vec<_>, CallableMaterializationError>>()?;
        let return_type = self.return_type.materialize(types, declarations, terms)?;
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
                    source @ (CheckedTypeNormalizationError::Normalization(_)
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
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<(DeclRef, CallableSignature), CallableMaterializationError> {
        let declaration = self
            .specialization
            .commit(declarations)
            .map_err(|source| CallableMaterializationError::Specialization(Box::new(source)))?;
        let signature = self
            .callable_signature
            .materialize(types, declarations, terms)?;
        Ok((declaration, signature))
    }
}

/// Failure to produce a typed prepared callable from checked structural facts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CallableSpecializationInstantiationError {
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
            Self::Capability(error) => error.fmt(formatter),
            Self::Invariant { generic, source } => write!(
                formatter,
                "callable specialization for {generic:?} violated checked-type normalization invariants: {source}"
            ),
        }
    }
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
    /// A prepared function or tuple combined types from incompatible owners.
    TypeConstruction(TypeStoreError),
    /// The declaration graph rejected a validated nominal struct selection.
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
    structure: StructID,
    specialization: PreparedGenericSpecialization,
    normal: CompileTimeNormalForm,
    dependencies: Box<[PreparedAppliedNominalType]>,
    source_name: String,
    display_name: String,
}

impl PreparedCheckedType {
    /// Finds this exact type when every dependency already has canonical identity.
    ///
    /// The lookup is deliberately read-only: a miss keeps the candidate
    /// pending instead of populating a `TypeStore` interior-mutability cache.
    pub(crate) fn find_existing(&self, types: &TypeStore) -> Option<CheckedTypeTerm> {
        match self {
            Self::Existing(checked_type) => Some(*checked_type),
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
            Self::AppliedNominal(application) => {
                types.project_type_normal_form(&application.normal)
            }
        }
    }

    /// Publishes one selected type after recursively committing its dependencies.
    fn materialize(
        self,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CheckedTypeTerm, CallableMaterializationError> {
        if let Some(existing) = self.find_existing(types) {
            return Ok(existing);
        }
        match self {
            Self::Existing(checked_type) => Ok(checked_type),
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
                            parameter
                                .checked_type
                                .materialize(types, declarations, terms)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, CallableMaterializationError>>()?;
                let result_type = result_type.materialize(types, declarations, terms)?;
                types
                    .intern_function_type(parameters, effects, result_type)
                    .map_err(CallableMaterializationError::TypeConstruction)
            }
            Self::Tuple(elements) => {
                let elements = elements
                    .into_vec()
                    .into_iter()
                    .map(|element| element.materialize(types, declarations, terms))
                    .collect::<Result<Vec<_>, _>>()?;
                types
                    .intern_tuple_type(elements)
                    .map_err(CallableMaterializationError::TypeConstruction)
            }
            Self::AppliedNominal(application) => {
                application.materialize(types, declarations, terms)
            }
        }
    }
}

impl PreparedAppliedNominalType {
    /// Commits nested applications before publishing this nominal type.
    fn materialize(
        self: Box<Self>,
        types: &mut TypeStore,
        declarations: &mut DeclarationIndex,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CheckedTypeTerm, CallableMaterializationError> {
        let Self {
            structure,
            specialization,
            normal,
            dependencies,
            source_name,
            display_name,
        } = *self;
        for dependency in dependencies.into_vec() {
            Box::new(dependency).materialize(types, declarations, terms)?;
        }
        if let Some(existing) = types.project_type_normal_form(&normal) {
            return Ok(existing);
        }

        let generic = specialization.generic();
        let declaration = specialization
            .commit(declarations)
            .map_err(|source| CallableMaterializationError::Specialization(Box::new(source)))?;
        let selection = declarations
            .select_struct_type(structure, declaration)
            .map_err(
                |source| CallableMaterializationError::InvalidAppliedNominalSelection {
                    generic,
                    source,
                },
            )?;
        let checked_type = types.intern_struct_type(selection, &source_name, display_name, terms);
        assert_eq!(
            types.project_type_normal_form(&normal),
            Some(checked_type),
            "selected nominal materialization publishes its exact canonical normal form",
        );
        Ok(checked_type)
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
    if let Some(existing) = context.types().project_type_normal_form(&normal) {
        return Ok(PreparedCheckedType::Existing(existing));
    }
    if let Some(TypeData::Struct(struct_type)) = context.types().data(checked_type.type_id()) {
        return Ok(PreparedCheckedType::AppliedNominal(Box::new(
            prepare_applied_nominal_type(context, struct_type.structure(), normal)?,
        )));
    }

    let term = match normal {
        CompileTimeNormalForm::Concrete(value) => CompileTimeTerm::Concrete(value),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
            CompileTimeTerm::RigidParameter(declaration)
        }
        CompileTimeNormalForm::Poisoned { .. } => {
            return Ok(PreparedCheckedType::Existing(context.types().error()));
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
    Ok(PreparedCheckedType::Existing(projected))
}

/// Validates one normalized application against its source nominal template.
fn prepare_applied_nominal_type(
    context: SpecializationContext<'_>,
    expected_structure: StructID,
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
    let Some(DeclContentKind::Struct(struct_content)) = context
        .declarations()
        .content(generic_content.inner_content())
        .map(|content| content.kind())
    else {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    };
    if struct_content.struct_id() != expected_structure {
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
    // specialized nominal frame is meaningful. Constrained generic structs
    // remain outside this increment instead of acquiring an evidence-free
    // identity here.
    if signature.parameters().len() != arguments.len() || !signature.requirements().is_empty() {
        return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
    }

    let mut telescope_environment = context
        .normalizer()
        .environment_for(generic.substitutions())
        .map_err(CheckedTypeNormalizationError::Normalization)?;
    for (parameter, argument) in signature
        .parameters()
        .iter()
        .copied()
        .zip(arguments.iter().cloned())
    {
        let contextual_parameter =
            DeclRef::new(parameter.declaration().content(), generic.substitutions());
        telescope_environment = telescope_environment
            .with_substitution(parameter.declaration(), argument.clone())
            .with_substitution(contextual_parameter, argument);
    }
    let dependencies = arguments
        .iter()
        .flat_map(|argument| prepared_nominal_dependencies(context, argument))
        .collect::<Result<Vec<_>, _>>()?;
    let source_name = context
        .declarations()
        .binding_for_reference(*generic)
        .and_then(|binding| binding.name().text())
        .expect("a checked generic struct retains a source name")
        .to_owned();
    let display_name = prepared_normal_form_display(context, &normal);
    Ok(PreparedAppliedNominalType {
        structure: expected_structure,
        specialization: PreparedGenericSpecialization::from_validated_nominal_application(
            *generic,
            generic_content.inner_content(),
            arguments.clone(),
            telescope_environment,
        ),
        normal,
        dependencies: dependencies.into_boxed_slice(),
        source_name,
        display_name,
    })
}

/// Finds unmaterialized nominal applications nested inside a normal form.
fn prepared_nominal_dependencies(
    context: SpecializationContext<'_>,
    normal: &CompileTimeNormalForm,
) -> Vec<Result<PreparedAppliedNominalType, CheckedTypeNormalizationError>> {
    let mut dependencies = Vec::new();
    let CompileTimeNormalForm::Neutral(neutral) = normal else {
        return dependencies;
    };
    match neutral {
        NeutralCompileTimeTerm::RigidParameter(_) => {}
        NeutralCompileTimeTerm::IntrinsicApplication { arguments, .. } => {
            for argument in arguments {
                dependencies.extend(prepared_nominal_dependencies(context, argument));
            }
        }
        NeutralCompileTimeTerm::Specialization {
            declaration,
            arguments,
        } => {
            if context.types().project_type_normal_form(normal).is_none() {
                let structure = context
                    .declarations()
                    .content(declaration.content())
                    .and_then(|content| match content.kind() {
                        DeclContentKind::Generic(generic) => {
                            context.declarations().content(generic.inner_content())
                        }
                        _ => None,
                    })
                    .and_then(|content| match content.kind() {
                        DeclContentKind::Struct(structure) => Some(structure.struct_id()),
                        _ => None,
                    });
                if let Some(structure) = structure {
                    dependencies.push(prepare_applied_nominal_type(
                        context,
                        structure,
                        normal.clone(),
                    ));
                    return dependencies;
                }
            }
            for argument in arguments {
                dependencies.extend(prepared_nominal_dependencies(context, argument));
            }
        }
    }
    dependencies
}

/// Produces the existing provisional spelling needed by type materialization.
///
/// This deliberately preserves today's unqualified binding-name behavior. A
/// canonical cross-module display policy and separate source-site provenance
/// are a distinct concern; preparation must not smuggle either policy into
/// nominal identity.
fn prepared_normal_form_display(
    context: SpecializationContext<'_>,
    normal: &CompileTimeNormalForm,
) -> String {
    match normal {
        CompileTimeNormalForm::Concrete(value) => {
            if let Some(type_id) = value.as_type_value() {
                return context
                    .types()
                    .display(CheckedTypeTerm::new(
                        CompileTimeTerm::Concrete(*value),
                        type_id,
                    ))
                    .to_string();
            }
            format!("{value:?}")
        }
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) => {
            context
                .types()
                .project_type_term(CompileTimeTerm::RigidParameter(*parameter))
                .map(|type_| context.types().display(type_).to_string())
                .unwrap_or_else(|_| "<rigid>".to_owned())
        }
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
            intrinsic,
            arguments,
        }) => format!(
            "{intrinsic:?}({})",
            arguments
                .iter()
                .map(|argument| prepared_normal_form_display(context, argument))
                .collect::<Vec<_>>()
                .join(", "),
        ),
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration,
            arguments,
        }) => {
            let name = context
                .declarations()
                .binding_for_reference(*declaration)
                .and_then(|binding| binding.name().text())
                .unwrap_or("<generic>");
            format!(
                "{name}<{}>",
                arguments
                    .iter()
                    .map(|argument| prepared_normal_form_display(context, argument))
                    .collect::<Vec<_>>()
                    .join(", "),
            )
        }
        CompileTimeNormalForm::Poisoned { .. } => "<error>".to_owned(),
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
             func shape<Value>(operation: Func (Value) -> Box<Value>, value: Value) \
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
