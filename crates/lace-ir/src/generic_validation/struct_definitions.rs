//! Publication validation for nominal generic-LIR struct definitions.
//!
//! Semantic checking establishes source validity and runtime readiness, but
//! generic lowering constructs new owner-qualified identities and terms. This
//! validator independently seals that translated graph: declarations and type
//! terms must point back to their exact nominal template, fields must match
//! their owner-local positions, and every field type must remain a parametric
//! type expression that later specialization can close. Structural tuples
//! recurse through their elements in order while retaining no nominal identity
//! of their own. Opaque target-pointer pointees remain type structure but are
//! not by-value containment edges.
//!
//! A generic template is not a closed runtime layout. Binder-bearing and
//! specialized nominal field terms are therefore valid here, and dormant
//! recursive templates do not fail publication. The specialization planner
//! proves runtime readiness and finite by-value containment for the exact
//! closed instances reached by native roots. This boundary retains a narrower
//! acyclicity check for direct non-generic nominal edges, which protects the
//! already-established semantic invariant without treating a symbolic
//! specialization as a source-keyed layout.
//!
//! The aggregate-type classifier and applied-nominal authenticator are shared
//! with enum publication. Struct fields and enum payload slots admit the same
//! recursive data-type vocabulary, while their boundary selectors keep direct
//! runtime layout, closed payload, and binder-bearing template obligations
//! distinct.
//!

use std::collections::HashSet;

use super::{ConcreteShape, SubstitutionMap, TermInstantiator, TermShape};
use crate::{
    GenericLIRBindingOrigin, GenericLIRBuiltinType, GenericLIRCompileTimeTermKind,
    GenericLIRCompileTimeTermType, GenericLIRConcreteValue, GenericLIRDeclarationKind,
    GenericLIRProgram, GenericLIRStoredField, GenericLIRStructDefinition, GenericLIRStructID,
    GenericLIRType,
};

/// Proves that every nominal definition has one complete parametric template.
///
pub(crate) fn assert_struct_definitions_are_well_formed(program: &GenericLIRProgram) {
    let mut nominal_coordinates = HashSet::new();
    for definition in program.struct_definitions() {
        assert_definition_identity(program, definition);
        assert!(
            nominal_coordinates.insert(nominal_declaration_coordinate(program, definition)),
            "nominal struct declarations have unique lookup-domain coordinates"
        );
        assert_complete_stored_fields(program, definition);
    }

    assert_acyclic_direct_struct_graph(program);
}

/// Checks one definition's declaration, presentation, spans, and nominal type.
///
/// These facts establish what the product is independently of its field
/// contents. Primary-source definitions must appear in the primary kind-local
/// presentation list; prelude and environment definitions remain retained
/// hidden dependencies. All three origins keep exact declaration evidence.
///
fn assert_definition_identity(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
) {
    let declaration = program
        .declaration(definition.declaration())
        .expect("struct declarations belong to their generic LIR program");
    assert_eq!(
        declaration.kind(),
        GenericLIRDeclarationKind::Struct(definition.id()),
        "a struct definition's declaration resolves back to its nominal identity"
    );
    assert_definition_declaration_chain(program, definition, declaration);
    let binding = program
        .binding(declaration.binding())
        .expect("struct bindings belong to their generic LIR program");
    assert_eq!(
        binding.name().written_span(),
        Some(definition.name_span()),
        "a struct definition retains its declaration binding's exact written name"
    );
    match binding.origin() {
        GenericLIRBindingOrigin::PrimarySource { declaration_span } => {
            assert_eq!(
                declaration_span,
                definition.source_span(),
                "a primary-source struct retains its complete declaration span"
            );
            assert!(
                program
                    .modules()
                    .iter()
                    .any(|module| module.structs().contains(&definition.id())),
                "every primary-source struct belongs to the presented module"
            );
        }
        GenericLIRBindingOrigin::Prelude { declaration_span } => {
            assert_eq!(
                declaration_span,
                definition.source_span(),
                "a prelude struct retains its complete declaration span"
            );
            assert!(
                program
                    .modules()
                    .iter()
                    .all(|module| !module.structs().contains(&definition.id())),
                "prelude structs remain dependencies rather than primary members"
            );
        }
        GenericLIRBindingOrigin::Environment {
            declaration_span, ..
        } => {
            assert_eq!(
                declaration_span,
                definition.source_span(),
                "an environment struct retains its complete declaration span"
            );
            assert!(
                program
                    .modules()
                    .iter()
                    .all(|module| !module.structs().contains(&definition.id())),
                "environment structs remain dependencies rather than primary members"
            );
        }
        GenericLIRBindingOrigin::Synthesized { .. } | GenericLIRBindingOrigin::Kernel { .. } => {
            panic!("nominal struct definitions originate in source modules")
        }
    }
    assert_contains_span(
        definition.source_span(),
        definition.name_span(),
        "a struct declaration span contains its written name",
    );
    assert_definition_type(program, definition, declaration.outer_content());
}

/// Proves that a source struct is either direct or wrapped by one Generic layer.
///
fn assert_definition_declaration_chain(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
    declaration: &crate::GenericLIRDeclaration,
) {
    let Some(outer_id) = declaration.outer_content() else {
        return;
    };
    let outer = program
        .declaration(outer_id)
        .expect("a generic struct's enclosing declaration belongs to its program");
    let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
        panic!("a struct definition's enclosing declaration is Generic")
    };
    let generic = program
        .generic(generic_id)
        .expect("a generic struct's enclosing telescope belongs to its program");
    assert_eq!(
        generic.declaration(),
        outer.id(),
        "a generic struct's telescope resolves through its enclosing declaration",
    );
    assert_eq!(
        generic.inner_declaration(),
        definition.declaration(),
        "a generic struct's telescope wraps its exact inner Struct layer",
    );
}

/// Proves the canonical type term for a direct definition or generic template.
///
fn assert_definition_type(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
    outer_content: Option<crate::GenericLIRDeclarationID>,
) {
    match outer_content {
        None => assert_eq!(
            template_type_carrier(program, definition.type_()),
            TemplateTypeCarrier::DirectStruct(definition.id()),
            "a direct struct definition retains its exact canonical nominal type",
        ),
        Some(generic_declaration) => {
            let term = program
                .term(definition.type_().term())
                .expect("a generic struct template type belongs to its program");
            let GenericLIRCompileTimeTermKind::Specialization {
                declaration,
                arguments,
            } = term.kind()
            else {
                panic!("a generic struct definition retains its canonical applied template type")
            };
            assert_eq!(
                declaration.declaration(),
                generic_declaration,
                "a generic struct template applies its exact enclosing Generic layer",
            );
            let outer = program
                .declaration(generic_declaration)
                .expect("a generic struct's enclosing declaration resolves");
            let GenericLIRDeclarationKind::Generic(generic_id) = outer.kind() else {
                unreachable!("the declaration-chain proof established a Generic layer")
            };
            let generic = program
                .generic(generic_id)
                .expect("a generic struct's telescope resolves");
            assert_eq!(
                arguments.len(),
                generic.binders().len(),
                "a generic struct template supplies one rigid argument per binder",
            );
            for (argument, binder) in arguments.iter().zip(generic.binders()) {
                let argument = program
                    .term(*argument)
                    .expect("a generic struct template argument belongs to its program");
                assert!(
                    matches!(
                        argument.kind(),
                        GenericLIRCompileTimeTermKind::Binder(reference)
                            if reference.binder() == *binder
                    ),
                    "a generic struct template applies each binder to itself",
                );
            }
        }
    }
}

/// A stable lookup domain used to disambiguate nominal source spellings.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum NominalDeclarationDomain {
    PrimarySource,
    Prelude,
    Environment(lace_sema::EnvironmentModuleRole),
}

/// Returns the stable coordinate used by downstream nominal linkage encoding.
///
/// Source lookup permits a user declaration to shadow a same-named prelude
/// declaration, but neither domain admits two nominal structs under one name.
/// Keeping that fact explicit prevents later specialization from treating a
/// bare spelling as globally identifying.
///
fn nominal_declaration_coordinate<'program>(
    program: &'program GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
) -> (NominalDeclarationDomain, &'program str) {
    let declaration = program
        .declaration(definition.declaration())
        .expect("a nominal definition resolves its declaration");
    let binding = program
        .binding(declaration.binding())
        .expect("a nominal declaration resolves its binding");
    let domain = match binding.origin() {
        GenericLIRBindingOrigin::PrimarySource { .. } => NominalDeclarationDomain::PrimarySource,
        GenericLIRBindingOrigin::Prelude { .. } => NominalDeclarationDomain::Prelude,
        GenericLIRBindingOrigin::Environment { role, .. } => {
            NominalDeclarationDomain::Environment(role)
        }
        GenericLIRBindingOrigin::Synthesized { .. } | GenericLIRBindingOrigin::Kernel { .. } => {
            unreachable!(
                "published nominal structs originate in source, prelude, or environment modules"
            )
        }
    };
    let name = binding
        .name()
        .text()
        .expect("source and prelude struct declarations retain written names");
    (domain, name)
}

/// Checks completeness, local identity, source evidence, and field type edges.
///
/// `indexed_field_count` was copied before the indexed and checked sequences
/// were joined, so this proof detects truncation independently of the assembled
/// vector. Owner-and-ordinal identities then prove exact local order, while the
/// parametric type check rejects aliases or non-type residual forms.
///
fn assert_complete_stored_fields(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
) {
    assert_eq!(
        definition.fields().len(),
        definition.indexed_field_count,
        "a struct definition retains every indexed stored field"
    );
    let declaration = program
        .declaration(definition.declaration())
        .expect("a struct definition's declaration belongs to its program");
    let boundary = if declaration.outer_content().is_some() {
        AggregateTypeBoundary::ParametricStructTemplate
    } else {
        AggregateTypeBoundary::DirectStructRuntime
    };
    let mut field_names = HashSet::new();
    for (ordinal, field) in definition.fields().iter().enumerate() {
        assert_stored_field(
            program,
            definition,
            field,
            ordinal,
            boundary,
            &mut field_names,
        );
    }
}

/// Checks one stored field against its enclosing definition and target type.
///
fn assert_stored_field<'name>(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
    field: &'name GenericLIRStoredField,
    ordinal: usize,
    boundary: AggregateTypeBoundary,
    field_names: &mut HashSet<&'name str>,
) {
    assert_eq!(
        field.id().structure(),
        definition.id(),
        "a stored field belongs to its enclosing nominal definition"
    );
    assert_eq!(
        field.id().ordinal(),
        ordinal,
        "stored fields preserve complete declaration order"
    );
    assert!(
        field_names.insert(field.name()),
        "stored field names are unique within one nominal definition"
    );
    assert_contains_span(
        field.source_span(),
        field.name_span(),
        "a stored-field declaration span contains its written name",
    );
    assert_contains_span(
        field.source_span(),
        field.annotation_span(),
        "a stored-field declaration span contains its type annotation",
    );
    assert_aggregate_data_type_is_well_formed(program, field.declared_type(), boundary);
}

/// Recomputes and proves the direct non-generic containment graph acyclic.
///
fn assert_acyclic_direct_struct_graph(program: &GenericLIRProgram) {
    // Symbolic nominal applications deliberately stop this traversal. Their
    // finite shape depends on closed arguments and belongs to reachable
    // instance planning. Direct nominal terms carry no such context, so the
    // original source-level acyclicity invariant remains checkable here.
    //
    let mut states = vec![TraversalState::Unvisited; program.struct_definitions().len()];
    for definition in program.struct_definitions() {
        assert_acyclic_layout(program, definition.id(), &mut states);
    }
}

/// Asserts that one source range is contained in another range from the same file.
///
fn assert_contains_span(outer: lace_source::Span, inner: lace_source::Span, message: &str) {
    assert!(
        outer.source_id() == inner.source_id()
            && outer.start() <= inner.start()
            && inner.end() <= outer.end(),
        "{message}"
    );
}

/// One alias-normalized type form admitted by the template boundary.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TemplateTypeCarrier {
    Unit,
    Bool,
    Int32,
    /// The selected target's ordinary Lace integer.
    Int,
    /// An authenticated ordinary Core scalar with no containment edge.
    CoreScalar,
    /// The authenticated length-bearing Core.String leaf.
    CoreString,
    /// A target-owned logical leaf with no nominal by-value containment edge.
    TargetOwned,
    /// A nominal sum, whose payload and physical layout remain later decisions.
    DirectEnum(crate::GenericLIREnumID),
    DirectStruct(GenericLIRStructID),
    /// A binder whose runtime meaning is supplied by a closed application.
    Binder,
    /// An applied generic nominal type whose contents close during planning.
    AppliedNominal(NominalTemplateSource),
    /// A structural product whose elements require recursive validation.
    Tuple,
    /// A compact fixed product whose one element type requires validation.
    Array,
}

/// The source-owned nominal definition wrapped by one Generic declaration.
///
/// Struct and enum applications share the same telescope mechanics, but their
/// distinct identities remain part of the authenticated application. Keeping
/// the kind beside the identity prevents an equal-arity wrapper for one nominal
/// category from being accepted as the other.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum NominalTemplateSource {
    Struct(GenericLIRStructID),
    Enum(crate::GenericLIREnumID),
}

/// Selects the publication contract owned by one source definition.
///
/// Direct definitions have already passed semantic runtime readiness and must
/// independently retain that strict carrier set. Generic definitions have no
/// single layout yet, so their template may additionally retain binders and
/// applied generic nominals for reachable planning to close.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum AggregateTypeBoundary {
    DirectStructRuntime,
    ClosedEnumPayload,
    ParametricStructTemplate,
    ParametricEnumTemplate,
}

/// Classifies one retained parametric type or rejects a non-type shape.
///
fn template_type_carrier(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
) -> TemplateTypeCarrier {
    let term = program
        .term(type_.term())
        .expect("aggregate data types belong to their generic LIR program");
    let GenericLIRCompileTimeTermType::Known(classifier) = term.type_descriptor() else {
        panic!("an aggregate data type is classified by the ordinary Type value")
    };
    let classifier = program
        .term(classifier.term())
        .expect("aggregate data-type classifiers belong to their generic LIR program");
    assert!(
        matches!(
            classifier.kind(),
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                GenericLIRBuiltinType::Type
            ))
        ),
        "an aggregate data type is classified by the canonical Type value"
    );

    match term.kind() {
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Unit,
        )) => TemplateTypeCarrier::Unit,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Bool,
        )) => TemplateTypeCarrier::Bool,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int32,
        )) => TemplateTypeCarrier::Int32,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int,
        )) => TemplateTypeCarrier::Int,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::CoreScalarType(
            crate::GenericLIRCoreScalar::Byte,
        )) => TemplateTypeCarrier::CoreScalar,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::CoreStringType) => {
            TemplateTypeCarrier::CoreString
        }
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::NominalStructType(
            structure,
        )) => TemplateTypeCarrier::DirectStruct(*structure),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::NominalEnumType(
            enumeration,
        )) => TemplateTypeCarrier::DirectEnum(*enumeration),
        GenericLIRCompileTimeTermKind::Binder(_) => TemplateTypeCarrier::Binder,
        GenericLIRCompileTimeTermKind::Specialization { declaration, .. } => {
            TemplateTypeCarrier::AppliedNominal(
                nominal_source_for_generic_declaration(program, declaration.declaration())
                    .expect("an applied aggregate type targets a generic nominal definition"),
            )
        }
        GenericLIRCompileTimeTermKind::TupleType { .. } => TemplateTypeCarrier::Tuple,
        GenericLIRCompileTimeTermKind::ArrayType { .. } => TemplateTypeCarrier::Array,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::TargetCarrierType(_))
        | GenericLIRCompileTimeTermKind::TargetPointerType { .. } => {
            TemplateTypeCarrier::TargetOwned
        }
        _ => {
            // This is a compiler-owned data boundary, not an inventory of every
            // term classified by `Type`. In particular, semantic checking keeps
            // function types outside stored fields and enum payloads until
            // first-class function values gain a storage representation.
            //
            panic!(
                "aggregate data types are terms over built-ins, binders, authenticated target carriers or pointers, nominal data types, tuples, and Arrays"
            )
        }
    }
}

/// Resolves the nominal layer wrapped by one generic declaration, if present.
///
pub(super) fn nominal_source_for_generic_declaration(
    program: &GenericLIRProgram,
    declaration: crate::GenericLIRDeclarationID,
) -> Option<NominalTemplateSource> {
    let declaration = program.declaration(declaration)?;
    let GenericLIRDeclarationKind::Generic(generic_id) = declaration.kind() else {
        return None;
    };
    let generic = program.generic(generic_id)?;
    let inner = program.declaration(generic.inner_declaration())?;
    match inner.kind() {
        GenericLIRDeclarationKind::Struct(structure) => {
            Some(NominalTemplateSource::Struct(structure))
        }
        GenericLIRDeclarationKind::Enum(enumeration) => {
            Some(NominalTemplateSource::Enum(enumeration))
        }
        _ => None,
    }
}

/// Proves one complete aggregate type tree is a data-type expression.
///
/// Nominal leaves must be the exact canonical type of a retained definition.
/// Tuple nodes recursively validate every ordered child. Pointer nodes close
/// without visiting their pointee because pointee structure is not contained by
/// value in the enclosing aggregate. The boundary distinguishes a direct
/// runtime-ready struct, a closed enum payload preserved ahead of native
/// readiness, and binder-bearing generic struct or enum templates.
///
pub(super) fn assert_aggregate_data_type_is_well_formed(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    boundary: AggregateTypeBoundary,
) {
    match template_type_carrier(program, type_) {
        TemplateTypeCarrier::DirectEnum(enumeration) => {
            let definition = program
                .enum_definition(enumeration)
                .expect("an enum-valued aggregate component names a local nominal definition");
            assert_eq!(
                type_,
                definition.type_(),
                "an enum-valued aggregate component uses its target's canonical nominal type",
            );
        }
        TemplateTypeCarrier::DirectStruct(child) => {
            let child_definition = program
                .struct_definition(child)
                .expect("a struct-valued aggregate component names a local nominal definition");
            assert_eq!(
                type_,
                child_definition.type_(),
                "a struct-valued aggregate component uses its target's canonical nominal type"
            );
        }
        TemplateTypeCarrier::AppliedNominal(source) => {
            assert_applied_nominal_type(program, type_, source);
            if !matches!(
                boundary,
                AggregateTypeBoundary::ParametricStructTemplate
                    | AggregateTypeBoundary::ParametricEnumTemplate
            ) {
                let substitutions = SubstitutionMap::default();
                let shape =
                    TermInstantiator::new(program, &substitutions).instantiate(type_.term());
                assert!(
                    !term_shape_contains_binder(&shape),
                    "a direct stored type contains no unresolved generic binder",
                );
            }
        }
        TemplateTypeCarrier::Tuple => {
            let term = program
                .term(type_.term())
                .expect("a tuple-valued aggregate type belongs to its generic LIR program");
            let GenericLIRCompileTimeTermKind::TupleType { elements } = term.kind() else {
                unreachable!("runtime carrier classification identified tuple structure")
            };
            assert!(
                !elements.is_empty(),
                "Unit is the only generic-LIR representation of the empty tuple type"
            );
            for element in elements {
                assert_aggregate_data_type_is_well_formed(program, *element, boundary);
            }
        }
        TemplateTypeCarrier::Array => {
            let term = program
                .term(type_.term())
                .expect("an Array-valued aggregate type belongs to its generic LIR program");
            let GenericLIRCompileTimeTermKind::ArrayType { element, .. } = term.kind() else {
                unreachable!("runtime carrier classification identified Array structure")
            };
            assert_aggregate_data_type_is_well_formed(program, *element, boundary);
        }
        TemplateTypeCarrier::Binder => assert!(
            matches!(
                boundary,
                AggregateTypeBoundary::ParametricStructTemplate
                    | AggregateTypeBoundary::ParametricEnumTemplate
            ),
            "a closed aggregate data type contains no unresolved generic binder",
        ),
        TemplateTypeCarrier::Unit
        | TemplateTypeCarrier::Bool
        | TemplateTypeCarrier::Int
        | TemplateTypeCarrier::Int32
        | TemplateTypeCarrier::CoreScalar
        | TemplateTypeCarrier::CoreString
        | TemplateTypeCarrier::TargetOwned => {}
    }
}

/// Reports whether a retained type shape still depends on a generic binder.
///
/// A direct definition may name a concrete application of a generic struct,
/// but that application must already be closed. Generic templates deliberately
/// retain binders for the specialization planner to substitute later.
fn term_shape_contains_binder(shape: &TermShape) -> bool {
    match shape {
        TermShape::Binder(_) => true,
        TermShape::Concrete(ConcreteShape::SignedInteger { type_, .. }) => {
            term_shape_contains_binder(type_)
        }
        TermShape::Concrete(_) => false,
        TermShape::TupleType { elements }
        | TermShape::IntrinsicApplication {
            arguments: elements,
            ..
        } => elements.iter().any(term_shape_contains_binder),
        TermShape::ArrayType { count, element } => {
            term_shape_contains_binder(count) || term_shape_contains_binder(element)
        }
        TermShape::TargetPointerType { pointee, .. } => term_shape_contains_binder(pointee),
        TermShape::FunctionType {
            parameters,
            result_type,
            ..
        } => {
            parameters
                .iter()
                .any(|parameter| term_shape_contains_binder(&parameter.type_))
                || term_shape_contains_binder(result_type)
        }
        TermShape::Specialization {
            environment,
            arguments,
            ..
        } => {
            environment
                .0
                .iter()
                .any(|frame| frame.arguments.iter().any(term_shape_contains_binder))
                || arguments.iter().any(term_shape_contains_binder)
        }
    }
}

/// Proves one stored specialization is a complete, well-typed nominal application.
///
/// The carrier classifier established that this term's Generic layer wraps
/// `source`. This stronger proof checks the exact declaration chain, arity, and
/// each argument classifier under the preceding dependent substitutions.
/// Planning may then reconstruct the same telescope from a closed application
/// without encountering malformed Generic LIR through an assertion-only path.
pub(super) fn assert_applied_nominal_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    source: NominalTemplateSource,
) {
    let term = program
        .term(type_.term())
        .expect("an applied nominal type belongs to its program");
    let GenericLIRCompileTimeTermKind::Specialization {
        declaration,
        arguments,
    } = term.kind()
    else {
        unreachable!("aggregate carrier classification identified an application")
    };
    let declaration_record = program
        .declaration(declaration.declaration())
        .expect("an applied nominal declaration belongs to its program");
    let GenericLIRDeclarationKind::Generic(generic_id) = declaration_record.kind() else {
        panic!("an applied nominal type targets a Generic declaration")
    };
    let generic = program
        .generic(generic_id)
        .expect("an applied nominal type retains its source telescope");
    let inner = program
        .declaration(generic.inner_declaration())
        .expect("an applied nominal inner declaration belongs to its program");
    let actual_source = match inner.kind() {
        GenericLIRDeclarationKind::Struct(structure) => NominalTemplateSource::Struct(structure),
        GenericLIRDeclarationKind::Enum(enumeration) => NominalTemplateSource::Enum(enumeration),
        _ => panic!("an applied nominal type targets a generic nominal definition"),
    };
    assert_eq!(
        actual_source, source,
        "an applied nominal type targets the wrapper of its exact source definition",
    );
    assert_eq!(
        arguments.len(),
        generic.binders().len(),
        "an applied nominal type supplies one argument per template binder",
    );

    let mut substitutions = SubstitutionMap::from_environment(program, declaration.environment());
    for (binder_id, argument_id) in generic.binders().iter().zip(arguments) {
        let binder = program
            .binder(*binder_id)
            .expect("an applied nominal type's binders belong to its program");
        let expected_classifier = TermInstantiator::new(program, &substitutions)
            .instantiate(binder.parameter_type().term());
        let argument = program
            .term(*argument_id)
            .expect("an applied nominal type's arguments belong to its program");
        let actual_classifier = match argument.type_descriptor() {
            GenericLIRCompileTimeTermType::Known(classifier) => {
                TermInstantiator::new(program, &substitutions).instantiate(classifier.term())
            }
            GenericLIRCompileTimeTermType::UniverseSuccessor(level) => {
                TermShape::Concrete(ConcreteShape::Universe(
                    level
                        .checked_add(1)
                        .expect("a retained universe level has a representable successor"),
                ))
            }
        };
        assert_eq!(
            actual_classifier, expected_classifier,
            "an applied nominal argument has its binder's instantiated classifier",
        );
        assert!(
            substitutions
                .arguments
                .insert(*binder_id, *argument_id)
                .is_none(),
            "an applied nominal type binds each template parameter once",
        );
    }
}

/// DFS state for the by-value nominal-containment graph.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TraversalState {
    Unvisited,
    Active,
    Complete,
}

/// Proves that one nominal layout reaches no active ancestor by value.
///
fn assert_acyclic_layout(
    program: &GenericLIRProgram,
    structure: GenericLIRStructID,
    states: &mut [TraversalState],
) {
    match states[structure.index()] {
        TraversalState::Complete => return,
        TraversalState::Active => panic!("nominal struct by-value containment is acyclic"),
        TraversalState::Unvisited => states[structure.index()] = TraversalState::Active,
    }

    let definition = program
        .struct_definition(structure)
        .expect("layout traversal follows local nominal definitions");
    for field in definition.fields() {
        assert_acyclic_type(program, field.declared_type(), states);
    }
    states[structure.index()] = TraversalState::Complete;
}

/// Traverses nominal children through tuple structure and no other carrier.
///
fn assert_acyclic_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    states: &mut [TraversalState],
) {
    match template_type_carrier(program, type_) {
        TemplateTypeCarrier::DirectStruct(child) => {
            program
                .struct_definition(child)
                .expect("layout containment edges resolve local nominal definitions");
            assert_acyclic_layout(program, child, states);
        }
        TemplateTypeCarrier::Tuple => {
            let term = program
                .term(type_.term())
                .expect("layout traversal follows program-owned tuple structure");
            let GenericLIRCompileTimeTermKind::TupleType { elements } = term.kind() else {
                unreachable!("runtime carrier classification identified tuple structure")
            };
            for element in elements {
                assert_acyclic_type(program, *element, states);
            }
        }
        TemplateTypeCarrier::Array => {
            let term = program
                .term(type_.term())
                .expect("layout traversal follows program-owned Array structure");
            let GenericLIRCompileTimeTermKind::ArrayType { element, .. } = term.kind() else {
                unreachable!("runtime carrier classification identified Array structure")
            };
            // This is the conservative source-containment graph, not physical
            // layout reachability. It intentionally follows T even when N is
            // zero so source validity does not depend on refined layout facts.
            assert_acyclic_type(program, *element, states);
        }
        TemplateTypeCarrier::Unit
        | TemplateTypeCarrier::Bool
        | TemplateTypeCarrier::Int32
        | TemplateTypeCarrier::Int
        | TemplateTypeCarrier::CoreScalar
        | TemplateTypeCarrier::CoreString
        | TemplateTypeCarrier::DirectEnum(_)
        | TemplateTypeCarrier::TargetOwned
        | TemplateTypeCarrier::Binder
        | TemplateTypeCarrier::AppliedNominal(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::GenericLIRFieldID;

    #[test]
    #[should_panic(expected = "a struct definition retains every indexed stored field")]
    fn publication_rejects_a_lowering_dropped_field_suffix() {
        let mut program = lower(
            "struct Pair {\n\
                 let first: Int32\n\
                 let second: Int32\n\
             }\n",
        );
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields.pop();
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "stored fields preserve complete declaration order")]
    fn publication_rejects_a_field_with_the_wrong_owner_local_ordinal() {
        let mut program = lower("struct Value { let item: Int32 }\n");
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].id = GenericLIRFieldID::new(definition.id(), 1);
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "a stored field belongs to its enclosing nominal definition")]
    fn publication_rejects_a_field_owned_by_an_equal_shaped_struct() {
        let mut program = lower(
            "struct Left { let item: Int32 }\n\
             struct Right { let item: Int32 }\n",
        );
        let mut left = program.struct_definitions()[0].clone();
        let right = program.struct_definitions()[1].id();
        left.fields[0].id = GenericLIRFieldID::new(right, 0);
        program.replace_test_struct_definition(left);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "a struct definition's declaration resolves back")]
    fn publication_rejects_a_definition_connected_to_another_nominal_declaration() {
        let mut program = lower(
            "struct Left { let item: Int32 }\n\
             struct Right { let item: Int32 }\n",
        );
        let mut left = program.struct_definitions()[0].clone();
        left.declaration = program.struct_definitions()[1].declaration();
        program.replace_test_struct_definition(left);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "a direct struct definition retains its exact canonical nominal type"
    )]
    fn publication_rejects_a_definition_with_another_structs_type_term() {
        let mut program = lower(
            "struct Left { let item: Int32 }\n\
             struct Right { let item: Int32 }\n",
        );
        let mut left = program.struct_definitions()[0].clone();
        left.type_ = program.struct_definitions()[1].type_();
        program.replace_test_struct_definition(left);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "nominal struct by-value containment is acyclic")]
    fn publication_recomputes_layout_and_rejects_a_lowering_introduced_cycle() {
        let mut program = lower("struct Value { let item: Int32 }\n");
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].declared_type = definition.type_();
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(expected = "nominal struct by-value containment is acyclic")]
    fn publication_recomputes_layout_through_tuple_structure() {
        let mut program = lower(
            "struct Value { let item: Int32 }\n\
             func carry(value: Tuple<Value>) -> Unit { return }\n",
        );
        let tuple_type = program.functions()[0].parameters()[0].type_();
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].declared_type = tuple_type;
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "aggregate data types are terms over built-ins, binders, authenticated target carriers or pointers, nominal data types, tuples, and Arrays"
    )]
    fn publication_rejects_an_unsupported_tuple_element() {
        let mut program = lower(
            "struct Value { let item: Int32 }\n\
             func carry(value: Tuple<Int>, function: Func (Int32) -> Int32) -> Unit { return }\n",
        );
        let tuple_type = program.functions()[0].parameters()[0].type_();
        let function_type = program.functions()[0].parameters()[1].type_();
        let mut malformed_tuple = program
            .term(tuple_type.term())
            .expect("the tuple type belongs to this program")
            .clone();
        let GenericLIRCompileTimeTermKind::TupleType { elements } = &mut malformed_tuple.kind
        else {
            panic!("the fixture's first parameter should be a structural tuple")
        };
        elements[0] = function_type;
        program.replace_test_term(malformed_tuple);
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].declared_type = tuple_type;
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "aggregate data types are terms over built-ins, binders, authenticated target carriers or pointers, nominal data types, tuples, and Arrays"
    )]
    fn publication_rejects_an_unsupported_field_that_bypasses_semantic_preflight() {
        let mut program = lower(
            "struct Value { let item: Int32 }\n\
             func retain(value: Func (Int32) -> Int32) -> Unit { return }\n",
        );
        let function_type = program.functions()[0].parameters()[0].type_();
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].declared_type = function_type;
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let fixture = crate::semantic_test_support::StandardKernelModule::parse(
            "generic-struct-validation.lace",
            text,
        );
        let checked = lace_sema::check_module(fixture.kernel_input(), fixture.module())
            .expect("the generic struct validation fixture should pass semantic checking");

        crate::lower_checked_program(&checked)
            .expect("the unmodified runtime-ready fixture should lower")
    }
}
