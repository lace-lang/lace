//! Publication validation for nominal generic-LIR struct definitions.
//!
//! Semantic checking establishes source validity and runtime readiness, but
//! generic lowering constructs new owner-qualified identities and terms. This
//! validator independently seals that translated graph: declarations and type
//! terms must point back to their exact nominal definition, fields must match
//! their owner-local positions, and every logical layout path must end in an
//! admitted logical leaf without a by-value containment cycle. Structural
//! tuples recurse through their elements in order while retaining no nominal
//! identity of their own. `Unit`, `Bool`, `Int32`, authenticated target
//! integers, and opaque raw or recursively typed target pointers can enter
//! sealed monomorphic LIR. Pointer pointees are not by-value containment edges:
//! this validator preserves their authenticated recursive type terms without
//! treating them as stored nominal children.
//!
//! Readiness is proved from the retained definitions rather than copied as a
//! boolean. That keeps this boundary capable of detecting a lowering bug that
//! omitted a field, retained an alias-shaped term, or connected a field to the
//! wrong nominal owner.
//!

use std::collections::HashSet;

use crate::{
    GenericLIRBindingOrigin, GenericLIRBuiltinType, GenericLIRCompileTimeTermKind,
    GenericLIRCompileTimeTermType, GenericLIRConcreteValue, GenericLIRDeclarationKind,
    GenericLIRProgram, GenericLIRStoredField, GenericLIRStructDefinition, GenericLIRStructID,
    GenericLIRType,
};

/// Proves that every nominal definition has one closed, finite runtime shape.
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

    assert_acyclic_struct_graph(program);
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
    assert!(
        declaration.outer_content().is_none(),
        "the initial non-generic struct subset has no enclosing declaration layer"
    );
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
    assert_eq!(
        runtime_carrier(program, definition.type_()),
        RuntimeCarrier::Struct(definition.id()),
        "a struct definition retains its exact canonical nominal type"
    );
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
/// runtime carrier check rejects aliases or unsupported residual type forms.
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
    let mut field_names = HashSet::new();
    for (ordinal, field) in definition.fields().iter().enumerate() {
        assert_stored_field(program, definition, field, ordinal, &mut field_names);
    }
}

/// Checks one stored field against its enclosing definition and target type.
///
fn assert_stored_field<'name>(
    program: &GenericLIRProgram,
    definition: &GenericLIRStructDefinition,
    field: &'name GenericLIRStoredField,
    ordinal: usize,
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
    assert_runtime_type_is_well_formed(program, field.declared_type());
}

/// Recomputes and proves the complete by-value containment graph acyclic.
///
fn assert_acyclic_struct_graph(program: &GenericLIRProgram) {
    // The semantic layer has already diagnosed source cycles. Recomputing the
    // graph from lowered field terms proves that identity translation neither
    // introduced a cycle nor replaced an alias-normalized edge with a
    // different target.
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

/// One alias-normalized runtime carrier admitted by the struct-definition boundary.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RuntimeCarrier {
    Unit,
    Bool,
    Int32,
    /// A target-owned logical leaf with no nominal by-value containment edge.
    TargetOwned,
    Struct(GenericLIRStructID),
    /// A structural product whose elements require recursive validation.
    Tuple,
}

/// Classifies one retained type term or rejects a residual unsupported shape.
///
fn runtime_carrier(program: &GenericLIRProgram, type_: GenericLIRType) -> RuntimeCarrier {
    let term = program
        .term(type_.term())
        .expect("stored-field types belong to their generic LIR program");
    let GenericLIRCompileTimeTermType::Known(classifier) = term.type_descriptor() else {
        panic!("a stored-field type is classified by the ordinary Type value")
    };
    let classifier = program
        .term(classifier.term())
        .expect("stored-field classifiers belong to their generic LIR program");
    assert!(
        matches!(
            classifier.kind(),
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
                GenericLIRBuiltinType::Type
            ))
        ),
        "a stored-field type is classified by the canonical Type value"
    );

    match term.kind() {
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Unit,
        )) => RuntimeCarrier::Unit,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Bool,
        )) => RuntimeCarrier::Bool,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Int32,
        )) => RuntimeCarrier::Int32,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::NominalStructType(
            structure,
        )) => RuntimeCarrier::Struct(*structure),
        GenericLIRCompileTimeTermKind::TupleType { .. } => RuntimeCarrier::Tuple,
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::TargetCarrierType(_))
        | GenericLIRCompileTimeTermKind::TargetPointerType { .. } => RuntimeCarrier::TargetOwned,
        _ => {
            panic!(
                "stored-field types are alias-normalized Unit, Bool, Int32, authenticated target carriers or pointers, nominal structs, or structural tuples over those types"
            )
        }
    }
}

/// Proves one complete stored type tree belongs to the admitted runtime subset.
///
/// Nominal leaves must be the exact canonical type of a retained definition.
/// Tuple nodes recursively validate every ordered child. Pointer nodes close
/// without visiting their pointee because pointee structure is not stored by
/// value in the enclosing aggregate.
///
fn assert_runtime_type_is_well_formed(program: &GenericLIRProgram, type_: GenericLIRType) {
    match runtime_carrier(program, type_) {
        RuntimeCarrier::Struct(child) => {
            let child_definition = program
                .struct_definition(child)
                .expect("a struct-valued field names a local nominal definition");
            assert_eq!(
                type_,
                child_definition.type_(),
                "a struct-valued field uses its target's canonical nominal type"
            );
        }
        RuntimeCarrier::Tuple => {
            let term = program
                .term(type_.term())
                .expect("a tuple-valued field type belongs to its generic LIR program");
            let GenericLIRCompileTimeTermKind::TupleType { elements } = term.kind() else {
                unreachable!("runtime carrier classification identified tuple structure")
            };
            assert!(
                !elements.is_empty(),
                "Unit is the only generic-LIR representation of the empty tuple type"
            );
            for element in elements {
                assert_runtime_type_is_well_formed(program, *element);
            }
        }
        RuntimeCarrier::Unit
        | RuntimeCarrier::Bool
        | RuntimeCarrier::Int32
        | RuntimeCarrier::TargetOwned => {}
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
    match runtime_carrier(program, type_) {
        RuntimeCarrier::Struct(child) => {
            program
                .struct_definition(child)
                .expect("layout containment edges resolve local nominal definitions");
            assert_acyclic_layout(program, child, states);
        }
        RuntimeCarrier::Tuple => {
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
        RuntimeCarrier::Unit
        | RuntimeCarrier::Bool
        | RuntimeCarrier::Int32
        | RuntimeCarrier::TargetOwned => {}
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
    #[should_panic(expected = "a struct definition retains its exact canonical nominal type")]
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
        expected = "stored-field types are alias-normalized Unit, Bool, Int32, authenticated target carriers or pointers, nominal structs, or structural tuples over those types"
    )]
    fn publication_rejects_an_unsupported_tuple_element() {
        let mut program = lower(
            "struct Value { let item: Int32 }\n\
             func carry(value: Tuple<Int>) -> Unit { return }\n",
        );
        let tuple_type = program.functions()[0].parameters()[0].type_();
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].declared_type = tuple_type;
        program.replace_test_struct_definition(definition);

        assert_struct_definitions_are_well_formed(&program);
    }

    #[test]
    #[should_panic(
        expected = "stored-field types are alias-normalized Unit, Bool, Int32, authenticated target carriers or pointers, nominal structs, or structural tuples over those types"
    )]
    fn publication_rejects_an_unsupported_field_that_bypasses_semantic_preflight() {
        let mut program = lower(
            "struct Value { let item: Int32 }\n\
             func retain(value: Int) -> Int { return value }\n",
        );
        let int_type = program.functions()[0].parameters()[0].type_();
        let mut definition = program.struct_definitions()[0].clone();
        definition.fields[0].declared_type = int_type;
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
