//! Behavioral contracts for program-owned protocol identities.
//!
//! Protocol semantics must keep three related values distinct. A constructor
//! is the generic compile-time operation introduced by an interface, a fully
//! applied proposition is a type, and a conformance witness is a value of that
//! proposition. These tests exercise that semantic boundary through the store
//! API. Source functions stand in for interface declarations and requirements
//! until syntax indexing grows the corresponding declaration-content forms.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{DeclarationSyntax, FunctionDeclarationSyntax, ModuleSyntax};

use crate::identity::{TypeAddress, TypeID};
use crate::{
    BuiltinType, CompileTimeIntrinsic, CompileTimeNormalForm, CompileTimeNormalizer,
    CompileTimeTerm, CompileTimeTermStore, ConcreteValue, ConformanceWitnessID, DeclContentID,
    DeclRef, DeclarationIndex, NeutralCompileTimeTerm, ProtocolConstructorID,
    ProtocolPropositionID, ProtocolStore, ProtocolStoreError, RequirementImplementation,
    SemanticDatabase, SemanticProgramID, TrueSubtypeRelation, TypeProjectionError, TypeStore,
    UniverseLevel,
};

struct ProtocolFixture {
    program: SemanticProgramID,
    types: TypeStore,
    declarations: DeclarationIndex,
    protocols: ProtocolStore,
}

impl ProtocolFixture {
    fn new() -> Self {
        let program = SemanticProgramID::fresh();
        let types = TypeStore::new(program);
        let declarations = DeclarationIndex::new(program, &types);
        let protocols = ProtocolStore::new(program);

        Self {
            program,
            types,
            declarations,
            protocols,
        }
    }

    fn index_generic_function(&mut self, source: &str) -> (DeclRef, DeclContentID) {
        let function = parse_function(source);
        let indexed = self.declarations.index_function(0, &function);
        let generic_content = indexed
            .generic_content()
            .expect("the protocol stand-in should be generic");

        (
            self.declarations.reference_to_content(generic_content),
            indexed.function_content(),
        )
    }

    fn index_function(&mut self, source: &str) -> DeclRef {
        let function = parse_function(source);
        let indexed = self.declarations.index_function(0, &function);
        self.declarations
            .reference_to_content(indexed.function_content())
    }

    fn protocol_counts(&self) -> (usize, usize, usize) {
        (
            self.protocols.constructor_count(),
            self.protocols.proposition_count(),
            self.protocols.witness_count(),
        )
    }
}

#[test]
fn constructors_are_nominal_interned_values_with_authoritative_requirement_order() {
    let mut fixture = ProtocolFixture::new();
    let (printable_declaration, _) = fixture.index_generic_function(
        "func Printable<This: Type, Format: Type>() -> Int32 { return 0 }\n",
    );
    let display_requirement = fixture
        .index_function("func display(value: Int32) -> Int32 { return value }\n")
        .content();
    let debug_requirement = fixture
        .index_function("func debug(value: Int32) -> Int32 { return value }\n")
        .content();

    let constructor = fixture
        .protocols
        .intern_constructor(
            &fixture.declarations,
            printable_declaration,
            2,
            Box::new([display_requirement, debug_requirement]),
        )
        .unwrap();
    let reinterned = fixture
        .protocols
        .intern_constructor(
            &fixture.declarations,
            printable_declaration,
            2,
            Box::new([display_requirement, debug_requirement]),
        )
        .unwrap();
    let data = fixture.protocols.constructor(constructor).unwrap();
    let value = fixture.protocols.constructor_value(constructor).unwrap();

    assert_eq!(constructor, reinterned);
    assert_eq!(fixture.protocols.constructor_count(), 1);
    assert_eq!(data.declaration(), printable_declaration);
    assert_eq!(data.parameter_count(), 2);
    assert_eq!(
        data.requirements(),
        &[display_requirement, debug_requirement]
    );
    assert_eq!(value.as_protocol_constructor(), Some(constructor));
    assert_eq!(value.as_type_value(), None);
    assert_eq!(
        fixture
            .types
            .project_type_term(CompileTimeTerm::Concrete(value)),
        Err(TypeProjectionError::NotAType)
    );

    let (other_declaration, _) = fixture.index_generic_function(
        "func OtherProtocol<This: Type, Format: Type>() -> Int32 { return 0 }\n",
    );
    let other = fixture
        .protocols
        .intern_constructor(
            &fixture.declarations,
            other_declaration,
            2,
            Box::new([display_requirement, debug_requirement]),
        )
        .unwrap();
    assert_ne!(constructor, other, "constructors use declaration identity");
}

#[test]
fn propositions_intern_complete_ordered_applications_as_protocol_classified_types() {
    let mut fixture = ProtocolFixture::new();
    let (pair_declaration, _) = fixture
        .index_generic_function("func Pairwise<This: Type, Other: Type>() -> Int32 { return 0 }\n");
    let (other_declaration, _) = fixture.index_generic_function(
        "func OtherPairwise<This: Type, Other: Type>() -> Int32 { return 0 }\n",
    );
    let constructor = fixture
        .protocols
        .intern_constructor(&fixture.declarations, pair_declaration, 2, Box::new([]))
        .unwrap();
    let other_constructor = fixture
        .protocols
        .intern_constructor(&fixture.declarations, other_declaration, 2, Box::new([]))
        .unwrap();
    let int = normal_type(fixture.types.int());
    let int32 = normal_type(fixture.types.int32());

    let proposition = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([int.clone(), int32.clone()]),
        )
        .unwrap();
    let reinterned = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([int.clone(), int32.clone()]),
        )
        .unwrap();
    let reversed = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([int32.clone(), int.clone()]),
        )
        .unwrap();
    let different_argument = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([int.clone(), int.clone()]),
        )
        .unwrap();
    let other = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            other_constructor,
            Box::new([int.clone(), int32.clone()]),
        )
        .unwrap();
    let data = fixture.protocols.proposition(proposition).unwrap();

    assert_eq!(proposition, reinterned);
    assert_ne!(proposition, reversed, "argument order is semantic");
    assert_ne!(
        proposition, different_argument,
        "argument values are semantic"
    );
    assert_ne!(proposition, other, "the constructor is semantic");
    assert_eq!(fixture.protocols.proposition_count(), 4);
    assert_eq!(data.constructor(), constructor);
    assert_eq!(data.arguments(), &[int, int32]);
    assert_eq!(
        fixture
            .types
            .project_type_term(data.checked_type().as_compile_time_term())
            .unwrap(),
        data.checked_type()
    );
    assert_eq!(
        fixture
            .types
            .most_specific_type_of(data.checked_type())
            .unwrap(),
        fixture.types.protocol_classifier()
    );
    assert!(fixture
        .types
        .is_builtin(fixture.types.protocol_classifier(), BuiltinType::Protocol));
    assert!(matches!(
        fixture.types.classify_true_subtyping(
            fixture.types.protocol_classifier(),
            fixture.types.universe(UniverseLevel::new(1)),
        ),
        Ok(TrueSubtypeRelation::ProperSubtype(_))
    ));
    assert_eq!(
        fixture
            .types
            .classify_true_subtyping(fixture.types.int32(), data.checked_type())
            .unwrap(),
        TrueSubtypeRelation::Unrelated,
        "conformance propositions do not create true-subtype edges"
    );
    assert_eq!(
        fixture
            .types
            .classify_true_subtyping(data.checked_type(), fixture.types.int32())
            .unwrap(),
        TrueSubtypeRelation::Unrelated
    );
    assert_eq!(
        fixture
            .types
            .classify_true_subtyping(data.checked_type(), fixture.types.protocol_classifier())
            .unwrap(),
        TrueSubtypeRelation::Unrelated,
        "classification is not itself a true-subtype edge"
    );
    assert_eq!(
        fixture
            .types
            .classify_true_subtyping(fixture.types.protocol_classifier(), data.checked_type())
            .unwrap(),
        TrueSubtypeRelation::Unrelated
    );
}

#[test]
fn witnesses_intern_exact_implementations_and_canonicalize_requirement_entries() {
    let mut fixture = ProtocolFixture::new();
    let (constructor_declaration, _) =
        fixture.index_generic_function("func Convertible<This: Type>() -> Int32 { return 0 }\n");
    let first_requirement =
        fixture.index_function("func first_requirement(value: Int32) -> Int32 { return value }\n");
    let second_requirement =
        fixture.index_function("func second_requirement(value: Int32) -> Int32 { return value }\n");
    let first_satisfaction =
        fixture.index_function("func first_satisfaction(value: Int32) -> Int32 { return value }\n");
    let second_satisfaction = fixture
        .index_function("func second_satisfaction(value: Int32) -> Int32 { return value }\n");
    let constructor = fixture
        .protocols
        .intern_constructor(
            &fixture.declarations,
            constructor_declaration,
            1,
            Box::new([first_requirement.content(), second_requirement.content()]),
        )
        .unwrap();
    let subject = normal_type(fixture.types.int32());
    let proposition = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([subject]),
        )
        .unwrap();
    let (implementation_generic, implementation_content) = fixture
        .index_generic_function("func Int32Conformance<Tag: Type>() -> Int32 { return 0 }\n");
    let implementation_environment = fixture
        .declarations
        .intern_substitution_environment(
            implementation_generic,
            Box::new([normal_type(fixture.types.int())]),
        )
        .unwrap();
    let implementation = fixture
        .declarations
        .select_content_under_substitutions(implementation_content, implementation_environment)
        .unwrap();
    let entries = vec![
        RequirementImplementation::new(second_requirement, second_satisfaction),
        RequirementImplementation::new(first_requirement, first_satisfaction),
    ];

    let witness = fixture
        .protocols
        .intern_witness(
            &fixture.declarations,
            proposition,
            implementation,
            entries.clone(),
        )
        .unwrap();
    let reinterned = fixture
        .protocols
        .intern_witness(&fixture.declarations, proposition, implementation, entries)
        .unwrap();
    let data = fixture.protocols.witness(witness).unwrap();
    let canonical_entries = data.requirement_implementations();

    assert_eq!(witness, reinterned);
    assert_eq!(fixture.protocols.witness_count(), 1);
    assert_eq!(data.proposition(), proposition);
    assert_eq!(data.implementation(), implementation);
    assert_eq!(data.substitutions(), implementation_environment);
    assert_eq!(canonical_entries[0].requirement(), first_requirement);
    assert_eq!(canonical_entries[0].implementation(), first_satisfaction);
    assert_eq!(canonical_entries[1].requirement(), second_requirement);
    assert_eq!(canonical_entries[1].implementation(), second_satisfaction);

    let value = fixture.protocols.witness_value(witness).unwrap();
    assert_eq!(value.as_conformance_witness(), Some(witness));
    assert_eq!(value.as_type_value(), None);

    let alternate_implementation =
        fixture.index_function("func AlternateConformance() -> Int32 { return 0 }\n");
    let alternate_satisfaction = fixture
        .index_function("func alternate_satisfaction(value: Int32) -> Int32 { return value }\n");
    let different_implementation = fixture
        .protocols
        .intern_witness(
            &fixture.declarations,
            proposition,
            alternate_implementation,
            vec![
                RequirementImplementation::new(first_requirement, first_satisfaction),
                RequirementImplementation::new(second_requirement, second_satisfaction),
            ],
        )
        .unwrap();
    let different_requirement_map = fixture
        .protocols
        .intern_witness(
            &fixture.declarations,
            proposition,
            implementation,
            vec![
                RequirementImplementation::new(first_requirement, alternate_satisfaction),
                RequirementImplementation::new(second_requirement, second_satisfaction),
            ],
        )
        .unwrap();
    assert_ne!(witness, different_implementation);
    assert_ne!(witness, different_requirement_map);
    assert_ne!(different_implementation, different_requirement_map);
    assert_eq!(fixture.protocols.witness_count(), 3);
}

#[test]
fn invalid_requirement_maps_are_rejected_without_partially_interning_witnesses() {
    let mut fixture = ProtocolFixture::new();
    let (constructor_declaration, _) =
        fixture.index_generic_function("func Required<This: Type>() -> Int32 { return 0 }\n");
    let required =
        fixture.index_function("func required(value: Int32) -> Int32 { return value }\n");
    let also_required =
        fixture.index_function("func also_required(value: Int32) -> Int32 { return value }\n");
    let unexpected =
        fixture.index_function("func unexpected(value: Int32) -> Int32 { return value }\n");
    let satisfaction =
        fixture.index_function("func satisfaction(value: Int32) -> Int32 { return value }\n");
    let implementation =
        fixture.index_function("func conformance_implementation() -> Int32 { return 0 }\n");
    let constructor = fixture
        .protocols
        .intern_constructor(
            &fixture.declarations,
            constructor_declaration,
            1,
            Box::new([required.content(), also_required.content()]),
        )
        .unwrap();
    let subject = normal_type(fixture.types.int32());
    let proposition = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([subject]),
        )
        .unwrap();
    let unchanged_counts = fixture.protocol_counts();

    let duplicate = fixture.protocols.intern_witness(
        &fixture.declarations,
        proposition,
        implementation,
        vec![
            RequirementImplementation::new(required, satisfaction),
            RequirementImplementation::new(required, satisfaction),
        ],
    );
    assert!(
        duplicate.is_err(),
        "duplicate requirement entries are invalid"
    );
    assert_eq!(fixture.protocol_counts(), unchanged_counts);

    let missing = fixture.protocols.intern_witness(
        &fixture.declarations,
        proposition,
        implementation,
        vec![RequirementImplementation::new(required, satisfaction)],
    );
    assert!(
        missing.is_err(),
        "every requirement needs an implementation"
    );
    assert_eq!(fixture.protocol_counts(), unchanged_counts);

    let unexpected = fixture.protocols.intern_witness(
        &fixture.declarations,
        proposition,
        implementation,
        vec![
            RequirementImplementation::new(required, satisfaction),
            RequirementImplementation::new(unexpected, satisfaction),
        ],
    );
    assert!(
        unexpected.is_err(),
        "entries outside the constructor's requirements are invalid"
    );
    assert_eq!(fixture.protocol_counts(), unchanged_counts);

    let mut foreign = ProtocolFixture::new();
    let foreign_satisfaction = foreign
        .index_function("func foreign_satisfaction(value: Int32) -> Int32 { return value }\n");
    let late_foreign = fixture.protocols.intern_witness(
        &fixture.declarations,
        proposition,
        implementation,
        vec![
            RequirementImplementation::new(required, satisfaction),
            RequirementImplementation::new(also_required, foreign_satisfaction),
        ],
    );
    assert!(matches!(
        late_foreign,
        Err(ProtocolStoreError::ForeignRequirementImplementation { implementation })
            if implementation == foreign_satisfaction
    ));
    assert_eq!(fixture.protocol_counts(), unchanged_counts);
}

#[test]
fn foreign_protocol_and_declaration_identities_are_rejected_atomically() {
    let mut local = ProtocolFixture::new();
    let mut foreign = ProtocolFixture::new();
    let (local_declaration, local_implementation_content) =
        local.index_generic_function("func LocalProtocol<This: Type>() -> Int32 { return 0 }\n");
    let (foreign_declaration, foreign_implementation_content) = foreign
        .index_generic_function("func ForeignProtocol<This: Type>() -> Int32 { return 0 }\n");
    let local_constructor = local
        .protocols
        .intern_constructor(&local.declarations, local_declaration, 1, Box::new([]))
        .unwrap();
    let foreign_constructor = foreign
        .protocols
        .intern_constructor(&foreign.declarations, foreign_declaration, 1, Box::new([]))
        .unwrap();
    let local_subject = normal_type(local.types.int32());
    let local_proposition = local
        .protocols
        .intern_proposition(
            &mut local.types,
            &local.declarations,
            local_constructor,
            Box::new([local_subject]),
        )
        .unwrap();
    let foreign_subject = normal_type(foreign.types.int32());
    let foreign_proposition = foreign
        .protocols
        .intern_proposition(
            &mut foreign.types,
            &foreign.declarations,
            foreign_constructor,
            Box::new([foreign_subject]),
        )
        .unwrap();
    let foreign_implementation = foreign
        .declarations
        .reference_to_content(foreign_implementation_content);
    let foreign_witness = foreign
        .protocols
        .intern_witness(
            &foreign.declarations,
            foreign_proposition,
            foreign_implementation,
            Vec::new(),
        )
        .unwrap();
    let unchanged_counts = local.protocol_counts();

    assert!(matches!(
        local.protocols.intern_constructor(
            &local.declarations,
            foreign_declaration,
            1,
            Box::new([]),
        ),
        Err(ProtocolStoreError::ForeignConstructorDeclaration { declaration })
            if declaration == foreign_declaration
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let local_subject = normal_type(local.types.int32());
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            foreign_constructor,
            Box::new([local_subject]),
        ),
        Err(ProtocolStoreError::ForeignProtocolConstructor { constructor })
            if constructor == foreign_constructor
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    assert!(matches!(
        local.protocols.intern_witness(
            &local.declarations,
            foreign_proposition,
            local
                .declarations
                .reference_to_content(local_implementation_content),
            Vec::new(),
        ),
        Err(ProtocolStoreError::ForeignProtocolProposition { proposition })
            if proposition == foreign_proposition
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    assert!(matches!(
        local.protocols.constructor_value(foreign_constructor),
        Err(ProtocolStoreError::ForeignProtocolConstructor { constructor })
            if constructor == foreign_constructor
    ));
    assert!(matches!(
        local.protocols.witness_value(foreign_witness),
        Err(ProtocolStoreError::ForeignConformanceWitness { witness }) if witness == foreign_witness
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let foreign_constructor_argument = CompileTimeNormalForm::Concrete(
        foreign
            .protocols
            .constructor_value(foreign_constructor)
            .unwrap(),
    );
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            local_constructor,
            Box::new([foreign_constructor_argument]),
        ),
        Err(ProtocolStoreError::ForeignPropositionArgumentConstructor {
            argument_index,
            constructor,
        }) if argument_index == 0 && constructor == foreign_constructor
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let foreign_witness_argument =
        CompileTimeNormalForm::Concrete(foreign.protocols.witness_value(foreign_witness).unwrap());
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            local_constructor,
            Box::new([foreign_witness_argument]),
        ),
        Err(ProtocolStoreError::ForeignPropositionArgumentWitness {
            argument_index,
            witness,
        }) if argument_index == 0 && witness == foreign_witness
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let local_environment = local_declaration.substitutions();
    let foreign_environment = foreign_declaration.substitutions();
    let local_content_foreign_environment =
        DeclRef::new(local_implementation_content, foreign_environment);
    assert!(matches!(
        local.protocols.intern_witness(
            &local.declarations,
            local_proposition,
            local_content_foreign_environment,
            Vec::new(),
        ),
        Err(ProtocolStoreError::ForeignWitnessImplementation { implementation })
            if implementation == local_content_foreign_environment
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let foreign_content_local_environment =
        DeclRef::new(foreign_implementation_content, local_environment);
    assert!(matches!(
        local.protocols.intern_witness(
            &local.declarations,
            local_proposition,
            foreign_content_local_environment,
            Vec::new(),
        ),
        Err(ProtocolStoreError::ForeignWitnessImplementation { implementation })
            if implementation == foreign_content_local_environment
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);
}

#[test]
fn poisoned_unknown_and_mismatched_store_inputs_are_rejected_atomically() {
    let mut local = ProtocolFixture::new();
    let mut foreign = ProtocolFixture::new();
    let (constructor_declaration, implementation_content) =
        local.index_generic_function("func Checked<This: Type>() -> Int32 { return 0 }\n");
    let constructor = local
        .protocols
        .intern_constructor(
            &local.declarations,
            constructor_declaration,
            1,
            Box::new([]),
        )
        .unwrap();
    let unchanged_counts = local.protocol_counts();

    let poisoned = CompileTimeNormalForm::Poisoned {
        type_id: local.types.int32().type_id(),
    };
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            constructor,
            Box::new([poisoned]),
        ),
        Err(ProtocolStoreError::PoisonedPropositionArgument {
            argument_index: 0,
            ..
        })
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let unknown_type = TypeID::new(local.program, TypeAddress::Interned(usize::MAX));
    let unknown_type_argument =
        CompileTimeNormalForm::Concrete(ConcreteValue::type_value(unknown_type));
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            constructor,
            Box::new([unknown_type_argument]),
        ),
        Err(ProtocolStoreError::UnknownPropositionArgumentType {
            argument_index: 0,
            type_id,
        }) if type_id == unknown_type
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let unknown_declaration = DeclRef::new(
        DeclContentID::new(local.program, usize::MAX),
        constructor_declaration.substitutions(),
    );
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            constructor,
            Box::new([CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::RigidParameter(unknown_declaration),
            )]),
        ),
        Err(ProtocolStoreError::UnknownPropositionArgumentDeclaration {
            argument_index: 0,
            declaration,
        }) if declaration == unknown_declaration
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let unknown_constructor = ProtocolConstructorID::new(local.program, usize::MAX);
    let unknown_proposition = ProtocolPropositionID::new(local.program, usize::MAX);
    let unknown_witness = ConformanceWitnessID::new(local.program, usize::MAX);
    let local_int32 = normal_type(local.types.int32());
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            unknown_constructor,
            Box::new([local_int32]),
        ),
        Err(ProtocolStoreError::UnknownProtocolConstructor { constructor: id })
            if id == unknown_constructor
    ));
    assert!(matches!(
        local.protocols.intern_witness(
            &local.declarations,
            unknown_proposition,
            local
                .declarations
                .reference_to_content(implementation_content),
            Vec::new(),
        ),
        Err(ProtocolStoreError::UnknownProtocolProposition { proposition: id })
            if id == unknown_proposition
    ));
    assert!(matches!(
        local.protocols.constructor_value(unknown_constructor),
        Err(ProtocolStoreError::UnknownProtocolConstructor { constructor: id })
            if id == unknown_constructor
    ));
    assert!(matches!(
        local.protocols.witness_value(unknown_witness),
        Err(ProtocolStoreError::UnknownConformanceWitness { witness: id })
            if id == unknown_witness
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let local_int32 = normal_type(local.types.int32());
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &foreign.declarations,
            constructor,
            Box::new([local_int32]),
        ),
        Err(ProtocolStoreError::ForeignSemanticProgram)
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let semantic_database = SemanticDatabase::new();
    let terms = CompileTimeTermStore::new();
    let mismatched_normalizer = std::panic::catch_unwind(|| {
        CompileTimeNormalizer::new(
            &local.types,
            &local.declarations,
            &foreign.protocols,
            &semantic_database,
            &terms,
        )
    });
    assert!(mismatched_normalizer.is_err());
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let (foreign_declaration, _) =
        foreign.index_generic_function("func ForeignChecked<This: Type>() -> Int32 { return 0 }\n");
    let foreign_constructor = foreign
        .protocols
        .intern_constructor(&foreign.declarations, foreign_declaration, 1, Box::new([]))
        .unwrap();
    let foreign_subject = normal_type(foreign.types.int32());
    let foreign_proposition = foreign
        .protocols
        .intern_proposition(
            &mut foreign.types,
            &foreign.declarations,
            foreign_constructor,
            Box::new([foreign_subject]),
        )
        .unwrap();
    let foreign_type_projection = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        local.types.intern_protocol_proposition(foreign_proposition)
    }));
    assert!(foreign_type_projection.is_err());
}

#[test]
fn proposition_arguments_validate_nested_owners_before_mutating_the_store() {
    let mut local = ProtocolFixture::new();
    let mut foreign = ProtocolFixture::new();
    let (constructor_declaration, _) =
        local.index_generic_function("func Nested<This: Type>() -> Int32 { return 0 }\n");
    let foreign_function =
        foreign.index_function("func foreign_function(value: Int32) -> Int32 { return value }\n");
    let constructor = local
        .protocols
        .intern_constructor(
            &local.declarations,
            constructor_declaration,
            1,
            Box::new([]),
        )
        .unwrap();
    let unchanged_counts = local.protocol_counts();
    let foreign_value_nested_in_intrinsic =
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            arguments: Box::new([
                CompileTimeNormalForm::Concrete(local.types.int32_value(1)),
                CompileTimeNormalForm::Concrete(foreign.types.int32_value(2)),
            ]),
        });

    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            constructor,
            Box::new([foreign_value_nested_in_intrinsic]),
        ),
        Err(ProtocolStoreError::ForeignPropositionArgumentType { argument_index, type_id })
            if argument_index == 0 && type_id == foreign.types.int32().type_id()
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let foreign_declaration_nested_in_specialization =
        CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: foreign_function,
            arguments: Box::new([normal_type(local.types.int32())]),
        });
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            constructor,
            Box::new([foreign_declaration_nested_in_specialization]),
        ),
        Err(ProtocolStoreError::ForeignPropositionArgumentDeclaration {
            argument_index,
            declaration,
        }) if argument_index == 0 && declaration == foreign_function
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);
}

#[test]
fn constructor_and_witness_values_normalize_with_their_distinct_semantic_types() {
    let mut fixture = ProtocolFixture::new();
    let (constructor_declaration, implementation_content) =
        fixture.index_generic_function("func Marker<This: Type>() -> Int32 { return 0 }\n");
    let constructor = fixture
        .protocols
        .intern_constructor(
            &fixture.declarations,
            constructor_declaration,
            1,
            Box::new([]),
        )
        .unwrap();
    let subject = normal_type(fixture.types.int32());
    let proposition = fixture
        .protocols
        .intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            constructor,
            Box::new([subject]),
        )
        .unwrap();
    let implementation = fixture
        .declarations
        .reference_to_content(implementation_content);
    let witness = fixture
        .protocols
        .intern_witness(
            &fixture.declarations,
            proposition,
            implementation,
            Vec::new(),
        )
        .unwrap();
    let constructor_value = fixture.protocols.constructor_value(constructor).unwrap();
    let witness_value = fixture.protocols.witness_value(witness).unwrap();
    let terms = CompileTimeTermStore::new();
    let semantic_database = SemanticDatabase::new();
    let normalizer = CompileTimeNormalizer::new(
        &fixture.types,
        &fixture.declarations,
        &fixture.protocols,
        &semantic_database,
        &terms,
    );
    let environment = normalizer.empty_environment();

    assert_eq!(
        normalizer
            .normalize(CompileTimeTerm::Concrete(constructor_value), &environment)
            .unwrap(),
        CompileTimeNormalForm::Concrete(constructor_value)
    );
    assert_eq!(
        normalizer
            .normalize_type_of(CompileTimeTerm::Concrete(constructor_value), &environment)
            .unwrap(),
        normal_type(fixture.types.universe(UniverseLevel::new(1)))
    );
    assert_eq!(
        normalizer
            .normalize(CompileTimeTerm::Concrete(witness_value), &environment)
            .unwrap(),
        CompileTimeNormalForm::Concrete(witness_value)
    );
    assert_eq!(
        normalizer
            .normalize_type_of(CompileTimeTerm::Concrete(witness_value), &environment)
            .unwrap(),
        normal_type(
            fixture
                .protocols
                .proposition(proposition)
                .unwrap()
                .checked_type(),
        )
    );
}

fn normal_type(checked_type: crate::CheckedTypeTerm) -> CompileTimeNormalForm {
    let CompileTimeTerm::Concrete(value) = checked_type.as_compile_time_term() else {
        panic!("a bootstrap checked type should be a concrete type value");
    };
    CompileTimeNormalForm::Concrete(value)
}

fn parse_function(text: &str) -> FunctionDeclarationSyntax {
    let module = parse_module(text);
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("test source should contain exactly one function");
    };

    function.as_ref().clone()
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("protocol-contract-test.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module")
}
