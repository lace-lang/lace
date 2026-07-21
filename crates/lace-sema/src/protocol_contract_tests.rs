//! Behavioral contracts for program-owned protocol identities.
//!
//! Protocol semantics must keep three related values distinct. A constructor
//! is the generic compile-time operation introduced by an interface, a fully
//! applied proposition is a type, and a conformance witness is a value of that
//! proposition. These tests exercise that semantic boundary through the store
//! API. Constructors and propositions use the same generic-plus-protocol
//! declaration shape produced for source interfaces.

use lace_source::SourceManager;
use lace_syntax::{
    DeclarationSyntax, FunctionDeclarationSyntax, InterfaceDeclarationSyntax, ModuleSyntax,
};

use crate::identity::{TypeAddress, TypeID};
use crate::{
    BuiltinType, CompileTimeIntrinsic, CompileTimeNormalForm, CompileTimeNormalizer,
    CompileTimeTerm, CompileTimeTermStore, ConcreteValue, ConformanceWitnessID, DeclContentID,
    DeclRef, DeclarationIndex, NeutralCompileTimeTerm, ProtocolConstructorID,
    ProtocolPropositionID, ProtocolStore, ProtocolStoreError, RequirementImplementation,
    SemanticDatabase, SemanticFact, SemanticProgramID, SemanticQuery, SemanticQueryCyclePolicy,
    TrueSubtypeRelation, TypeProjectionError, TypeStore, UniverseLevel,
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
        let declarations = DeclarationIndex::new(program);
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

    fn index_protocol(&mut self, source: &str) -> (DeclRef, DeclContentID) {
        let interface = parse_interface(source);
        let indexed = self
            .declarations
            .index_interface(0, &interface)
            .expect("a protocol-store fixture should not redeclare synthesized `This`");

        (
            self.declarations
                .reference_to_content(indexed.generic_content()),
            indexed.protocol_content(),
        )
    }

    fn specialized_protocol_declaration(
        &mut self,
        constructor: ProtocolConstructorID,
        arguments: &[CompileTimeNormalForm],
    ) -> DeclRef {
        let (generic, protocol_content) = {
            let constructor = self
                .protocols
                .constructor(constructor)
                .expect("the fixture should specialize a registered constructor");
            let generic = constructor.declaration();
            let generic_content = self
                .declarations
                .content(generic.content())
                .expect("a registered constructor should retain generic content");
            let crate::DeclContentKind::Generic(generic_kind) = generic_content.kind() else {
                panic!("a registered constructor should retain generic content");
            };
            (generic, generic_kind.inner_content())
        };
        let substitutions = self
            .declarations
            .intern_substitution_environment(
                generic,
                arguments.to_vec().into_boxed_slice(),
                Box::new([]),
            )
            .expect("fixture arguments should form a representation-valid frame");
        self.declarations
            .select_content_under_substitutions(protocol_content, substitutions)
            .expect("the specialized inner protocol should be selectable")
    }

    fn intern_proposition(
        &mut self,
        constructor: ProtocolConstructorID,
        arguments: Box<[CompileTimeNormalForm]>,
    ) -> Result<ProtocolPropositionID, ProtocolStoreError> {
        let declaration = self.specialized_protocol_declaration(constructor, &arguments);
        self.protocols.intern_proposition(
            &mut self.types,
            &self.declarations,
            constructor,
            declaration,
            arguments,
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
    let (printable_declaration, _) =
        fixture.index_protocol("interface Printable<Format: Type> {}\n");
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

    let (other_declaration, _) =
        fixture.index_protocol("interface OtherProtocol<Format: Type> {}\n");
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
fn protocol_query_kinds_state_their_cycle_contracts() {
    let mut fixture = ProtocolFixture::new();
    let (protocol_declaration, _) = fixture.index_protocol("interface QueryProtocol {}\n");
    let constructor = fixture
        .protocols
        .intern_constructor(&fixture.declarations, protocol_declaration, 1, Box::new([]))
        .unwrap();
    let subject = normal_type(fixture.types.int32());
    let proposition = fixture
        .intern_proposition(constructor, Box::new([subject]))
        .unwrap();
    let implementation =
        fixture.index_function("func query_implementation() -> Int32 { return 0 }\n");

    assert_eq!(
        SemanticQuery::ProtocolSignature(constructor).cycle_policy(),
        SemanticQueryCyclePolicy::Reject
    );
    assert_eq!(
        SemanticQuery::SpecializedProtocolSignature(proposition).cycle_policy(),
        SemanticQueryCyclePolicy::AcyclicByConstruction
    );
    assert_eq!(
        SemanticQuery::ImplementationSignature(implementation).cycle_policy(),
        SemanticQueryCyclePolicy::Reject
    );
    assert_eq!(
        SemanticQuery::ConformanceTemplate(implementation).cycle_policy(),
        SemanticQueryCyclePolicy::Reject
    );
}

#[test]
fn protocol_signature_cycle_recovery_caches_poison_and_owns_its_diagnostic() {
    let module = parse_module("interface Recursive {}\n");
    let mut checker = index_semantic_module(&module);
    let constructor = checker.indexed_interfaces[0].constructor;
    let query = SemanticQuery::ProtocolSignature(constructor);

    cache_protocol_signature_cycle_recovery(&mut checker, constructor);

    let cached_signature = {
        let record = checker
            .semantic_database
            .record(query)
            .expect("the simulated outer query should cache its recovered fact");
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            panic!("protocol recovery should preserve the query's fact kind");
        };
        assert!(
            signature.contains_error(),
            "an empty recovered marker contract must remain distinguishable from a valid marker"
        );
        assert_eq!(record.diagnostics().len(), 1);
        assert_eq!(
            record.diagnostics()[0].message(),
            "cyclic dependency while checking interface requirements"
        );
        signature.clone()
    };
    assert_eq!(
        checker.query_protocol_signature(None, constructor),
        cached_signature,
        "a later demand should reuse the recovered fact without another diagnostic"
    );
    assert_eq!(
        checker
            .semantic_database
            .record(query)
            .unwrap()
            .diagnostics()
            .len(),
        1
    );
}

#[test]
fn specialized_protocol_signature_propagates_protocol_cycle_poison() {
    let module = parse_module("interface Recursive {}\n");
    let mut checker = index_semantic_module(&module);
    let constructor = checker.indexed_interfaces[0].constructor;
    let proposition = intern_int32_proposition(&mut checker, 0);

    cache_protocol_signature_cycle_recovery(&mut checker, constructor);
    let specialized = checker.query_specialized_protocol_signature(None, proposition);

    assert!(
        specialized.contains_error(),
        "specialization must not turn a recovered protocol cycle into a valid marker contract"
    );
    let record = checker
        .semantic_database
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("specialization should cache its poisoned result");
    assert_eq!(
        record.dependencies(),
        &[SemanticQuery::ProtocolSignature(constructor)]
    );
    assert!(record.diagnostics().is_empty());
}

#[test]
fn specialized_protocol_signature_reentry_is_an_acyclic_provider_failure() {
    let module = parse_module("interface Marker {}\n");
    let mut checker = index_semantic_module(&module);
    let proposition = intern_int32_proposition(&mut checker, 0);
    let query = SemanticQuery::SpecializedProtocolSignature(proposition);
    assert!(matches!(
        checker.semantic_database.begin(query),
        crate::semantic_database::SemanticQueryEvaluation::Start
    ));

    let reentry = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        checker.query_specialized_protocol_signature(None, proposition)
    }));

    assert!(
        reentry.is_err(),
        "specialized protocol reentry must expose a provider dependency bug"
    );
    assert!(checker.semantic_database.record(query).is_none());
}

#[test]
fn implementation_signature_cycle_recovery_caches_a_poisoned_header() {
    let module = parse_module(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let mut checker = index_semantic_module(&module);
    let implementation = checker
        .declarations
        .reference_to_content(checker.indexed_implementations[0].exposed_content);
    let query = SemanticQuery::ImplementationSignature(implementation);
    assert!(matches!(
        checker.semantic_database.begin(query),
        crate::semantic_database::SemanticQueryEvaluation::Start
    ));

    let recovered = checker.query_implementation_signature(None, implementation);
    checker.semantic_database.finish(
        query,
        SemanticFact::ImplementationSignature(recovered.clone()),
    );

    assert!(recovered.contains_error());
    assert!(recovered.target_type().contains_error());
    assert!(recovered.proposition().is_none());
    let record = checker.semantic_database.record(query).unwrap();
    assert_eq!(record.diagnostics().len(), 1);
    assert_eq!(
        record.diagnostics()[0].message(),
        "cyclic dependency while checking implementation header"
    );
    assert_eq!(
        checker.query_implementation_signature(None, implementation),
        recovered
    );

    assert!(checker
        .query_conformance_template(None, implementation)
        .is_none());
    let template_record = checker
        .semantic_database
        .record(SemanticQuery::ConformanceTemplate(implementation))
        .expect("the poisoned header should still complete its dependent template query");
    assert_eq!(template_record.dependencies(), &[query]);
    assert!(template_record.diagnostics().is_empty());
}

#[test]
fn conformance_template_cycle_recovery_caches_none_and_owns_its_diagnostic() {
    let module = parse_module(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let mut checker = index_semantic_module(&module);
    let implementation = checker
        .declarations
        .reference_to_content(checker.indexed_implementations[0].exposed_content);
    let query = SemanticQuery::ConformanceTemplate(implementation);
    assert!(matches!(
        checker.semantic_database.begin(query),
        crate::semantic_database::SemanticQueryEvaluation::Start
    ));

    let recovered = checker.query_conformance_template(None, implementation);
    checker
        .semantic_database
        .finish(query, SemanticFact::ConformanceTemplate(recovered.clone()));

    assert!(recovered.is_none());
    {
        let record = checker.semantic_database.record(query).unwrap();
        assert!(matches!(
            record.fact(),
            SemanticFact::ConformanceTemplate(None)
        ));
        assert_eq!(record.diagnostics().len(), 1);
        assert_eq!(
            record.diagnostics()[0].message(),
            "cyclic dependency while matching conformance requirements"
        );
    }
    assert!(checker
        .query_conformance_template(None, implementation)
        .is_none());
    assert_eq!(
        checker
            .semantic_database
            .record(query)
            .unwrap()
            .diagnostics()
            .len(),
        1
    );
}

#[test]
fn generic_implementation_header_reuses_its_generic_signature_fact() {
    let module = parse_module(
        "interface Marker {}\n\
         implement<T: Type> Marker for T {}\n",
    );
    let mut checker = index_semantic_module(&module);
    let indexed = checker.indexed_implementations[0];
    let implementation = checker
        .declarations
        .reference_to_content(indexed.exposed_content);
    let generic = checker.declarations.reference_to_content(
        indexed
            .generic_content
            .expect("the implementation should retain its generic wrapper"),
    );
    let constructor = checker.indexed_interfaces[0].constructor;

    let header = checker.query_implementation_signature(None, implementation);

    let generic_record = checker
        .semantic_database
        .record(SemanticQuery::GenericSignature(generic))
        .expect("checking the header should demand its reusable telescope fact");
    let SemanticFact::GenericSignature(generic_signature) = generic_record.fact() else {
        panic!("a generic implementation telescope should use GenericSignature");
    };
    assert!(generic_record.dependencies().is_empty());
    assert_eq!(
        generic_signature.inner_declaration(),
        header.implementation()
    );
    assert_eq!(generic_signature.parameters(), header.parameters());
    let [parameter] = header.parameters() else {
        panic!("the implementation should retain rigid `T`");
    };
    assert_eq!(header.target_type(), parameter.type_term().unwrap());

    let header_record = checker
        .semantic_database
        .record(SemanticQuery::ImplementationSignature(implementation))
        .unwrap();
    assert_eq!(
        header_record.dependencies(),
        &[
            SemanticQuery::GenericSignature(generic),
            SemanticQuery::ProtocolSignature(constructor),
        ]
    );
}

#[test]
fn nested_generic_implementation_telescope_uses_only_its_outer_header_as_ambient() {
    let module = parse_module(
        "implement<Outer: Type> Int32 {\n\
             implement<Inner: Outer> Int32 {}\n\
         }\n",
    );
    let mut checker = index_semantic_module(&module);
    let outer = checker.indexed_implementations[0];
    let inner = checker.indexed_implementations[1];
    let outer_declaration = checker
        .declarations
        .reference_to_content(outer.exposed_content);
    let inner_generic = checker.declarations.reference_to_content(
        inner
            .generic_content
            .expect("the nested implementation should retain its own telescope"),
    );

    let inner_signature = checker.query_generic_signature(None, inner_generic);

    let outer_header = checker.query_implementation_signature(None, outer_declaration);
    let [outer_parameter] = outer_header.parameters() else {
        panic!("the outer implementation should retain rigid `Outer`");
    };
    let [inner_parameter] = inner_signature.parameters() else {
        panic!("the inner implementation should retain rigid `Inner`");
    };
    assert_eq!(
        inner_parameter.declared_type(),
        outer_parameter.type_term().unwrap(),
        "the inner annotation should resolve through the outer rigid environment"
    );
    let inner_record = checker
        .semantic_database
        .record(SemanticQuery::GenericSignature(inner_generic))
        .unwrap();
    assert_eq!(
        inner_record.dependencies(),
        &[SemanticQuery::ImplementationSignature(outer_declaration)],
        "the inner telescope must not depend on the implementation that it wraps"
    );
}

#[test]
fn propositions_intern_complete_ordered_applications_as_protocol_classified_types() {
    let mut fixture = ProtocolFixture::new();
    let (pair_declaration, _) = fixture.index_protocol("interface Pairwise<Other: Type> {}\n");
    let (other_declaration, _) =
        fixture.index_protocol("interface OtherPairwise<Other: Type> {}\n");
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
        .intern_proposition(constructor, Box::new([int.clone(), int32.clone()]))
        .unwrap();
    let reinterned = fixture
        .intern_proposition(constructor, Box::new([int.clone(), int32.clone()]))
        .unwrap();
    let reversed = fixture
        .intern_proposition(constructor, Box::new([int32.clone(), int.clone()]))
        .unwrap();
    let different_argument = fixture
        .intern_proposition(constructor, Box::new([int.clone(), int.clone()]))
        .unwrap();
    let other = fixture
        .intern_proposition(other_constructor, Box::new([int.clone(), int32.clone()]))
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
    assert_eq!(
        fixture
            .declarations
            .substitution_environment(data.declaration().substitutions())
            .unwrap()
            .arguments(),
        data.arguments()
    );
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
fn proposition_declarations_must_be_the_exact_specialized_inner_protocol() {
    let mut fixture = ProtocolFixture::new();
    let (first_declaration, _) = fixture.index_protocol("interface First {}\n");
    let (second_declaration, _) = fixture.index_protocol("interface Second {}\n");
    let first = fixture
        .protocols
        .intern_constructor(&fixture.declarations, first_declaration, 1, Box::new([]))
        .unwrap();
    let second = fixture
        .protocols
        .intern_constructor(&fixture.declarations, second_declaration, 1, Box::new([]))
        .unwrap();
    let int = normal_type(fixture.types.int());
    let int32 = normal_type(fixture.types.int32());
    let first_as_int = fixture.specialized_protocol_declaration(first, std::slice::from_ref(&int));
    let second_as_int32 =
        fixture.specialized_protocol_declaration(second, std::slice::from_ref(&int32));
    let ordinary_function = fixture
        .index_function("func not_a_protocol() -> Int32 { return 0 }\n")
        .content();
    let first_environment = first_as_int.substitutions();
    let ordinary_function = DeclRef::new(ordinary_function, first_environment);
    let unchanged_counts = fixture.protocol_counts();

    let mut foreign = ProtocolFixture::new();
    let (foreign_declaration, _) = foreign.index_protocol("interface Foreign {}\n");
    let foreign_constructor = foreign
        .protocols
        .intern_constructor(&foreign.declarations, foreign_declaration, 1, Box::new([]))
        .unwrap();
    let foreign_protocol =
        foreign.specialized_protocol_declaration(foreign_constructor, std::slice::from_ref(&int));

    assert!(matches!(
        fixture.protocols.intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            first,
            foreign_protocol,
            Box::new([int.clone()]),
        ),
        Err(ProtocolStoreError::ForeignPropositionDeclaration { declaration })
            if declaration == foreign_protocol
    ));
    assert!(matches!(
        fixture.protocols.intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            first,
            ordinary_function,
            Box::new([int.clone()]),
        ),
        Err(ProtocolStoreError::ExpectedProtocolPropositionDeclaration { declaration })
            if declaration == ordinary_function
    ));
    assert!(matches!(
        fixture.protocols.intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            first,
            second_as_int32,
            Box::new([int32.clone()]),
        ),
        Err(ProtocolStoreError::PropositionDeclarationConstructorMismatch {
            declaration,
            constructor,
        }) if declaration == second_as_int32 && constructor == first
    ));
    assert!(matches!(
        fixture.protocols.intern_proposition(
            &mut fixture.types,
            &fixture.declarations,
            first,
            first_as_int,
            Box::new([int32]),
        ),
        Err(ProtocolStoreError::PropositionDeclarationArgumentsMismatch {
            declaration,
            constructor,
        }) if declaration == first_as_int && constructor == first
    ));
    assert_eq!(fixture.protocol_counts(), unchanged_counts);
}

#[test]
fn witnesses_intern_exact_implementations_and_canonicalize_requirement_entries() {
    let mut fixture = ProtocolFixture::new();
    let (constructor_declaration, _) = fixture.index_protocol("interface Convertible {}\n");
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
        .intern_proposition(constructor, Box::new([subject]))
        .unwrap();
    let (implementation_generic, implementation_content) = fixture
        .index_generic_function("func Int32Conformance<Tag: Type>() -> Int32 { return 0 }\n");
    let implementation_environment = fixture
        .declarations
        .intern_substitution_environment(
            implementation_generic,
            Box::new([normal_type(fixture.types.int())]),
            Box::new([]),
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
    let (constructor_declaration, _) = fixture.index_protocol("interface Required {}\n");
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
        .intern_proposition(constructor, Box::new([subject]))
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
    let (local_declaration, _) = local.index_protocol("interface LocalProtocol {}\n");
    let local_implementation_content = local
        .index_function("func local_implementation() -> Int32 { return 0 }\n")
        .content();
    let (foreign_declaration, _) = foreign.index_protocol("interface ForeignProtocol {}\n");
    let foreign_implementation_content = foreign
        .index_function("func foreign_implementation() -> Int32 { return 0 }\n")
        .content();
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
        .intern_proposition(local_constructor, Box::new([local_subject]))
        .unwrap();
    let foreign_subject = normal_type(foreign.types.int32());
    let foreign_proposition = foreign
        .intern_proposition(foreign_constructor, Box::new([foreign_subject]))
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
    let local_protocol = local
        .specialized_protocol_declaration(local_constructor, std::slice::from_ref(&local_subject));
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            foreign_constructor,
            local_protocol,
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
        local.intern_proposition(local_constructor, Box::new([foreign_constructor_argument])),
        Err(ProtocolStoreError::ForeignPropositionArgumentConstructor {
            argument_index,
            constructor,
        }) if argument_index == 0 && constructor == foreign_constructor
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let foreign_witness_argument =
        CompileTimeNormalForm::Concrete(foreign.protocols.witness_value(foreign_witness).unwrap());
    assert!(matches!(
        local.intern_proposition(local_constructor, Box::new([foreign_witness_argument])),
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
    let (constructor_declaration, _) = local.index_protocol("interface Checked {}\n");
    let implementation_content = local
        .index_function("func checked_implementation() -> Int32 { return 0 }\n")
        .content();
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
        local.intern_proposition(constructor, Box::new([poisoned])),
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
        local.intern_proposition(constructor, Box::new([unknown_type_argument])),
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
        local.intern_proposition(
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
    let local_protocol =
        local.specialized_protocol_declaration(constructor, std::slice::from_ref(&local_int32));
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &local.declarations,
            unknown_constructor,
            local_protocol,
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
    let local_protocol =
        local.specialized_protocol_declaration(constructor, std::slice::from_ref(&local_int32));
    assert!(matches!(
        local.protocols.intern_proposition(
            &mut local.types,
            &foreign.declarations,
            constructor,
            local_protocol,
            Box::new([local_int32]),
        ),
        Err(ProtocolStoreError::ForeignSemanticProgram)
    ));
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let semantic_database = SemanticDatabase::new();
    let terms = CompileTimeTermStore::new();
    // TypeStore contains a cache-only RefCell for canonical structural types.
    // The constructor panics before mutating that cache, so asserting unwind
    // safety here preserves the ownership-boundary test without claiming that
    // arbitrary semantic mutation may be resumed after a panic.
    //
    let mismatched_normalizer = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        CompileTimeNormalizer::new(
            &local.types,
            &local.declarations,
            &foreign.protocols,
            &semantic_database,
            &terms,
        )
    }));
    assert!(mismatched_normalizer.is_err());
    assert_eq!(local.protocol_counts(), unchanged_counts);

    let (foreign_declaration, _) = foreign.index_protocol("interface ForeignChecked {}\n");
    let foreign_constructor = foreign
        .protocols
        .intern_constructor(&foreign.declarations, foreign_declaration, 1, Box::new([]))
        .unwrap();
    let foreign_subject = normal_type(foreign.types.int32());
    let foreign_proposition = foreign
        .intern_proposition(foreign_constructor, Box::new([foreign_subject]))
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
    let (constructor_declaration, _) = local.index_protocol("interface Nested {}\n");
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
        local.intern_proposition(constructor, Box::new([foreign_value_nested_in_intrinsic])),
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
        local.intern_proposition(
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
    let (constructor_declaration, _) = fixture.index_protocol("interface Marker {}\n");
    let implementation_content = fixture
        .index_function("func marker_implementation() -> Int32 { return 0 }\n")
        .content();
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
        .intern_proposition(constructor, Box::new([subject]))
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

fn index_semantic_module<'syntax>(
    module: &'syntax StandardKernelModule,
) -> crate::SemanticChecker<'syntax> {
    let mut checker = crate::SemanticChecker::new(module.kernel_input(), &[], &[]);
    checker.index_declarations(0, 0, module.declarations());
    checker
}

fn cache_protocol_signature_cycle_recovery(
    checker: &mut crate::SemanticChecker<'_>,
    constructor: ProtocolConstructorID,
) {
    let query = SemanticQuery::ProtocolSignature(constructor);
    assert!(matches!(
        checker.semantic_database.begin(query),
        crate::semantic_database::SemanticQueryEvaluation::Start
    ));
    let recovered = checker.query_protocol_signature(None, constructor);
    checker
        .semantic_database
        .finish(query, SemanticFact::ProtocolSignature(recovered));
}

fn intern_int32_proposition(
    checker: &mut crate::SemanticChecker<'_>,
    interface_index: usize,
) -> ProtocolPropositionID {
    let indexed = checker.indexed_interfaces[interface_index].clone();
    let generic = checker
        .declarations
        .reference_to_content(indexed.generic_content);
    let arguments = Box::new([normal_type(checker.types.int32())]);
    let substitutions = checker
        .declarations
        .intern_substitution_environment(generic, arguments.clone(), Box::new([]))
        .expect("the marker protocol should accept its concrete `This` argument");
    let specialized_protocol = checker
        .declarations
        .select_content_under_substitutions(indexed.protocol_content, substitutions)
        .expect("the marker protocol's inner content should specialize");

    checker
        .protocols
        .intern_proposition(
            &mut checker.types,
            &checker.declarations,
            indexed.constructor,
            specialized_protocol,
            arguments,
        )
        .expect("the fixture should form one canonical marker proposition")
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

fn parse_interface(text: &str) -> InterfaceDeclarationSyntax {
    let module = parse_module(text);
    let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
        panic!("test source should contain exactly one interface");
    };

    interface.as_ref().clone()
}

struct StandardKernelModule {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    module: lace_frontend_test_support::ParsedPlainModule,
}

impl StandardKernelModule {
    fn kernel_input(&self) -> crate::KernelSyntaxInput<'_> {
        crate::KernelSyntaxInput::new(self.kernel.module())
    }
}

impl std::ops::Deref for StandardKernelModule {
    type Target = ModuleSyntax;

    fn deref(&self) -> &Self::Target {
        self.module.module()
    }
}

fn parse_module(text: &str) -> StandardKernelModule {
    let mut sources = SourceManager::new();
    let kernel = lace_frontend_test_support::parse_plain_module(
        &mut sources,
        crate::EMBEDDED_KERNEL_SOURCE_NAME,
        crate::EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the standard kernel should parse before the protocol fixture");
    let module = lace_frontend_test_support::parse_plain_module(
        &mut sources,
        "protocol-contract-test.lace",
        text,
    )
    .expect("the protocol fixture should parse in the kernel source manager");

    StandardKernelModule {
        _sources: sources,
        kernel,
        module,
    }
}
