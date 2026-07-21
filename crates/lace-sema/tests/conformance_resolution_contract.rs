//! Public contracts for use-site selection of unnamed conformance witnesses.
//!
//! A checked conformance declaration contributes a reusable template, not a
//! witness. These tests ask a checked program to resolve a concrete protocol
//! proposition from an explicit lexical visibility context. They observe only
//! durable semantic evidence: the three-way resolution result, canonical
//! witness identities, selected declarations, substitution frames, and exact
//! requirement maps.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use std::collections::HashSet;

use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, CompileTimeTermStore,
    ConformanceResolution, ConformanceResolutionError, ConformanceTemplate, ConformanceWitnessID,
    DeclContentKind, DeclRef, ImplementationKind, ImplementationSignature, NameLookup,
    ProtocolPropositionID, RequirementImplementationProvenance, ScopeID, SemanticFact,
    SemanticQuery, SpecializedProtocolSignature,
};

#[test]
fn a_unique_marker_conformance_interns_one_canonical_witness() {
    let mut checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let implementation = only_conformance_implementation(&checked, "Marker");
    let proposition = conformance_proposition(&checked, implementation);
    let terms = CompileTimeTermStore::new();

    assert_eq!(checked.protocols().witness_count(), 0);
    let first = unique_witness(resolve_at_module(&mut checked, &terms, proposition));
    let second = unique_witness(resolve_at_module(&mut checked, &terms, proposition));

    assert_eq!(
        first, second,
        "repeated selection must reuse witness identity"
    );
    assert_eq!(checked.protocols().witness_count(), 1);
    let witness = checked
        .protocols()
        .witness(first)
        .expect("the selected witness should resolve in its program");
    assert_eq!(witness.proposition(), proposition);
    assert_eq!(witness.implementation(), implementation);
    assert!(witness.requirement_implementations().is_empty());
    assert!(checked
        .declarations()
        .substitution_environment(witness.substitutions())
        .expect("the ordinary implementation should retain its source environment")
        .is_empty());
}

#[test]
fn a_non_marker_witness_records_the_exact_requirement_map_and_direct_provenance() {
    let mut checked = check(
        "interface Identity { func identity(this) -> This }\n\
         implement Identity for Int32 {\n\
             func identity(this) -> Int32 { return this }\n\
         }\n",
    );
    let implementation = only_conformance_implementation(&checked, "Identity");
    let proposition = conformance_proposition(&checked, implementation);
    let implementation_scope = implementation_member_scope(&checked, implementation);
    let template = conformance_template(&checked, implementation);
    let [template_mapping] = template.requirement_implementations() else {
        panic!("Identity's template should retain one requirement mapping");
    };
    let template_mapping = *template_mapping;
    assert_eq!(
        template_mapping.provenance(),
        RequirementImplementationProvenance::DirectMember
    );
    let terms = CompileTimeTermStore::new();
    let witness_id = unique_witness(resolve_at_module(&mut checked, &terms, proposition));

    let witness = checked.protocols().witness(witness_id).unwrap();
    let [mapping] = witness.requirement_implementations() else {
        panic!("Identity should retain one exact requirement mapping");
    };
    let [requirement] = specialized_protocol(&checked, proposition).requirements() else {
        panic!("Identity should specialize one requirement");
    };
    assert_eq!(mapping.requirement(), template_mapping.requirement());
    assert_eq!(mapping.implementation(), template_mapping.implementation());
    assert_eq!(
        mapping.requirement(),
        requirement.contract().exposed_declaration()
    );
    assert_eq!(
        checked
            .declarations()
            .binding_for_reference(mapping.implementation())
            .expect("the satisfying declaration should remain indexed")
            .containing_scope(),
        implementation_scope,
        "the witness should preserve direct-member selection rather than repeat lookup"
    );
}

#[test]
fn a_nested_candidate_is_absent_from_module_visibility() {
    let mut checked = check(
        "interface Marker {}\n\
         implement Int32 {\n\
             implement Marker for Int32 {}\n\
         }\n",
    );
    let implementation = only_conformance_implementation(&checked, "Marker");
    let proposition = conformance_proposition(&checked, implementation);
    let terms = CompileTimeTermStore::new();

    assert_eq!(
        resolve_at_module(&mut checked, &terms, proposition),
        ConformanceResolution::Unsatisfied
    );
    assert_eq!(checked.protocols().witness_count(), 0);
}

#[test]
fn within_owner_nested_overlays_accumulate_without_scope_distance_ranking() {
    let mut checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         implement Int32 {\n\
             implement Marker for Int32 {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Marker");
    let module_implementations = conformances
        .iter()
        .copied()
        .filter(|implementation| {
            containing_scope(&checked, *implementation) == checked.module_scope()
        })
        .collect::<Vec<_>>();
    let [module_implementation] = module_implementations.as_slice() else {
        panic!("one conformance should be declared at module scope");
    };
    let module_implementation = *module_implementation;
    let nested_implementations = conformances
        .iter()
        .copied()
        .filter(|implementation| {
            containing_scope(&checked, *implementation) != checked.module_scope()
        })
        .collect::<Vec<_>>();
    let [nested_implementation] = nested_implementations.as_slice() else {
        panic!("one conformance should be nested under the plain implementation");
    };
    let nested_implementation = *nested_implementation;
    let proposition = conformance_proposition(&checked, module_implementation);
    let nested_visibility = containing_scope(&checked, nested_implementation);
    let terms = CompileTimeTermStore::new();

    assert_ambiguous(
        resolve(&mut checked, &terms, nested_visibility, proposition),
        [module_implementation, nested_implementation],
    );
    assert_eq!(
        checked.protocols().witness_count(),
        0,
        "ambiguity must not commit either candidate"
    );

    let selected = unique_witness(resolve_at_module(&mut checked, &terms, proposition));
    assert_eq!(
        checked
            .protocols()
            .witness(selected)
            .unwrap()
            .implementation(),
        module_implementation
    );
}

#[test]
fn concrete_overlap_is_ambiguous_in_both_declaration_orders() {
    assert_concrete_overlap(
        "interface Value { func value(this) -> Int32 }\n\
         implement Value for Int32 { func value(this) -> Int32 { return 1 } }\n\
         implement Value for Int32 { func value(this) -> Int32 { return 2 } }\n",
    );
    assert_concrete_overlap(
        "interface Value { func value(this) -> Int32 }\n\
         implement Value for Int32 { func value(this) -> Int32 { return 2 } }\n\
         implement Value for Int32 { func value(this) -> Int32 { return 1 } }\n",
    );
}

#[test]
fn a_concrete_template_and_generic_catch_all_are_ambiguous() {
    let mut checked = check(
        "interface Marker {}\n\
         implement<T: Type> Marker for T {}\n\
         implement Marker for Int32 {}\n",
    );
    let conformances = conformance_implementations(&checked, "Marker");
    let concrete = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one implementation should state the concrete proposition");
    let proposition = conformance_proposition(&checked, concrete);
    let terms = CompileTimeTermStore::new();

    assert_ambiguous(
        resolve_at_module(&mut checked, &terms, proposition),
        conformances,
    );
    assert_eq!(checked.protocols().witness_count(), 0);
}

#[test]
fn a_generic_type_template_specializes_its_implementation_and_requirement_map() {
    let mut checked = check(
        "interface Identity { func identity(this) -> This }\n\
         implement<T: Type> Identity for T {\n\
             func identity(this) -> T { return this }\n\
         }\n\
         implement Int32 {\n\
             implement Identity for Int32 {\n\
                 func identity(this) -> Int32 { return this }\n\
             }\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Identity");
    let generic = *conformances
        .iter()
        .find(|implementation| {
            !implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one module candidate should be the generic template");
    let concrete = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("the nested candidate should provide a concrete proposition identity");
    assert_eq!(containing_scope(&checked, generic), checked.module_scope());
    assert_ne!(containing_scope(&checked, concrete), checked.module_scope());
    let proposition = conformance_proposition(&checked, concrete);
    let template = conformance_template(&checked, generic);
    let [template_mapping] = template.requirement_implementations() else {
        panic!("the generic Identity template should retain one mapping");
    };
    let template_mapping = *template_mapping;
    assert_eq!(
        template_mapping.provenance(),
        RequirementImplementationProvenance::DirectMember
    );
    let terms = CompileTimeTermStore::new();
    let witness_id = unique_witness(resolve_at_module(&mut checked, &terms, proposition));

    let witness = checked.protocols().witness(witness_id).unwrap();
    let generic_header = implementation_signature(&checked, generic);
    assert_eq!(
        witness.implementation().content(),
        generic_header.implementation().content()
    );
    let frame = checked
        .declarations()
        .substitution_environment(witness.substitutions())
        .expect("selection should intern the inferred generic frame");
    assert_eq!(frame.generic(), Some(generic));
    assert_eq!(
        frame.arguments(),
        &checked
            .protocols()
            .proposition(proposition)
            .unwrap()
            .arguments()[..1],
        "the implementation's T should specialize to the proposition's This argument"
    );

    let [mapping] = witness.requirement_implementations() else {
        panic!("Identity should retain one specialized requirement map entry");
    };
    let [requirement] = specialized_protocol(&checked, proposition).requirements() else {
        panic!("Identity should specialize one requirement");
    };
    assert_eq!(
        mapping.requirement(),
        requirement.contract().exposed_declaration()
    );
    assert_eq!(
        mapping.implementation().content(),
        template_mapping.implementation().content(),
        "specialization should preserve the exact satisfying declaration content"
    );
    assert_eq!(
        mapping.implementation().substitutions(),
        witness.substitutions()
    );
    assert_eq!(
        checked
            .declarations()
            .binding_for_reference(mapping.implementation())
            .unwrap()
            .containing_scope(),
        implementation_member_scope(&checked, generic)
    );
}

#[test]
fn a_generic_value_template_infers_an_int32_interface_argument() {
    let mut checked = check(
        "interface Tagged<N: Int32> {}\n\
         implement<N: Int32> Tagged<N> for Int32 {}\n\
         implement Int32 {\n\
             implement Tagged<4> for Int32 {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Tagged");
    let generic = *conformances
        .iter()
        .find(|implementation| {
            !implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one candidate should abstract over N");
    let concrete = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one hidden candidate should form Tagged<4> for Int32");
    let proposition = conformance_proposition(&checked, concrete);
    let proposition_arguments = checked
        .protocols()
        .proposition(proposition)
        .unwrap()
        .arguments()
        .to_vec();
    let terms = CompileTimeTermStore::new();
    let witness_id = unique_witness(resolve_at_module(&mut checked, &terms, proposition));

    let witness = checked.protocols().witness(witness_id).unwrap();
    let frame = checked
        .declarations()
        .substitution_environment(witness.substitutions())
        .expect("selection should intern N's inferred frame");
    assert_eq!(frame.generic(), Some(generic));
    assert_eq!(frame.arguments(), &proposition_arguments[1..]);
    let [CompileTimeNormalForm::Concrete(value)] = frame.arguments() else {
        panic!("N should specialize to one concrete Int32 value");
    };
    assert_eq!(
        value.as_signed_integer(),
        Some((checked.types().int32().type_id(), 32, 4))
    );
}

#[test]
fn a_dependent_value_parameter_uses_the_inferred_type_parameter() {
    let mut checked = check(
        "interface Tagged<T: Type, N: T> {}\n\
         implement<T: Type, N: T> Tagged<T, N> for Unit {}\n\
         implement Unit {\n\
             implement Tagged<Int32, 4> for Unit {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Tagged");
    let generic = *conformances
        .iter()
        .find(|implementation| {
            !implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one module candidate should abstract over T and N");
    let concrete = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one hidden candidate should form the requested ground proposition");
    let proposition = conformance_proposition(&checked, concrete);
    let proposition_arguments = checked
        .protocols()
        .proposition(proposition)
        .expect("the ground proposition should remain interned")
        .arguments()
        .to_vec();
    let terms = CompileTimeTermStore::new();

    let witness_id = unique_witness(resolve_at_module(&mut checked, &terms, proposition));
    let witness = checked.protocols().witness(witness_id).unwrap();
    let frame = checked
        .declarations()
        .substitution_environment(witness.substitutions())
        .expect("selection should intern the dependent inferred frame");

    assert_eq!(frame.generic(), Some(generic));
    assert_eq!(
        frame.arguments(),
        &proposition_arguments[1..],
        "T must solve to Int32 before N's declared type is projected, allowing N to solve to 4",
    );
}

#[test]
fn an_unconstrained_generic_candidate_is_rejected_without_affecting_selection() {
    let mut alone = check(
        "interface Marker {}\n\
         implement<T: Type> Marker for Int32 {}\n",
    );
    let unconstrained = only_conformance_implementation(&alone, "Marker");
    let proposition = conformance_proposition(&alone, unconstrained);
    let terms = CompileTimeTermStore::new();
    assert_eq!(
        resolve_at_module(&mut alone, &terms, proposition),
        ConformanceResolution::Unsatisfied
    );
    assert_eq!(alone.protocols().witness_count(), 0);

    let mut mixed = check(
        "interface Marker {}\n\
         implement<T: Type> Marker for Int32 {}\n\
         implement Marker for Int32 {}\n",
    );
    let conformances = conformance_implementations(&mixed, "Marker");
    let concrete = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&mixed, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one candidate should need no inference");
    let proposition = conformance_proposition(&mixed, concrete);
    let selected = unique_witness(resolve_at_module(&mut mixed, &terms, proposition));
    assert_eq!(mixed.protocols().witness_count(), 1);
    assert_eq!(
        mixed
            .protocols()
            .witness(selected)
            .unwrap()
            .implementation(),
        concrete,
        "the rejected generic candidate must neither win nor poison its sibling"
    );
}

#[test]
fn plain_implementations_never_enter_conformance_selection() {
    let mut checked = check(
        "interface Marker {}\n\
         implement Int32 {}\n\
         implement Marker for Int32 {}\n",
    );
    let conformance = only_conformance_implementation(&checked, "Marker");
    let proposition = conformance_proposition(&checked, conformance);
    let terms = CompileTimeTermStore::new();
    let witness_id = unique_witness(resolve_at_module(&mut checked, &terms, proposition));

    assert_eq!(checked.declarations().implementation_bindings().len(), 2);
    assert_eq!(
        checked
            .protocols()
            .witness(witness_id)
            .unwrap()
            .implementation(),
        conformance
    );
}

#[test]
fn visibility_contexts_cannot_cross_programs_and_foreign_propositions_are_rejected() {
    let mut first = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let second = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let first_implementation = only_conformance_implementation(&first, "Marker");
    let first_proposition = conformance_proposition(&first, first_implementation);
    let second_implementation = only_conformance_implementation(&second, "Marker");
    let second_proposition = conformance_proposition(&second, second_implementation);
    let foreign_scope = second.module_scope();
    let foreign_visibility = second
        .provider_visibility_context(foreign_scope)
        .expect("the second program owns its module visibility context");
    let terms = CompileTimeTermStore::new();

    assert_eq!(first.provider_visibility_context(foreign_scope), None);
    let witnesses_before = first.protocols().witness_count();
    let substitutions_before = first.declarations().substitution_environment_count();
    assert_eq!(
        first.resolve_conformance(&terms, foreign_visibility, first_proposition),
        Err(ConformanceResolutionError::UnknownVisibilityScope {
            scope: foreign_scope,
        })
    );
    assert_eq!(first.protocols().witness_count(), witnesses_before);
    assert_eq!(
        first.declarations().substitution_environment_count(),
        substitutions_before,
    );

    let first_scope = first.module_scope();
    let visibility = first
        .provider_visibility_context(first_scope)
        .expect("the first program owns its module scope");
    assert_eq!(
        first.resolve_conformance(&terms, visibility, second_proposition),
        Err(ConformanceResolutionError::UnknownProtocolProposition {
            proposition: second_proposition,
        })
    );
    assert_eq!(first.protocols().witness_count(), witnesses_before);
    assert_eq!(
        first.declarations().substitution_environment_count(),
        substitutions_before,
    );
}

fn assert_concrete_overlap(text: &str) {
    let mut checked = check(text);
    let conformances = conformance_implementations(&checked, "Value");
    assert_eq!(conformances.len(), 2);
    let proposition = conformance_proposition(&checked, conformances[0]);
    assert_eq!(
        conformance_proposition(&checked, conformances[1]),
        proposition,
        "both declarations should prove the same canonical proposition"
    );
    let terms = CompileTimeTermStore::new();

    assert_ambiguous(
        resolve_at_module(&mut checked, &terms, proposition),
        conformances,
    );
    assert_eq!(checked.protocols().witness_count(), 0);
}

fn resolve(
    checked: &mut CheckedProgram,
    terms: &CompileTimeTermStore,
    scope: ScopeID,
    proposition: ProtocolPropositionID,
) -> ConformanceResolution {
    let visibility = checked
        .provider_visibility_context(scope)
        .expect("the requested conformance scope belongs to the checked program");
    checked
        .resolve_conformance(terms, visibility, proposition)
        .expect("the public resolver should compute a language-level answer")
}

fn resolve_at_module(
    checked: &mut CheckedProgram,
    terms: &CompileTimeTermStore,
    proposition: ProtocolPropositionID,
) -> ConformanceResolution {
    let scope = checked.module_scope();
    resolve(checked, terms, scope, proposition)
}

fn unique_witness(resolution: ConformanceResolution) -> ConformanceWitnessID {
    let ConformanceResolution::Unique(witness) = resolution else {
        panic!("expected one unique conformance witness, got {resolution:?}");
    };
    witness
}

fn assert_ambiguous(
    resolution: ConformanceResolution,
    expected: impl IntoIterator<Item = DeclRef>,
) {
    let ConformanceResolution::Ambiguous { implementations } = resolution else {
        panic!("expected ambiguous conformance evidence, got {resolution:?}");
    };
    let actual = implementations.iter().copied().collect::<HashSet<_>>();
    let expected = expected.into_iter().collect::<HashSet<_>>();

    assert_eq!(
        implementations.len(),
        actual.len(),
        "candidates must not repeat"
    );
    assert_eq!(
        actual, expected,
        "ambiguity should retain every viable declaration"
    );
}

fn only_conformance_implementation(checked: &CheckedProgram, anchor_name: &str) -> DeclRef {
    let implementations = conformance_implementations(checked, anchor_name);
    let [implementation] = implementations.as_slice() else {
        panic!("the fixture should contain exactly one conformance implementation");
    };
    *implementation
}

fn conformance_implementations(checked: &CheckedProgram, anchor_name: &str) -> Vec<DeclRef> {
    let source_environment = unique_declaration_named(checked, anchor_name).substitutions();

    checked
        .declarations()
        .implementation_bindings()
        .iter()
        .filter_map(|binding_id| {
            let binding = checked.declarations().binding(*binding_id).unwrap();
            let declaration = checked
                .declarations()
                .select_content_under_substitutions(binding.outermost_content(), source_environment)
                .unwrap();
            (implementation_signature(checked, declaration).kind()
                == ImplementationKind::Conformance)
                .then_some(declaration)
        })
        .collect()
}

fn conformance_proposition(
    checked: &CheckedProgram,
    implementation: DeclRef,
) -> ProtocolPropositionID {
    implementation_signature(checked, implementation)
        .proposition()
        .expect("a checked conformance header should retain its proposition")
}

fn implementation_signature(
    checked: &CheckedProgram,
    implementation: DeclRef,
) -> &ImplementationSignature {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ImplementationSignature(implementation))
        .expect("every implementation header should be checked as a semantic root");
    let SemanticFact::ImplementationSignature(signature) = record.fact() else {
        panic!("an implementation-signature query should retain its matching fact");
    };
    signature
}

fn conformance_template(checked: &CheckedProgram, implementation: DeclRef) -> &ConformanceTemplate {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ConformanceTemplate(implementation))
        .expect("every conformance should be checked as a semantic root");
    let SemanticFact::ConformanceTemplate(Some(template)) = record.fact() else {
        panic!("a valid conformance should retain its complete template");
    };
    template
}

fn specialized_protocol(
    checked: &CheckedProgram,
    proposition: ProtocolPropositionID,
) -> &SpecializedProtocolSignature {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("a conformance header should demand its specialized protocol");
    let SemanticFact::SpecializedProtocolSignature(signature) = record.fact() else {
        panic!("a specialized-protocol query should retain its matching fact");
    };
    signature
}

fn containing_scope(checked: &CheckedProgram, declaration: DeclRef) -> ScopeID {
    checked
        .declarations()
        .binding_for_reference(declaration)
        .expect("the declaration should retain its logical binding")
        .containing_scope()
}

fn implementation_member_scope(checked: &CheckedProgram, declaration: DeclRef) -> ScopeID {
    let implementation = implementation_signature(checked, declaration).implementation();
    let content = checked
        .declarations()
        .content(implementation.content())
        .expect("the checked implementation content should remain indexed");
    let DeclContentKind::Implementation(implementation) = content.kind() else {
        panic!("the implementation signature should select implementation content");
    };
    implementation.member_scope()
}

fn unique_declaration_named(checked: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = checked.declarations().lookup(checked.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one module declaration");
    };
    candidate.declaration()
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the conformance fixture should check parametrically")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
