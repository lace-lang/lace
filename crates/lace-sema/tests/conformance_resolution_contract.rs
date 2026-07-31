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

use std::collections::HashSet;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_frontend_test_support::parse_plain_module;
use lace_source::SourceManager;

use lace_sema::{
    check_module, check_semantic_program, CheckedProgram, CompileTimeNormalForm,
    ConformanceResolution, ConformanceResolutionError, ConformanceTemplate, ConformanceWitnessID,
    DeclContentKind, DeclRef, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    ImplementationKind, ImplementationSignature, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    ProtocolPropositionID, RequirementImplementationProvenance, ScopeID, SemanticFact,
    SemanticProgramInput, SemanticQuery, SpecializedProtocolSignature, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn a_unique_marker_conformance_interns_one_canonical_witness() {
    let mut checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let implementation = only_conformance_implementation(&checked, "Marker");
    let proposition = conformance_proposition(&checked, implementation);

    assert_eq!(checked.protocols().witness_count(), 0);
    let first = unique_witness(resolve_at_module(&mut checked, proposition));
    let second = unique_witness(resolve_at_module(&mut checked, proposition));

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
    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));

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

    assert_eq!(
        resolve_at_module(&mut checked, proposition),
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

    assert_ambiguous(
        resolve(&mut checked, nested_visibility, proposition),
        [module_implementation, nested_implementation],
    );
    assert_eq!(
        checked.protocols().witness_count(),
        0,
        "ambiguity must not commit either candidate"
    );

    let selected = unique_witness(resolve_at_module(&mut checked, proposition));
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

    assert_ambiguous(resolve_at_module(&mut checked, proposition), conformances);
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
    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));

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
    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));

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

    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));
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
fn concrete_compound_applications_match_exact_constructors_and_children() {
    let mut checked = check_with_core(
        "interface Marker {}\n\
         struct Box<T: Type> {}\n\
         struct Twin<T: Type> {}\n\
         implement Marker for Array<1, Int> {}\n\
         implement Marker for Box<Array<1, Int>> {}\n\
         implement Unit {\n\
             implement Marker for Array<2, Int> {}\n\
             implement Marker for Array<1, Int32> {}\n\
             implement Marker for Twin<Array<1, Int>> {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Marker");
    let (visible, hidden): (Vec<_>, Vec<_>) =
        conformances.into_iter().partition(|implementation| {
            containing_scope(&checked, *implementation) == checked.module_scope()
        });
    assert_eq!(visible.len(), 2);
    assert_eq!(hidden.len(), 3);

    for implementation in visible {
        let proposition = conformance_proposition(&checked, implementation);
        let witness = unique_witness(resolve_at_module(&mut checked, proposition));
        assert_eq!(
            checked
                .protocols()
                .witness(witness)
                .unwrap()
                .implementation(),
            implementation,
            "an exact compound proposition should select its declaring provider",
        );
    }
    for implementation in hidden {
        let proposition = conformance_proposition(&checked, implementation);
        assert_eq!(
            resolve_at_module(&mut checked, proposition),
            ConformanceResolution::Unsatisfied,
            "count, child-type, and nominal-constructor identity must remain exact",
        );
    }
}

#[test]
fn a_generic_array_pattern_infers_its_atomic_children() {
    let mut checked = check_with_core(
        "interface Marker {}\n\
         implement<N: Int, T: Type> Marker for Array<N, T> {}\n\
         implement Unit {\n\
             implement Marker for Array<1, Int> {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Marker");
    let generic = *conformances
        .iter()
        .find(|implementation| {
            !implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one compound provider should abstract over N and T");
    let ground = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one hidden provider should state the ground Array proposition");
    let proposition = conformance_proposition(&checked, ground);
    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));
    let witness = checked.protocols().witness(witness_id).unwrap();
    let frame = checked
        .declarations()
        .substitution_environment(witness.substitutions())
        .expect("generic Array selection should intern its inferred frame");

    assert_eq!(frame.generic(), Some(generic));
    let [CompileTimeNormalForm::Concrete(count), element] = frame.arguments() else {
        panic!("the Array provider should infer N and T in declaration order")
    };
    assert_eq!(
        count.as_signed_integer(),
        Some((checked.types().int().type_id(), 64, 1)),
        "the Array provider's N should infer the exact canonical count",
    );
    assert_eq!(
        checked.types().project_type_normal_form(element),
        Some(checked.types().int()),
        "the Array provider's T should infer the exact canonical Int type",
    );
}

#[test]
fn a_generic_nominal_pattern_infers_a_compound_local() {
    let mut checked = check_with_core(
        "interface Marker {}\n\
         struct Box<T: Type> {}\n\
         implement<T: Type> Marker for Box<T> {}\n\
         implement Unit {\n\
             implement Marker for Box<Array<1, Int>> {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Marker");
    let generic = *conformances
        .iter()
        .find(|implementation| {
            !implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one nominal provider should abstract over T");
    let ground = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one hidden provider should state the nested ground proposition");
    let proposition = conformance_proposition(&checked, ground);
    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));
    let witness = checked.protocols().witness(witness_id).unwrap();
    let frame = checked
        .declarations()
        .substitution_environment(witness.substitutions())
        .expect("generic Box selection should intern its inferred frame");

    assert_eq!(frame.generic(), Some(generic));
    let [compound] = frame.arguments() else {
        panic!("the Box provider should infer one compound T")
    };
    let inferred = checked
        .types()
        .project_type_normal_form(compound)
        .expect("Box's T should infer the canonical nested Array type");
    let array = checked
        .types()
        .array_type_data(inferred)
        .expect("the inferred compound local should remain an Array application");
    let CompileTimeNormalForm::Concrete(count) = array.count() else {
        panic!("the nested Array count should remain a concrete Int value")
    };
    assert_eq!(
        count.as_signed_integer(),
        Some((checked.types().int().type_id(), 64, 1)),
    );
    assert_eq!(array.element(), checked.types().int());
}

#[test]
fn a_repeated_generic_local_rejects_different_compound_bindings() {
    let mut checked = check_with_core(
        "interface Paired<T: Type> {}\n\
         struct Box<T: Type> {}\n\
         implement<T: Type> Paired<T> for T {}\n\
         implement Unit {\n\
             implement Paired<Array<1, Int>> for Box<Int> {}\n\
         }\n",
    );
    let conformances = conformance_implementations(&checked, "Paired");
    let generic = *conformances
        .iter()
        .find(|implementation| {
            !implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one module provider should repeat its generic T");
    let ground = *conformances
        .iter()
        .find(|implementation| {
            implementation_signature(&checked, **implementation)
                .parameters()
                .is_empty()
        })
        .expect("one hidden provider should state the unequal compound bindings");
    assert_eq!(containing_scope(&checked, generic), checked.module_scope());
    assert_ne!(containing_scope(&checked, ground), checked.module_scope());
    let proposition = conformance_proposition(&checked, ground);

    assert_eq!(
        resolve_at_module(&mut checked, proposition),
        ConformanceResolution::Unsatisfied,
        "one generic local cannot bind to both Box<Int> and Array<1, Int>",
    );
}

#[test]
fn overlapping_compound_providers_are_ambiguous_and_inert_in_both_orders() {
    let declarations = [
        "implement<T: Type> Marker for Array<1, T> {}\n",
        "implement Marker for Array<1, Int> {}\n",
    ];

    for source in [
        format!(
            "interface Marker {{}}\n{}{}",
            declarations[0], declarations[1]
        ),
        format!(
            "interface Marker {{}}\n{}{}",
            declarations[1], declarations[0]
        ),
    ] {
        let mut checked = check_with_core(&source);
        let conformances = conformance_implementations(&checked, "Marker");
        let concrete = *conformances
            .iter()
            .find(|implementation| {
                implementation_signature(&checked, **implementation)
                    .parameters()
                    .is_empty()
            })
            .expect("one compound provider should state the concrete proposition");
        let proposition = conformance_proposition(&checked, concrete);
        let before = (
            checked.declarations().substitution_environment_count(),
            checked.protocols().proposition_count(),
            checked.protocols().witness_count(),
        );

        assert_ambiguous(resolve_at_module(&mut checked, proposition), conformances);
        assert_eq!(
            (
                checked.declarations().substitution_environment_count(),
                checked.protocols().proposition_count(),
                checked.protocols().witness_count(),
            ),
            before,
            "ambiguous compound probes must publish no substitutions, propositions, or witnesses",
        );
    }
}

#[test]
fn an_unconstrained_generic_candidate_is_rejected_without_affecting_selection() {
    let mut alone = check(
        "interface Marker {}\n\
         implement<T: Type> Marker for Int32 {}\n",
    );
    let unconstrained = only_conformance_implementation(&alone, "Marker");
    let proposition = conformance_proposition(&alone, unconstrained);
    assert_eq!(
        resolve_at_module(&mut alone, proposition),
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
    let selected = unique_witness(resolve_at_module(&mut mixed, proposition));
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
    let witness_id = unique_witness(resolve_at_module(&mut checked, proposition));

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

    assert_eq!(first.provider_visibility_context(foreign_scope), None);
    let witnesses_before = first.protocols().witness_count();
    let substitutions_before = first.declarations().substitution_environment_count();
    assert_eq!(
        first.resolve_conformance(foreign_visibility, first_proposition),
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
        first.resolve_conformance(visibility, second_proposition),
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

    assert_ambiguous(resolve_at_module(&mut checked, proposition), conformances);
    assert_eq!(checked.protocols().witness_count(), 0);
}

fn resolve(
    checked: &mut CheckedProgram,
    scope: ScopeID,
    proposition: ProtocolPropositionID,
) -> ConformanceResolution {
    let visibility = checked
        .provider_visibility_context(scope)
        .expect("the requested conformance scope belongs to the checked program");
    checked
        .resolve_conformance(visibility, proposition)
        .expect("the public resolver should compute a language-level answer")
}

fn resolve_at_module(
    checked: &mut CheckedProgram,
    proposition: ProtocolPropositionID,
) -> ConformanceResolution {
    let scope = checked.module_scope();
    resolve(checked, scope, proposition)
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
    let anchor = unique_declaration_named(checked, anchor_name);
    let source_environment = anchor.substitutions();
    let constructor = checked
        .protocols()
        .constructor_for_declaration(anchor)
        .expect("the requested interface should retain its exact constructor");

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
            let signature = implementation_signature(checked, declaration);
            (signature.kind() == ImplementationKind::Conformance
                && signature.proposition().is_some_and(|proposition| {
                    checked
                        .protocols()
                        .proposition(proposition)
                        .is_some_and(|proposition| proposition.constructor() == constructor)
                }))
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

fn check_with_core(text: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    // The complete Core component contains ordinary bodies and therefore uses
    // the same standard-prelude context here as it does in the driver.
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let primary = parse_plain_module(&mut sources, file!(), text)
        .expect("the compound conformance source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("the compound conformance fixture should check parametrically")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
