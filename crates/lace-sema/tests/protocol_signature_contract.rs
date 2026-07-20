//! Public contracts for checked protocol signatures and conformance templates.
//!
//! An interface is checked once as a rigid protocol template. Each conformance
//! implementation then supplies a subject and any written interface arguments,
//! producing a specialized protocol signature whose requirements can be
//! matched against ordinary callable declarations. These tests exercise that
//! behavior through checked-program facts rather than through index-only
//! implementation details.
//!

use std::ops::Range;

use lace_diagnostics::{Diagnostic, Label};
use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, ConformanceTemplate, DeclContentKind, DeclRef,
    ImplementationSignature, NameLookup, ProtocolConstructorID, ProtocolPropositionID,
    ProtocolSignature, SemanticError, SemanticFact, SemanticQuery, SpecializedProtocolSignature,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn marker_interface_builds_empty_protocol_and_conformance_facts() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n",
    );
    let interface = unique_declaration_named(&checked, "Marker");
    let constructor = constructor_for_interface(&checked, interface);
    let implementation = only_implementation_declaration(&checked, interface);
    let protocol = protocol_signature(&checked, constructor);
    let implementation_header = implementation_signature(&checked, implementation);
    let proposition = implementation_header
        .proposition()
        .expect("a conformance implementation should form one proposition");
    let specialized = specialized_protocol_signature(&checked, proposition);
    let template = conformance_template(&checked, implementation);

    assert_eq!(protocol.constructor(), constructor);
    assert_eq!(protocol.declaration(), interface);
    assert_eq!(
        protocol.parameters().len(),
        1,
        "the sole parameter is `This`"
    );
    assert!(protocol.requirements().is_empty());

    assert_eq!(implementation_header.declaration(), implementation);
    assert!(implementation_header.parameters().is_empty());
    assert_eq!(implementation_header.target_type(), checked.types().int32());
    assert_eq!(specialized.proposition(), proposition);
    assert_eq!(
        specialized.declaration(),
        checked
            .protocols()
            .proposition(proposition)
            .expect("the implementation header should retain its proposition")
            .declaration()
    );
    assert_ne!(
        specialized.declaration().substitutions(),
        interface.substitutions(),
        "supplying `This` must produce a specialized protocol declaration"
    );
    assert!(specialized.requirements().is_empty());

    assert_eq!(template.declaration(), implementation);
    assert_eq!(template.proposition(), proposition);
    assert!(template.requirement_implementations().is_empty());
    assert_eq!(checked.protocols().proposition_count(), 1);
    assert_eq!(
        checked.protocols().witness_count(),
        0,
        "a checked template is not a selected conformance witness"
    );
}

#[test]
fn exact_direct_member_maps_the_specialized_requirement_and_checks_elided_this() {
    let checked = check(
        "interface Unary {\n\
             func apply(this, value: Int32) -> Int32\n\
         }\n\
         implement Unary for Int32 {\n\
             func apply(this, value: Int32) -> Int32 { return value }\n\
         }\n",
    );
    let interface = unique_declaration_named(&checked, "Unary");
    let implementation = only_implementation_declaration(&checked, interface);
    let implementation_header = implementation_signature(&checked, implementation);
    let proposition = implementation_header.proposition().unwrap();
    let specialized = specialized_protocol_signature(&checked, proposition);
    let template = conformance_template(&checked, implementation);
    let [requirement] = specialized.requirements() else {
        panic!("Unary should have one specialized requirement");
    };
    let [mapping] = template.requirement_implementations() else {
        panic!("Unary should have one requirement implementation");
    };

    assert_eq!(requirement.ordinal(), 0);
    assert_eq!(
        mapping.requirement(),
        requirement.contract().exposed_declaration()
    );
    assert_eq!(
        checked_parameter_types(requirement.contract().signature()),
        [checked.types().int32(), checked.types().int32()]
    );
    assert_eq!(
        requirement.contract().signature().return_type(),
        checked.types().int32()
    );

    let member_scope = implementation_member_scope(&checked, implementation_header);
    let selected_binding = checked
        .declarations()
        .binding_for_reference(mapping.implementation())
        .expect("the selected direct member should retain its binding");
    assert_eq!(selected_binding.containing_scope(), member_scope);

    let body_record = checked
        .semantic_database()
        .record(SemanticQuery::CheckedFunction(
            mapping.implementation().content(),
        ))
        .expect("every implementation member body is checked once");
    let SemanticFact::CheckedFunction(Some(body)) = body_record.fact() else {
        panic!("the valid direct member should retain checked function HIR");
    };
    assert_eq!(body.parameters()[0].checked_type(), checked.types().int32());
}

#[test]
fn missing_requirement_is_anchored_at_the_implementation_and_requirement() {
    let text = "interface Unary {\n\
                    func apply(this, value: Int32) -> Int32\n\
                }\n\
                implement Unary for Int32 {}\n";
    let error = check_error(text);
    let diagnostic = diagnostic_for_requirement(&error, "apply", "missing");
    let label_ranges = diagnostic_label_ranges(diagnostic);

    assert!(labels_cover(
        &label_ranges,
        &occurrence_range(text, "implement", 0)
    ));
    assert!(labels_cover(
        &label_ranges,
        &occurrence_range(text, "apply", 0)
    ));
    assert_eq!(
        label_ranges
            .iter()
            .filter(|range| range_covers(range, &occurrence_range(text, "apply", 0)))
            .count(),
        1,
        "absence must not fabricate a candidate label"
    );
}

#[test]
fn mismatched_direct_member_reports_requirement_and_candidate_spans() {
    let text = "interface Unary {\n\
                    func apply(this, value: Int32) -> Int32\n\
                }\n\
                implement Unary for Int32 {\n\
                    func apply(this) -> Int32 { return this }\n\
                }\n";
    let error = check_error(text);
    let diagnostic = diagnostic_for_requirement(&error, "apply", "match");
    let label_ranges = diagnostic_label_ranges(diagnostic);

    assert!(labels_cover(
        &label_ranges,
        &occurrence_range(text, "apply", 0)
    ));
    assert!(labels_cover(
        &label_ranges,
        &occurrence_range(text, "apply", 1)
    ));
}

#[test]
fn direct_exact_match_precedes_an_equally_exact_visible_fallback_in_both_orders() {
    let before = check(
        "func apply(this: Int32, value: Int32) -> Int32 { return value }\n\
         interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         implement Unary for Int32 {\n\
             func apply(this, value: Int32) -> Int32 { return this }\n\
         }\n",
    );
    let after = check(
        "implement Unary for Int32 {\n\
             func apply(this, value: Int32) -> Int32 { return this }\n\
         }\n\
         interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         func apply(this: Int32, value: Int32) -> Int32 { return value }\n",
    );

    assert_selected_scope(&before, "Unary", SelectedScope::Direct);
    assert_selected_scope(&after, "Unary", SelectedScope::Direct);
}

#[test]
fn duplicate_exact_direct_members_are_rejected_before_requirement_selection() {
    for text in [
        "interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         implement Unary for Int32 {\n\
             func apply(this, value: Int32) -> Int32 { return value }\n\
             func apply(receiver: Int32, argument: Int32) -> Int32 { return argument }\n\
         }\n",
        "implement Unary for Int32 {\n\
             func apply(receiver: Int32, argument: Int32) -> Int32 { return argument }\n\
             func apply(this, value: Int32) -> Int32 { return value }\n\
         }\n\
         interface Unary { func apply(this, value: Int32) -> Int32 }\n",
    ] {
        let error = check_error(text);
        assert_only_diagnostic_messages(&error, &["duplicate declaration `apply`"]);
        assert_no_requirement_selection_diagnostic(&error);
    }
}

#[test]
fn unique_exact_direct_member_ignores_an_inexact_overload() {
    let checked = check(
        "interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         implement Unary for Int32 {\n\
             func apply(this) -> Int32 { return this }\n\
             func apply(this, value: Int32) -> Int32 { return value }\n\
         }\n",
    );

    assert_selected_scope(&checked, "Unary", SelectedScope::Direct);
}

#[test]
fn inexact_direct_member_does_not_hide_one_exact_visible_fallback() {
    let checked = check(
        "func apply(this: Int32, value: Int32) -> Int32 { return value }\n\
         interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         implement Unary for Int32 {\n\
             func apply(this) -> Int32 { return this }\n\
         }\n",
    );

    assert_selected_scope(&checked, "Unary", SelectedScope::Module);
}

#[test]
fn unique_exact_visible_fallback_ignores_inexact_overloads_and_source_order() {
    let exact_first = check(
        "func apply(this: Int32, value: Int32) -> Int32 { return value }\n\
         func apply(this: Int32) -> Int32 { return this }\n\
         interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         implement Unary for Int32 {}\n",
    );
    let exact_last = check(
        "implement Unary for Int32 {}\n\
         interface Unary { func apply(this, value: Int32) -> Int32 }\n\
         func apply(this: Int32) -> Int32 { return this }\n\
         func apply(this: Int32, value: Int32) -> Int32 { return value }\n",
    );

    for checked in [&exact_first, &exact_last] {
        let selected = selected_requirement_implementation(checked, "Unary");
        let signature_record = checked
            .semantic_database()
            .record(SemanticQuery::CallableSignature(selected))
            .expect("fallback matching should demand the selected signature");
        let SemanticFact::CallableSignature(signature) = signature_record.fact() else {
            panic!("the selected fallback should be an ordinary callable");
        };
        assert_eq!(signature.parameters().len(), 2);
        assert_selected_scope(checked, "Unary", SelectedScope::Module);
    }
}

#[test]
fn duplicate_exact_visible_fallbacks_do_not_cascade_into_requirement_selection() {
    let first = "func apply(this: Int32, value: Int32) -> Int32 { return value }\n\
                 func apply(receiver: Int32, argument: Int32) -> Int32 { return receiver }\n\
                 interface Unary { func apply(this, value: Int32) -> Int32 }\n\
                 implement Unary for Int32 {}\n";
    let second = "implement Unary for Int32 {}\n\
                  interface Unary { func apply(this, value: Int32) -> Int32 }\n\
                  func apply(receiver: Int32, argument: Int32) -> Int32 { return receiver }\n\
                  func apply(this: Int32, value: Int32) -> Int32 { return value }\n";

    for text in [first, second] {
        let error = check_error(text);
        assert_only_diagnostic_messages(&error, &["duplicate declaration `apply`"]);
        assert_no_requirement_selection_diagnostic(&error);
    }
}

#[test]
fn generic_requirement_is_checked_rigidly_then_specialized_alpha_equivalently() {
    let checked = check(
        "interface Rebox<Input: Type> {\n\
             func rebox<Output: Type>(\n\
                 this,\n\
                 value: Input,\n\
                 fallback: Output\n\
             ) -> Output\n\
         }\n\
         implement Rebox<Int32> for Int {\n\
             func rebox<Result: Type>(\n\
                 this: Int,\n\
                 value: Int32,\n\
                 fallback: Result\n\
             ) -> Result {\n\
                 return fallback\n\
             }\n\
         }\n",
    );
    let interface = unique_declaration_named(&checked, "Rebox");
    let constructor = constructor_for_interface(&checked, interface);
    let implementation = only_implementation_declaration(&checked, interface);
    let protocol = protocol_signature(&checked, constructor);
    let implementation_header = implementation_signature(&checked, implementation);
    let proposition = implementation_header.proposition().unwrap();
    let specialized = specialized_protocol_signature(&checked, proposition);
    let template = conformance_template(&checked, implementation);
    let [base_requirement] = protocol.requirements() else {
        panic!("Rebox should retain one parametric requirement");
    };
    let [specialized_requirement] = specialized.requirements() else {
        panic!("Rebox<Int32> for Int should specialize one requirement");
    };
    let [mapping] = template.requirement_implementations() else {
        panic!("the alpha-equivalent generic member should be selected");
    };

    assert_eq!(protocol.parameters().len(), 2, "`This` precedes `Input`");
    assert_eq!(base_requirement.contract().generic_parameters().len(), 1);
    let base_signature = base_requirement.contract().signature();
    let rigid_this = protocol.parameters()[0].type_term().unwrap();
    let rigid_input = protocol.parameters()[1].type_term().unwrap();
    let rigid_output = base_requirement.contract().generic_parameters()[0]
        .type_term()
        .unwrap();
    assert_eq!(
        checked_parameter_types(base_signature),
        [rigid_this, rigid_input, rigid_output]
    );
    assert_eq!(base_signature.return_type(), rigid_output);

    assert_eq!(implementation_header.target_type(), checked.types().int());
    let specialized_contract = specialized_requirement.contract();
    assert_eq!(specialized_contract.generic_parameters().len(), 1);
    let specialized_output = specialized_contract.generic_parameters()[0]
        .type_term()
        .unwrap();
    assert_eq!(
        checked_parameter_types(specialized_contract.signature()),
        [
            checked.types().int(),
            checked.types().int32(),
            specialized_output
        ]
    );
    assert_eq!(
        specialized_contract.signature().return_type(),
        specialized_output
    );
    assert_eq!(
        mapping.requirement(),
        specialized_contract.exposed_declaration()
    );
    assert_eq!(
        mapping.requirement().content(),
        base_requirement.contract().exposed_declaration().content()
    );
    assert_ne!(
        mapping.requirement().substitutions(),
        base_requirement
            .contract()
            .exposed_declaration()
            .substitutions(),
        "specialization keeps requirement content but supplies the proposition environment"
    );

    let selected_generic_record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(mapping.implementation()))
        .expect("matching should check the direct member's generic telescope");
    let SemanticFact::GenericSignature(selected_generic) = selected_generic_record.fact() else {
        panic!("the selected implementation should be a generic callable");
    };
    assert_eq!(selected_generic.parameters().len(), 1);
    let selected_callable_record = checked
        .semantic_database()
        .record(SemanticQuery::CallableSignature(
            selected_generic.inner_declaration(),
        ))
        .expect("matching should check the generic member's callable signature");
    let SemanticFact::CallableSignature(selected_callable) = selected_callable_record.fact() else {
        panic!("the selected generic member should wrap callable content");
    };
    let selected_result = selected_generic.parameters()[0].type_term().unwrap();
    assert_eq!(
        checked_parameter_types(selected_callable),
        [
            checked.types().int(),
            checked.types().int32(),
            selected_result
        ]
    );
    assert_eq!(selected_callable.return_type(), selected_result);
}

#[test]
fn generic_implementation_template_retains_its_rigid_subject_in_the_requirement_map() {
    let checked = check(
        "interface Identity { func identity(this) -> This }\n\
         implement<T: Type> Identity for T {\n\
             func identity(this) -> T { return this }\n\
         }\n",
    );

    assert_eq!(
        generic_identity_template_shape(&checked),
        GenericIdentityTemplateShape::complete()
    );
}

#[test]
fn generic_implementation_template_is_independent_of_interface_source_order() {
    let implementation_first = check(
        "implement<T: Type> Identity for T {\n\
             func identity(this) -> T { return this }\n\
         }\n\
         interface Identity { func identity(this) -> This }\n",
    );
    let interface_first = check(
        "interface Identity { func identity(this) -> This }\n\
         implement<T: Type> Identity for T {\n\
             func identity(this) -> T { return this }\n\
         }\n",
    );
    let implementation_first_shape = generic_identity_template_shape(&implementation_first);
    let interface_first_shape = generic_identity_template_shape(&interface_first);

    assert_eq!(
        implementation_first_shape,
        GenericIdentityTemplateShape::complete()
    );
    assert_eq!(implementation_first_shape, interface_first_shape);
}

#[test]
fn poisoned_direct_and_visible_candidates_do_not_cascade_into_requirement_selection() {
    let direct = "interface Required { func apply(this) -> Int32 }\n\
                  implement Required for Int32 {\n\
                      func apply(this) -> Missing { return 0 }\n\
                  }\n";
    let visible = "func apply(this: Int32) -> Missing { return 0 }\n\
                   interface Required { func apply(this) -> Int32 }\n\
                   implement Required for Int32 {}\n";

    for text in [direct, visible] {
        let error = check_error(text);
        assert_only_diagnostic_messages(&error, &["unknown type `Missing`"]);
        assert_no_requirement_selection_diagnostic(&error);
    }
}

#[test]
fn member_namespace_validation_owns_overload_uses_inside_member_signatures() {
    let error = check_error(
        "interface Required {\n\
             func apply(this, value: Int32) -> Int32\n\
         }\n\
         implement Required for Int32 {\n\
             func Choice() -> Int32 { return 0 }\n\
             func Choice(value: Int32) -> Int32 { return value }\n\
             func apply(this, value: Choice) -> Int32 { return 0 }\n\
         }\n",
    );

    assert_only_diagnostic_messages(&error, &["ambiguous type `Choice`"]);
    assert_no_requirement_selection_diagnostic(&error);
}

#[test]
fn unsupported_interface_where_clause_does_not_publish_derived_requirement_diagnostics() {
    let error = check_error(
        "interface Bound {}\n\
         interface Required where This: Bound {\n\
             func apply(this) -> Int32\n\
         }\n\
         implement Required for Int32 {\n\
             func apply(this) -> Int32 { return 0 }\n\
         }\n",
    );

    assert_only_diagnostic_messages(
        &error,
        &["interface `where` constraints are not checked yet"],
    );
    assert_no_requirement_selection_diagnostic(&error);
}

#[test]
fn unsupported_implementation_where_clause_does_not_publish_a_conformance_template() {
    let error = check_error(
        "interface Bound {}\n\
         interface Required { func apply(this) -> Int32 }\n\
         implement<T: Type> Required for T where T: Bound {\n\
             func apply(this) -> Int32 { return 0 }\n\
         }\n",
    );

    assert_only_diagnostic_messages(
        &error,
        &["implementation `where` constraints are not checked yet"],
    );
    assert_no_requirement_selection_diagnostic(&error);
}

#[test]
fn unsupported_satisfying_callable_where_clause_does_not_publish_a_conformance_template() {
    let error = check_error(
        "interface Bound {}\n\
         interface Required {\n\
             func apply<T: Type>(this, value: T) -> T\n\
         }\n\
         implement Required for Int32 {\n\
             func apply<T: Type>(this, value: T) -> T where T: Bound {\n\
                 return value\n\
             }\n\
         }\n",
    );

    assert_only_diagnostic_messages(
        &error,
        &["callable `where` constraints are not checked yet"],
    );
    assert_no_requirement_selection_diagnostic(&error);
}

#[test]
fn alias_cycle_in_requirement_type_does_not_cascade_into_requirement_selection() {
    let error = check_error(
        "alias First = Second\n\
         alias Second = First\n\
         interface Cyclic { func resolve(this) -> First }\n\
         implement Cyclic for Int32 {\n\
             func resolve(this) -> Int32 { return 0 }\n\
         }\n",
    );

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.message() == "recursive alias definition")
            .count(),
        1
    );
    assert!(error.diagnostics().iter().all(|diagnostic| {
        let message = diagnostic.message();
        !(message.contains("requirement")
            && (message.contains("missing")
                || message.contains("match")
                || message.contains("ambiguous")))
    }));
}

fn assert_only_diagnostic_messages(error: &SemanticError, expected: &[&str]) {
    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(Diagnostic::message)
            .collect::<Vec<_>>(),
        expected
    );
}

fn assert_no_requirement_selection_diagnostic(error: &SemanticError) {
    assert!(error.diagnostics().iter().all(|diagnostic| {
        let message = diagnostic.message();
        !(message.contains("requirement")
            && (message.contains("missing")
                || message.contains("match")
                || message.contains("ambiguous")))
    }));
}

#[derive(Debug, Eq, PartialEq)]
struct GenericIdentityTemplateShape {
    has_one_type_parameter: bool,
    target_is_rigid_parameter: bool,
    requirement_parameter_is_rigid: bool,
    requirement_result_is_rigid: bool,
    map_uses_specialized_requirement: bool,
    selected_parameter_is_rigid: bool,
    selected_result_is_rigid: bool,
    selected_member_is_direct: bool,
    checked_body_parameter_is_rigid: bool,
    checked_body_result_is_rigid: bool,
}

impl GenericIdentityTemplateShape {
    fn complete() -> Self {
        Self {
            has_one_type_parameter: true,
            target_is_rigid_parameter: true,
            requirement_parameter_is_rigid: true,
            requirement_result_is_rigid: true,
            map_uses_specialized_requirement: true,
            selected_parameter_is_rigid: true,
            selected_result_is_rigid: true,
            selected_member_is_direct: true,
            checked_body_parameter_is_rigid: true,
            checked_body_result_is_rigid: true,
        }
    }
}

fn generic_identity_template_shape(checked: &CheckedProgram) -> GenericIdentityTemplateShape {
    let interface = unique_declaration_named(checked, "Identity");
    let implementation = only_implementation_declaration(checked, interface);
    let header = implementation_signature(checked, implementation);
    let [parameter] = header.parameters() else {
        panic!("the generic implementation should introduce one rigid `T`");
    };
    let rigid_t = parameter
        .type_term()
        .expect("`T: Type` should denote one rigid type");
    let proposition = header
        .proposition()
        .expect("the generic header should form a symbolic proposition");
    let specialized = specialized_protocol_signature(checked, proposition);
    let template = conformance_template(checked, implementation);
    let [requirement] = specialized.requirements() else {
        panic!("Identity should specialize one requirement");
    };
    let [mapping] = template.requirement_implementations() else {
        panic!("the generic direct member should satisfy the requirement");
    };
    let requirement_signature = requirement.contract().signature();

    let selected_record = checked
        .semantic_database()
        .record(SemanticQuery::CallableSignature(mapping.implementation()))
        .expect("requirement matching should demand the selected member signature");
    let SemanticFact::CallableSignature(selected_signature) = selected_record.fact() else {
        panic!("the selected generic-implementation member should be callable");
    };
    let member_scope = implementation_member_scope(checked, header);
    let selected_binding = checked
        .declarations()
        .binding_for_reference(mapping.implementation())
        .expect("the selected member should retain its direct binding");

    let body_record = checked
        .semantic_database()
        .record(SemanticQuery::CheckedFunction(
            mapping.implementation().content(),
        ))
        .expect("the selected generic-implementation body should be checked once");
    let SemanticFact::CheckedFunction(Some(body)) = body_record.fact() else {
        panic!("the selected member should retain checked body HIR");
    };

    GenericIdentityTemplateShape {
        has_one_type_parameter: parameter.declared_type() == checked.types().type_classifier(),
        target_is_rigid_parameter: header.target_type() == rigid_t,
        requirement_parameter_is_rigid: requirement_signature.parameters().len() == 1
            && requirement_signature.parameters()[0].checked_type() == rigid_t,
        requirement_result_is_rigid: requirement_signature.return_type() == rigid_t,
        map_uses_specialized_requirement: mapping.requirement()
            == requirement.contract().exposed_declaration(),
        selected_parameter_is_rigid: selected_signature.parameters().len() == 1
            && selected_signature.parameters()[0].checked_type() == rigid_t,
        selected_result_is_rigid: selected_signature.return_type() == rigid_t,
        selected_member_is_direct: selected_binding.containing_scope() == member_scope,
        checked_body_parameter_is_rigid: body.parameters()[0].checked_type() == rigid_t,
        checked_body_result_is_rigid: body.return_type() == rigid_t,
    }
}

#[derive(Clone, Copy)]
enum SelectedScope {
    Direct,
    Module,
}

fn assert_selected_scope(checked: &CheckedProgram, interface_name: &str, expected: SelectedScope) {
    let interface = unique_declaration_named(checked, interface_name);
    let implementation = only_implementation_declaration(checked, interface);
    let header = implementation_signature(checked, implementation);
    let selected = selected_requirement_implementation(checked, interface_name);
    let selected_scope = checked
        .declarations()
        .binding_for_reference(selected)
        .expect("the selected declaration should retain its binding")
        .containing_scope();
    let expected_scope = match expected {
        SelectedScope::Direct => implementation_member_scope(checked, header),
        SelectedScope::Module => checked.module_scope(),
    };

    assert_eq!(selected_scope, expected_scope);
}

fn selected_requirement_implementation(checked: &CheckedProgram, interface_name: &str) -> DeclRef {
    let interface = unique_declaration_named(checked, interface_name);
    let implementation = only_implementation_declaration(checked, interface);
    let template = conformance_template(checked, implementation);
    let [mapping] = template.requirement_implementations() else {
        panic!("the test interface should have one selected requirement implementation");
    };

    mapping.implementation()
}

fn implementation_member_scope(
    checked: &CheckedProgram,
    signature: &ImplementationSignature,
) -> lace_sema::ScopeID {
    let content = checked
        .declarations()
        .content(signature.implementation().content())
        .expect("the implementation signature should retain concrete content");
    let DeclContentKind::Implementation(implementation) = content.kind() else {
        panic!("the implementation signature should point at implementation content");
    };

    implementation.member_scope()
}

fn constructor_for_interface(
    checked: &CheckedProgram,
    interface: DeclRef,
) -> ProtocolConstructorID {
    checked
        .protocols()
        .constructor_for_declaration(interface)
        .expect("an indexed interface should retain its constructor")
}

fn protocol_signature(
    checked: &CheckedProgram,
    constructor: ProtocolConstructorID,
) -> &ProtocolSignature {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ProtocolSignature(constructor))
        .expect("every interface should be checked as a semantic root");
    let SemanticFact::ProtocolSignature(signature) = record.fact() else {
        panic!("a protocol-signature query should preserve the matching fact");
    };

    signature
}

fn specialized_protocol_signature(
    checked: &CheckedProgram,
    proposition: ProtocolPropositionID,
) -> &SpecializedProtocolSignature {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("a conformance header should demand its specialized protocol signature");
    let SemanticFact::SpecializedProtocolSignature(signature) = record.fact() else {
        panic!("a specialized protocol query should preserve the matching fact");
    };

    signature
}

fn implementation_signature(
    checked: &CheckedProgram,
    implementation: DeclRef,
) -> &ImplementationSignature {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ImplementationSignature(implementation))
        .expect("every implementation should check its header as a semantic root");
    let SemanticFact::ImplementationSignature(signature) = record.fact() else {
        panic!("an implementation-signature query should preserve the matching fact");
    };

    signature
}

fn conformance_template(checked: &CheckedProgram, implementation: DeclRef) -> &ConformanceTemplate {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ConformanceTemplate(implementation))
        .expect("every conformance implementation should be checked as a semantic root");
    let SemanticFact::ConformanceTemplate(Some(template)) = record.fact() else {
        panic!("the valid source should produce one complete conformance template");
    };

    template
}

fn only_implementation_declaration(checked: &CheckedProgram, context: DeclRef) -> DeclRef {
    let [binding_id] = checked.declarations().implementation_bindings() else {
        panic!("the fixture should contain exactly one implementation");
    };
    let binding = checked
        .declarations()
        .binding(*binding_id)
        .expect("the implementation inventory should contain valid bindings");

    checked
        .declarations()
        .select_content_under_substitutions(binding.outermost_content(), context.substitutions())
        .expect("the unspecialized implementation should use the empty source environment")
}

fn unique_declaration_named(checked: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = checked.declarations().lookup(checked.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one module declaration");
    };

    candidate.declaration()
}

fn diagnostic_for_requirement<'error>(
    error: &'error SemanticError,
    requirement: &str,
    classification: &str,
) -> &'error Diagnostic {
    error
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic.message().contains(requirement)
                && diagnostic.message().contains(classification)
        })
        .unwrap_or_else(|| {
            panic!(
                "expected a `{classification}` diagnostic for requirement `{requirement}`; got {:?}",
                error
                    .diagnostics()
                    .iter()
                    .map(Diagnostic::message)
                    .collect::<Vec<_>>()
            )
        })
}

fn diagnostic_label_ranges(diagnostic: &Diagnostic) -> Vec<Range<usize>> {
    std::iter::once(diagnostic.primary())
        .chain(diagnostic.secondary_labels())
        .map(label_range)
        .collect()
}

fn label_range(label: &Label) -> Range<usize> {
    let start = label.span().start().offset();
    start..start + label.span().len()
}

fn labels_cover(labels: &[Range<usize>], expected: &Range<usize>) -> bool {
    labels.iter().any(|label| range_covers(label, expected))
}

fn range_covers(label: &Range<usize>, expected: &Range<usize>) -> bool {
    label.start <= expected.start && label.end >= expected.end
}

fn occurrence_range(text: &str, needle: &str, ordinal: usize) -> Range<usize> {
    let start = text
        .match_indices(needle)
        .nth(ordinal)
        .map(|(start, _)| start)
        .unwrap_or_else(|| panic!("fixture should contain occurrence {ordinal} of `{needle}`"));
    start..start + needle.len()
}

/// Collects only the checked types for contracts whose labels are irrelevant.
///
fn checked_parameter_types(
    signature: &lace_sema::CallableSignature,
) -> Vec<lace_sema::CheckedTypeTerm> {
    signature
        .parameters()
        .iter()
        .map(lace_sema::CallableParameterSignature::checked_type)
        .collect()
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).unwrap_or_else(|error| {
        panic!(
            "source should pass semantic analysis: {:?}",
            error
                .diagnostics()
                .iter()
                .map(|diagnostic| {
                    format!(
                        "{}: {}",
                        diagnostic.message(),
                        diagnostic.primary().message()
                    )
                })
                .collect::<Vec<_>>()
        )
    })
}

fn check_error(text: &str) -> SemanticError {
    let module = parse_module(text);
    check_module(&module).expect_err("source should fail semantic analysis")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("protocol-signature-contract.lace", text);
    let source = sources.source(source_id).expect("source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
