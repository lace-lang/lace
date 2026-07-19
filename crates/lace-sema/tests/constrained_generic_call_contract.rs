//! Public contracts for carrying constrained-generic evidence into checked calls.
//!
//! A conformance annotation is not a special kind of generic parameter. It
//! elaborates an ordinary type-valued parameter plus a separate proposition
//! whose proof is supplied implicitly at each application. These tests protect
//! that separation from source signature through candidate selection,
//! specialization identity, and HIR.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, CheckedProgram, CompileTimeNormalForm, ConformanceEvidence,
    DeclRef, GenericSignature, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRGenericDeclaration, HIRStatement, NeutralCompileTimeTerm, SemanticError, SemanticFact,
    SemanticQuery,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn interface_shorthand_separates_a_type_parameter_from_its_requirement() {
    let checked = check(
        "interface Marker {}\n\
         func retain<T: Marker, N: Int32>(value: T) -> T { return value }\n",
    );
    let retain = generic_named(&checked, "retain");
    let signature = generic_signature(&checked, retain.declaration());
    let [type_parameter, value_parameter] = signature.parameters() else {
        panic!("retain should have its complete two-parameter telescope");
    };
    let [requirement] = signature.requirements() else {
        panic!("T: Marker should elaborate one conformance requirement");
    };

    assert_eq!(
        type_parameter.declared_type(),
        checked.types().type_classifier()
    );
    assert!(type_parameter.type_term().is_some());
    assert_eq!(value_parameter.declared_type(), checked.types().int32());
    assert_eq!(value_parameter.type_term(), None);
    assert_eq!(requirement.reference().generic(), retain.declaration());
    assert_eq!(requirement.reference().ordinal(), 0);

    let proposition = checked
        .protocols()
        .proposition(requirement.proposition())
        .expect("the parametric requirement should retain a proposition");
    assert_eq!(
        proposition.arguments(),
        &[CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::RigidParameter(type_parameter.declaration())
        )]
    );
    assert_eq!(retain.requirements(), signature.requirements());
}

#[test]
fn trailing_where_constraint_has_the_same_parametric_shape_as_shorthand() {
    let checked = check(
        "interface Marker {}\n\
         func shorthand<T: Marker>(value: T) -> T { return value }\n\
         func trailing<T: Type>(value: T) -> T where T: Marker { return value }\n",
    );
    let shorthand = generic_named(&checked, "shorthand");
    let trailing = generic_named(&checked, "trailing");
    let shorthand_signature = generic_signature(&checked, shorthand.declaration());
    let trailing_signature = generic_signature(&checked, trailing.declaration());
    let [shorthand_requirement] = shorthand_signature.requirements() else {
        panic!("the shorthand should state one requirement");
    };
    let [trailing_requirement] = trailing_signature.requirements() else {
        panic!("the where clause should state one requirement");
    };
    let shorthand_proposition = checked
        .protocols()
        .proposition(shorthand_requirement.proposition())
        .unwrap();
    let trailing_proposition = checked
        .protocols()
        .proposition(trailing_requirement.proposition())
        .unwrap();

    assert_eq!(
        shorthand_signature.parameters()[0].declared_type(),
        checked.types().type_classifier()
    );
    assert_eq!(
        trailing_signature.parameters()[0].declared_type(),
        checked.types().type_classifier()
    );
    assert_eq!(
        shorthand_proposition.constructor(),
        trailing_proposition.constructor(),
        "surface sugar must not change the interface being required"
    );
    assert_rigid_subject(
        shorthand_proposition.arguments(),
        shorthand_signature.parameters()[0].declaration(),
    );
    assert_rigid_subject(
        trailing_proposition.arguments(),
        trailing_signature.parameters()[0].declaration(),
    );
}

#[test]
fn interface_arguments_in_constraints_must_satisfy_the_interface_telescope() {
    let text = "interface Tagged<Tag: Type> {}\n\
                func invalid<N: Int32, T: Tagged<N>>(value: T) -> T { return value }\n";
    let error = check_module(&parse_module(text))
        .expect_err("an Int32 value cannot fill a type-valued interface parameter");
    let diagnostic = error
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            diagnostic.message() == "could not specialize interface in generic constraint"
        })
        .expect("the malformed proposition should fail at its interface application");
    let rendered = diagnostic_text(diagnostic);
    let application_offset = text.find("Tagged<N>").unwrap();

    assert!(rendered.contains("wrong type"));
    assert!(diagnostic_labels_cover(
        diagnostic,
        application_offset,
        "Tagged<N>".len(),
    ));
}

#[test]
fn explicit_and_inferred_calls_share_specialization_and_concrete_evidence() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         func inferred(value: Int32) -> Int32 { return retain(value) }\n\
         func explicit(value: Int32) -> Int32 { return retain<Int32>(value) }\n",
    );
    let inferred = returned_call(function_named(&checked, "inferred"));
    let explicit = returned_call(function_named(&checked, "explicit"));
    let inferred_frame = selected_frame(&checked, inferred);
    let explicit_frame = selected_frame(&checked, explicit);

    assert_eq!(inferred.callee(), explicit.callee());
    assert_eq!(inferred_frame, explicit_frame);
    assert_eq!(inferred.evidence_arguments(), explicit.evidence_arguments());
    assert_eq!(inferred.evidence_arguments(), inferred_frame.evidence());
    let [ConformanceEvidence::Concrete(witness)] = inferred.evidence_arguments() else {
        panic!("the concrete call should carry its selected Marker witness");
    };
    assert!(checked.protocols().witness(*witness).is_some());
    assert_eq!(checked.protocols().witness_count(), 1);
}

#[test]
fn missing_conformance_is_diagnosed_at_the_call_independent_of_source_order() {
    let fixtures = [
        "interface Marker {}\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return retain(value) }\n",
        "func caller(value: Int32) -> Int32 { return retain(value) }\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         interface Marker {}\n",
    ];
    let mut messages = Vec::new();

    for text in fixtures {
        let error =
            check_module(&parse_module(text)).expect_err("Int32 has no visible Marker conformance");
        let diagnostic = conformance_diagnostic(&error, "missing");
        let call_offset = text.find("retain(value)").unwrap();

        assert!(diagnostic_text(diagnostic).contains("Marker"));
        assert!(diagnostic_labels_cover(
            diagnostic,
            call_offset,
            "retain".len()
        ));
        messages.push(diagnostic.message().to_owned());
    }

    assert_eq!(messages[0], messages[1]);
}

#[test]
fn ambiguous_conformance_is_not_reclassified_as_missing_or_source_ordered() {
    let fixtures = [
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         implement Marker for Int32 {}\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return retain(value) }\n",
        "interface Marker {}\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return retain(value) }\n\
         implement Marker for Int32 {}\n\
         implement Marker for Int32 {}\n",
    ];
    let mut messages = Vec::new();

    for text in fixtures {
        let error = check_module(&parse_module(text))
            .expect_err("two equally visible witnesses must be ambiguous");
        let diagnostic = conformance_diagnostic(&error, "ambiguous");
        let rendered = diagnostic_text(diagnostic);

        assert!(rendered.contains("ambiguous"));
        assert!(rendered.contains("Marker"));
        assert!(!diagnostic.message().contains("missing"));
        messages.push(diagnostic.message().to_owned());
    }

    assert_eq!(messages[0], messages[1]);
}

#[test]
fn a_generic_conformance_template_supplies_specialized_call_evidence() {
    let checked = check(
        "interface Marker {}\n\
         implement<U: Type> Marker for U {}\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return retain(value) }\n",
    );
    let call = returned_call(function_named(&checked, "caller"));
    let [ConformanceEvidence::Concrete(witness_id)] = call.evidence_arguments() else {
        panic!("the call should retain the template-produced witness");
    };
    let witness = checked.protocols().witness(*witness_id).unwrap();
    let implementation_frame = checked
        .declarations()
        .substitution_environment(witness.implementation().substitutions())
        .expect("the generic implementation should be specialized");

    assert!(implementation_frame.generic().is_some());
    assert_concrete_int32_argument(&checked, implementation_frame.arguments());
    assert_eq!(
        call.evidence_arguments(),
        selected_frame(&checked, call).evidence()
    );
}

#[test]
fn a_constrained_outer_body_forwards_abstract_evidence_to_an_inner_call() {
    let checked = check(
        "interface Marker {}\n\
         func inner<T: Marker>(value: T) -> T { return value }\n\
         func outer<T: Marker>(value: T) -> T { return inner(value) }\n",
    );
    let outer = generic_named(&checked, "outer");
    let call = returned_call(inner_function(outer));
    let [outer_requirement] = outer.requirements() else {
        panic!("outer should expose its abstract Marker evidence slot");
    };
    let [ConformanceEvidence::Abstract(forwarded)] = call.evidence_arguments() else {
        panic!("the inner call should forward evidence instead of searching concretely");
    };

    assert_eq!(*forwarded, outer_requirement.reference());
    assert_eq!(
        call.evidence_arguments(),
        selected_frame(&checked, call).evidence()
    );
    assert_eq!(
        checked.protocols().witness_count(),
        0,
        "parametric body checking must not invent a concrete witness"
    );

    let dump = dump_hir_program(&checked);
    assert!(dump.contains("requirement #0: proposition #"));
    assert!(dump.contains("[evidence: abstract generic-content#"));
}

#[test]
fn hir_dump_exposes_concrete_evidence_as_part_of_a_constrained_call() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func retain<T: Marker>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return retain(value) }\n",
    );
    let dump = dump_hir_program(&checked);

    assert!(dump.contains("requirement #0: proposition #"));
    assert!(dump.contains("call retain<Int32> [evidence: concrete witness#"));
}

#[test]
fn a_rejected_constrained_candidate_leaves_no_witness_or_specialization_frame() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func choose<T: Marker>(priority: Int, value: T) -> T { return value }\n\
         func choose<T: Type>(priority: Int32, value: T) -> T { return value }\n\
         func first(priority: Int32, value: Int32) -> Int32 { return choose(priority, value) }\n\
         func second(priority: Int32, value: Int32) -> Int32 { return choose(priority, value) }\n",
    );
    let first = returned_call(function_named(&checked, "first"));
    let second = returned_call(function_named(&checked, "second"));
    let frame = selected_frame(&checked, first);

    assert_eq!(first.callee(), second.callee());
    assert!(first.evidence_arguments().is_empty());
    assert!(frame.evidence().is_empty());
    assert_eq!(
        checked.protocols().witness_count(),
        0,
        "probing the losing constrained overload must not commit its witness"
    );
    assert_eq!(
        checked.declarations().substitution_environment_count(),
        4,
        "only the empty frame, two declared propositions, and the reused winner may persist"
    );
}

fn assert_rigid_subject(arguments: &[CompileTimeNormalForm], parameter: DeclRef) {
    assert_eq!(
        arguments,
        &[CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::RigidParameter(parameter)
        )]
    );
}

fn assert_concrete_int32_argument(checked: &CheckedProgram, arguments: &[CompileTimeNormalForm]) {
    let [CompileTimeNormalForm::Concrete(value)] = arguments else {
        panic!("the specialization should contain one concrete type argument");
    };
    assert_eq!(
        value.as_type_value(),
        Some(checked.types().int32().type_id())
    );
}

fn generic_signature(program: &CheckedProgram, declaration: DeclRef) -> &GenericSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::GenericSignature(declaration))
        .expect("checking should retain the generic signature");
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        panic!("the query should retain a generic-signature fact");
    };
    signature
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn generic_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRGenericDeclaration {
    program.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected a generic declaration named `{name}`"))
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    function
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture should contain one return statement");
    };
    let expression = match statement.expression() {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    };
    let HIRExpression::Call(call) = expression else {
        panic!("the checked return expression should contain a call");
    };
    call
}

fn selected_frame<'program>(
    program: &'program CheckedProgram,
    call: &HIRCallExpression,
) -> &'program lace_sema::SubstitutionEnvironment {
    program
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected callee should retain its specialization frame")
}

fn conformance_diagnostic<'error>(
    error: &'error SemanticError,
    classification: &str,
) -> &'error lace_diagnostics::Diagnostic {
    error
        .diagnostics()
        .iter()
        .find(|diagnostic| {
            let text = diagnostic_text(diagnostic);
            text.contains(classification) && text.contains("conformance")
        })
        .unwrap_or_else(|| {
            panic!(
                "expected a {classification} conformance diagnostic, got {:?}",
                error.diagnostics()
            )
        })
}

fn diagnostic_text(diagnostic: &lace_diagnostics::Diagnostic) -> String {
    std::iter::once(diagnostic.message())
        .chain(std::iter::once(diagnostic.primary().message()))
        .chain(
            diagnostic
                .secondary_labels()
                .iter()
                .map(|label| label.message()),
        )
        .chain(diagnostic.notes().iter().map(|note| note.message()))
        .collect::<Vec<_>>()
        .join(" ")
}

fn diagnostic_labels_cover(
    diagnostic: &lace_diagnostics::Diagnostic,
    start: usize,
    len: usize,
) -> bool {
    std::iter::once(diagnostic.primary())
        .chain(diagnostic.secondary_labels())
        .any(|label| {
            let label_start = label.span().start().offset();
            let label_end = label_start + label.span().len();
            label_start <= start && start + len <= label_end
        })
}

fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the constrained-generic fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("constrained-generic-call-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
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
