//! Public contracts for argument-position constrained opaque types.
//!
//! A parameter annotation such as `value: some Marker` is declaration sugar
//! for a fresh, hidden type-valued generic parameter plus a conformance
//! requirement.  The sugar ends at the generic-signature boundary: body
//! checking, call inference, witness selection, and specialization use the
//! ordinary constrained-generic machinery protected by the adjacent contract
//! suites.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, ConformanceEvidence, DeclOrigin, DeclRef,
    GenericSignature, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRGenericDeclaration, HIRStatement, NeutralCompileTimeTerm, SemanticError, SemanticFact,
    SemanticQuery,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn some_parameter_has_the_semantic_shape_of_an_explicit_constrained_generic() {
    let text = "interface Marker {}\n\
                func consume<T: Marker>(value: T) -> Int32 { return 0 }\n\
                func written<T: Marker>(value: T) -> Int32 { return consume(value) }\n\
                func opaque(value: some Marker) -> Int32 { return consume(value) }\n";
    let checked = check(text);
    let written = generic_named(&checked, "written");
    let opaque = generic_named(&checked, "opaque");
    let written_signature = generic_signature(&checked, written.declaration());
    let opaque_signature = generic_signature(&checked, opaque.declaration());
    let [written_parameter] = written_signature.parameters() else {
        panic!("the written declaration should have one generic parameter");
    };
    let [opaque_parameter] = opaque_signature.parameters() else {
        panic!("the opaque declaration should have one hidden generic parameter");
    };
    let [written_requirement] = written_signature.requirements() else {
        panic!("the written declaration should have one requirement");
    };
    let [opaque_requirement] = opaque_signature.requirements() else {
        panic!("the opaque declaration should have one hidden requirement");
    };

    assert_eq!(
        written_parameter.declared_type(),
        checked.types().type_classifier()
    );
    assert_eq!(
        opaque_parameter.declared_type(),
        checked.types().type_classifier()
    );
    let written_type = written_parameter
        .type_term()
        .expect("the written parameter should denote a rigid type");
    let opaque_type = opaque_parameter
        .type_term()
        .expect("the hidden parameter should denote a rigid type");
    let written_proposition = checked
        .protocols()
        .proposition(written_requirement.proposition())
        .expect("the written requirement should retain its proposition");
    let opaque_proposition = checked
        .protocols()
        .proposition(opaque_requirement.proposition())
        .expect("the hidden requirement should retain its proposition");

    assert_eq!(
        written_proposition.constructor(),
        opaque_proposition.constructor(),
        "surface sugar must preserve the required interface"
    );
    assert_rigid_subject(
        written_proposition.arguments(),
        written_parameter.declaration(),
    );
    assert_rigid_subject(
        opaque_proposition.arguments(),
        opaque_parameter.declaration(),
    );
    assert_eq!(
        inner_function(written).parameters()[0].checked_type(),
        written_type
    );
    assert_eq!(
        inner_function(opaque).parameters()[0].checked_type(),
        opaque_type
    );

    let written_call = returned_call(inner_function(written));
    let opaque_call = returned_call(inner_function(opaque));
    assert_eq!(
        written_call.callee().content(),
        opaque_call.callee().content()
    );
    assert_eq!(
        written_call.evidence_arguments(),
        &[ConformanceEvidence::Abstract(
            written_requirement.reference()
        )]
    );
    assert_eq!(
        opaque_call.evidence_arguments(),
        &[ConformanceEvidence::Abstract(
            opaque_requirement.reference()
        )]
    );
    assert_eq!(
        checked.protocols().witness_count(),
        0,
        "checking either body parametrically must not invent a concrete witness"
    );

    assert_synthesized_parameter(
        &checked,
        opaque.declaration(),
        opaque_parameter.binding(),
        text.find("some Marker").unwrap(),
        "some Marker".len(),
    );
}

#[test]
fn explicit_and_some_forms_are_the_same_redeclaration() {
    let module = parse_module(
        "interface Marker {}\n\
         func repeated<T: Marker>(value: T) -> Int32 { return 0 }\n\
         func repeated(value: some Marker) -> Int32 { return 0 }\n",
    );
    let error = check_module(&module)
        .expect_err("renaming an explicit binder to hidden sugar must not create an overload");
    let [diagnostic] = error.diagnostics() else {
        panic!("the alpha-equivalent declarations should produce one diagnostic");
    };

    assert_eq!(diagnostic.message(), "duplicate declaration `repeated`");
    assert_eq!(diagnostic.secondary_labels().len(), 1);
}

#[test]
fn each_some_occurrence_introduces_a_fresh_parameter_and_requirement() {
    let text = "interface Marker {}\n\
                implement Marker for Int32 {}\n\
                implement Marker for Int {}\n\
                func accept(left: some Marker, right: some Marker) -> Int32 { return 0 }\n\
                func caller(left: Int32, right: Int) -> Int32 { return accept(left, right) }\n";
    let checked = check(text);
    let accept = generic_named(&checked, "accept");
    let signature = generic_signature(&checked, accept.declaration());
    let [left_parameter, right_parameter] = signature.parameters() else {
        panic!("each opaque parameter should add one hidden generic parameter");
    };
    let [left_requirement, right_requirement] = signature.requirements() else {
        panic!("each opaque parameter should add one conformance requirement");
    };

    assert_ne!(left_parameter.declaration(), right_parameter.declaration());
    assert_ne!(left_parameter.type_term(), right_parameter.type_term());
    let function = inner_function(accept);
    assert_eq!(
        function.parameters()[0].checked_type(),
        left_parameter.type_term().unwrap()
    );
    assert_eq!(
        function.parameters()[1].checked_type(),
        right_parameter.type_term().unwrap()
    );
    assert_rigid_requirement(&checked, left_requirement, left_parameter.declaration());
    assert_rigid_requirement(&checked, right_requirement, right_parameter.declaration());

    let mut occurrences = text.match_indices("some Marker");
    let left_offset = occurrences.next().unwrap().0;
    let right_offset = occurrences.next().unwrap().0;
    assert!(occurrences.next().is_none());
    assert_synthesized_parameter(
        &checked,
        accept.declaration(),
        left_parameter.binding(),
        left_offset,
        "some Marker".len(),
    );
    assert_synthesized_parameter(
        &checked,
        accept.declaration(),
        right_parameter.binding(),
        right_offset,
        "some Marker".len(),
    );

    let call = returned_call(function_named(&checked, "caller"));
    let frame = selected_frame(&checked, call);
    assert_concrete_type_arguments(
        &checked,
        frame.arguments(),
        &[
            checked.types().int32().type_id(),
            checked.types().int().type_id(),
        ],
    );
    assert_eq!(call.evidence_arguments(), frame.evidence());
    assert_concrete_evidence_subjects(
        &checked,
        call.evidence_arguments(),
        &[
            checked.types().int32().type_id(),
            checked.types().int().type_id(),
        ],
    );
}

#[test]
fn separate_calls_may_choose_distinct_hidden_types_and_witnesses() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         implement Marker for Int {}\n\
         func inspect(value: some Marker) -> Int32 { return 0 }\n\
         func inspect_int32(value: Int32) -> Int32 { return inspect(value) }\n\
         func inspect_int(value: Int) -> Int32 { return inspect(value) }\n",
    );
    let int32_call = returned_call(function_named(&checked, "inspect_int32"));
    let int_call = returned_call(function_named(&checked, "inspect_int"));

    assert_eq!(int32_call.callee().content(), int_call.callee().content());
    assert_ne!(
        int32_call.callee(),
        int_call.callee(),
        "the selected content is shared while each specialization remains distinct"
    );
    assert_concrete_type_arguments(
        &checked,
        selected_frame(&checked, int32_call).arguments(),
        &[checked.types().int32().type_id()],
    );
    assert_concrete_type_arguments(
        &checked,
        selected_frame(&checked, int_call).arguments(),
        &[checked.types().int().type_id()],
    );
    assert_concrete_evidence_subjects(
        &checked,
        int32_call.evidence_arguments(),
        &[checked.types().int32().type_id()],
    );
    assert_concrete_evidence_subjects(
        &checked,
        int_call.evidence_arguments(),
        &[checked.types().int().type_id()],
    );
    assert_ne!(
        int32_call.evidence_arguments(),
        int_call.evidence_arguments()
    );
}

#[test]
fn empty_explicit_clause_still_infers_a_hidden_only_telescope() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func inspect(value: some Marker) -> Int32 { return 0 }\n\
         func caller(value: Int32) -> Int32 { return inspect<>(value) }\n",
    );
    let call = returned_call(function_named(&checked, "caller"));

    assert_concrete_type_arguments(
        &checked,
        selected_frame(&checked, call).arguments(),
        &[checked.types().int32().type_id()],
    );
}

#[test]
fn explicit_syntax_cannot_supply_a_hidden_only_telescope() {
    let text = "interface Marker {}\n\
                implement Marker for Int32 {}\n\
                func inspect(value: some Marker) -> Int32 { return 0 }\n\
                func caller(value: Int32) -> Int32 { return inspect<Int32>(value) }\n";
    let error = check_module(&parse_module(text))
        .expect_err("explicit source arguments must not name a hidden `some` binder");
    let [diagnostic] = error.diagnostics() else {
        panic!("the forbidden source argument should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic `inspect` expects 0 arguments, but 1 was provided"
    );
    assert!(!diagnostic_text(diagnostic).contains("<anonymous declaration>"));
}

#[test]
fn overloaded_hidden_inference_failures_never_expose_synthesized_names() {
    let text = "interface LeftMarker {}\n\
                interface RightMarker {}\n\
                func inspect(value: some LeftMarker) -> Int32 { return 0 }\n\
                func inspect(value: some RightMarker) -> Int32 { return 0 }\n\
                func caller() -> Int32 { return inspect([]) }\n";
    let error = check_module(&parse_module(text))
        .expect_err("the contextual argument cannot determine either hidden type");
    let [diagnostic] = error.diagnostics() else {
        panic!("the failed overload set should produce one aggregate diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `inspect` accepts these arguments"
    );
    assert_eq!(
        diagnostic
            .secondary_labels()
            .iter()
            .filter(|label| {
                label.message() == "candidate could not infer hidden type for argument 1"
            })
            .count(),
        2,
        "each rejected overload should describe its source argument, not its hidden binder"
    );
    assert!(!diagnostic_text(diagnostic).contains("<anonymous declaration>"));
}

#[test]
fn invalid_body_describes_the_source_parameter_instead_of_its_hidden_binder() {
    let text = "interface Marker {}\n\
                func bad(value: some Marker) -> Int32 { return value }\n";
    let error = check_module(&parse_module(text))
        .expect_err("the rigid hidden type is not convertible to Int32");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid return should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "expected `Int32`, found `some type for parameter value`"
    );
    assert!(!diagnostic_text(diagnostic).contains("<some#"));
    assert!(!diagnostic_text(diagnostic).contains("<anonymous declaration>"));
}

#[test]
fn explicit_source_arguments_fill_only_the_written_telescope_prefix() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int {}\n\
         func choose<T: Type>(result: T, value: some Marker) -> T { return result }\n\
         func caller(result: Int32, value: Int) -> Int32 {\n\
             return choose<Int32>(result, value)\n\
         }\n",
    );
    let choose = generic_named(&checked, "choose");
    let signature = generic_signature(&checked, choose.declaration());
    let [written_parameter, hidden_parameter] = signature.parameters() else {
        panic!("the complete telescope should retain written then hidden parameters");
    };
    let [hidden_requirement] = signature.requirements() else {
        panic!("only the opaque parameter should require Marker");
    };

    let written_binding = checked
        .declarations()
        .binding(written_parameter.binding())
        .expect("the written parameter binding should resolve");
    assert!(matches!(written_binding.origin(), DeclOrigin::Source(_)));
    assert_synthesized_parameter_without_span_check(
        &checked,
        choose.declaration(),
        hidden_parameter.binding(),
    );
    assert_rigid_requirement(&checked, hidden_requirement, hidden_parameter.declaration());

    let function = inner_function(choose);
    assert_eq!(
        function.parameters()[0].checked_type(),
        written_parameter.type_term().unwrap()
    );
    assert_eq!(
        function.parameters()[1].checked_type(),
        hidden_parameter.type_term().unwrap()
    );

    let call = returned_call(function_named(&checked, "caller"));
    let frame = selected_frame(&checked, call);
    assert_concrete_type_arguments(
        &checked,
        frame.arguments(),
        &[
            checked.types().int32().type_id(),
            checked.types().int().type_id(),
        ],
    );
    assert_concrete_evidence_subjects(
        &checked,
        call.evidence_arguments(),
        &[checked.types().int().type_id()],
    );
    assert_eq!(call.evidence_arguments(), frame.evidence());
}

#[test]
fn missing_conformance_uses_the_ordinary_constrained_call_diagnostic() {
    let text = "interface Marker {}\n\
                func inspect(value: some Marker) -> Int32 { return 0 }\n\
                func caller(value: Int32) -> Int32 { return inspect(value) }\n";
    let error =
        check_module(&parse_module(text)).expect_err("Int32 has no visible Marker conformance");
    let diagnostic = conformance_diagnostic(&error, "missing");
    let call_offset = text.find("inspect(value)").unwrap();

    assert_eq!(
        diagnostic.message(),
        "no overload of `inspect` accepts these arguments"
    );
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .any(|label| { label.message() == "candidate is missing conformance to `Marker`" }));
    assert!(diagnostic_labels_cover(
        diagnostic,
        call_offset,
        "inspect".len(),
    ));
}

#[test]
fn ambiguous_conformance_is_not_reclassified_as_missing() {
    let text = "interface Marker {}\n\
                implement Marker for Int32 {}\n\
                implement Marker for Int32 {}\n\
                func inspect(value: some Marker) -> Int32 { return 0 }\n\
                func caller(value: Int32) -> Int32 { return inspect(value) }\n";
    let error = check_module(&parse_module(text))
        .expect_err("two applicable witnesses should remain ambiguous");
    let diagnostic = conformance_diagnostic(&error, "ambiguous");

    assert_eq!(
        diagnostic.message(),
        "no overload of `inspect` accepts these arguments"
    );
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .any(|label| { label.message() == "candidate has ambiguous conformance to `Marker`" }));
    assert!(!diagnostic_text(diagnostic).contains("missing conformance"));
}

#[test]
fn result_position_some_reports_its_precise_capability_boundary() {
    let text = "interface Marker {}\n\
                func unsupported(value: some Marker) -> some Marker { return value }\n";
    let error = check_module(&parse_module(text))
        .expect_err("result-position opaque types remain outside this increment");
    let [diagnostic] = error.diagnostics() else {
        panic!("only the unsupported result should produce a diagnostic");
    };
    let result_offset = text.rfind("some Marker").unwrap();

    assert_eq!(
        diagnostic.message(),
        "`some` result types are not implemented yet"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), result_offset);
    assert_eq!(diagnostic.primary().span().len(), "some Marker".len());
}

#[test]
fn any_interface_type_parses_before_reporting_its_semantic_boundary() {
    let text = "interface Marker {}\n\
                func inspect(value: any Marker) -> Int32 { return 0 }\n";
    let error = check_module(&parse_module(text))
        .expect_err("existential interface types remain outside this increment");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported existential type should produce one diagnostic");
    };
    let any_offset = text.find("any Marker").unwrap();

    assert_eq!(
        diagnostic.message(),
        "`any` interface types are not implemented yet"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), any_offset);
    assert_eq!(diagnostic.primary().span().len(), "any Marker".len());
}

fn assert_synthesized_parameter(
    program: &CheckedProgram,
    generic: DeclRef,
    parameter: lace_sema::DeclBindingID,
    expected_start: usize,
    expected_len: usize,
) {
    let origin = assert_synthesized_parameter_without_span_check(program, generic, parameter);
    let anchor = origin
        .diagnostic_anchor()
        .expect("an opaque parameter should retain its source annotation as an anchor");

    assert_eq!(anchor.start().offset(), expected_start);
    assert_eq!(anchor.len(), expected_len);
}

fn assert_synthesized_parameter_without_span_check(
    program: &CheckedProgram,
    generic: DeclRef,
    parameter: lace_sema::DeclBindingID,
) -> lace_sema::SynthesizedDeclOrigin {
    let generic_content = program
        .declarations()
        .content(generic.content())
        .expect("the generic declaration should resolve");
    let parameter_binding = program
        .declarations()
        .binding(parameter)
        .expect("the hidden parameter binding should resolve");
    let DeclOrigin::Synthesized(origin) = parameter_binding.origin() else {
        panic!("an opaque parameter should have synthesized provenance");
    };

    assert_eq!(origin.parent(), generic_content.binding());
    origin
}

fn assert_rigid_requirement(
    program: &CheckedProgram,
    requirement: &lace_sema::GenericConformanceRequirement,
    parameter: DeclRef,
) {
    let proposition = program
        .protocols()
        .proposition(requirement.proposition())
        .expect("the requirement should retain its protocol proposition");
    assert_rigid_subject(proposition.arguments(), parameter);
}

fn assert_rigid_subject(arguments: &[CompileTimeNormalForm], parameter: DeclRef) {
    assert_eq!(
        arguments,
        &[CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::RigidParameter(parameter)
        )]
    );
}

fn assert_concrete_type_arguments(
    program: &CheckedProgram,
    arguments: &[CompileTimeNormalForm],
    expected: &[lace_sema::TypeID],
) {
    assert_eq!(arguments.len(), expected.len());
    for (argument, expected_type) in arguments.iter().zip(expected) {
        let CompileTimeNormalForm::Concrete(value) = argument else {
            panic!("a selected ground specialization should contain concrete type arguments");
        };
        assert_eq!(value.as_type_value(), Some(*expected_type));
        assert!(program.types().data(*expected_type).is_some());
    }
}

fn assert_concrete_evidence_subjects(
    program: &CheckedProgram,
    evidence: &[ConformanceEvidence],
    expected: &[lace_sema::TypeID],
) {
    assert_eq!(evidence.len(), expected.len());
    for (evidence, expected_type) in evidence.iter().zip(expected) {
        let ConformanceEvidence::Concrete(witness) = evidence else {
            panic!("a concrete call should retain concrete conformance evidence");
        };
        let witness = program
            .protocols()
            .witness(*witness)
            .expect("the selected witness should remain interned");
        let proposition = program
            .protocols()
            .proposition(witness.proposition())
            .expect("the selected witness should retain its proposition");
        let [CompileTimeNormalForm::Concrete(subject)] = proposition.arguments() else {
            panic!("a ground witness proposition should have one concrete subject");
        };
        assert_eq!(subject.as_type_value(), Some(*expected_type));
    }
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
    check_module(&parse_module(text)).expect("the opaque-parameter fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("opaque-parameter-contract.lace", text);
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
