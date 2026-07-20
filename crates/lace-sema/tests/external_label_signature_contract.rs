//! Checked semantic contracts for external parameter labels.
//!
//! A source parameter has two independent names: an optional external label
//! that contributes to callable identity, and an internal name that introduces
//! a body binding. Semantic checking must preserve that distinction while it
//! resolves types, compares overloads, specializes generic requirements, and
//! selects interface implementations. These tests observe those decisions
//! through checked-program facts and source-facing HIR. The call checker is a
//! separate capability boundary and explicitly rejects labeled arguments.
//!

use lace_diagnostics::Diagnostic;
use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, CallableSignature, CheckedProgram, ConformanceTemplate,
    DeclRef, HIRDeclaration, ImplementationSignature, NameLookup, ProtocolPropositionID,
    SemanticError, SemanticFact, SemanticQuery, SpecializedProtocolSignature,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

// ## Canonical and Source-Facing Parameters
//
// A canonical callable signature retains only the optional external label and
// checked type for each parameter. HIR additionally retains the internal name
// and both source spans so later diagnostics and inspection can speak in source
// terminology without making local binding names part of callable identity.
//

#[test]
fn canonical_signatures_and_hir_preserve_identifier_shaped_external_labels() {
    let text = "func classify(in value: Int32, true flag: Bool, not predicate: Bool) -> Int32 {\n\
                    return value\n\
                }\n";
    let checked = check(text);
    let declaration = unique_declaration_named(&checked, "classify");
    let signature = callable_signature(&checked, declaration);
    let [in_parameter, true_parameter, not_parameter] = signature.parameters() else {
        panic!("classify should have three canonical parameter contracts");
    };

    assert_eq!(in_parameter.external_label(), Some("in"));
    assert_eq!(in_parameter.checked_type(), checked.types().int32());
    assert_eq!(true_parameter.external_label(), Some("true"));
    assert_eq!(true_parameter.checked_type(), checked.types().bool_type());
    assert_eq!(not_parameter.external_label(), Some("not"));
    assert_eq!(not_parameter.checked_type(), checked.types().bool_type());

    let function = only_ordinary_function(&checked);
    let [value, flag, predicate] = function.parameters() else {
        panic!("classify HIR should preserve all three source parameters");
    };
    assert_hir_parameter_source(value, text, "in", 0, "value", 0);
    assert_hir_parameter_source(flag, text, "true", 0, "flag", 0);
    assert_hir_parameter_source(predicate, text, "not", 0, "predicate", 0);

    assert!(
        dump_hir_program(&checked).contains(
            "function classify(in value: Int32, true flag: Bool, not predicate: Bool) -> Int32"
        ),
        "the HIR dump should render external and internal names in source order"
    );
}

#[test]
fn unlabeled_parameters_keep_the_existing_signature_and_hir_shape() {
    let checked = check("func identity(value: Int32) -> Int32 { return value }\n");
    let declaration = unique_declaration_named(&checked, "identity");
    let signature = callable_signature(&checked, declaration);
    let [parameter] = signature.parameters() else {
        panic!("identity should retain one canonical parameter contract");
    };

    assert_eq!(parameter.external_label(), None);
    assert_eq!(parameter.checked_type(), checked.types().int32());

    let function = only_ordinary_function(&checked);
    let [parameter] = function.parameters() else {
        panic!("identity HIR should retain one source parameter");
    };
    assert!(parameter.external_label().is_none());
    assert_eq!(parameter.internal_name(), "value");
    assert!(dump_hir_program(&checked).contains("function identity(value: Int32) -> Int32"));
}

#[test]
fn internal_and_external_parameter_names_form_independent_namespaces() {
    let checked = check(
        "func exchange(destination source: Int32, source destination: Int32) -> Int32 {\n\
             return source\n\
         }\n",
    );
    let declaration = unique_declaration_named(&checked, "exchange");
    let signature = callable_signature(&checked, declaration);

    assert_eq!(
        signature.parameters()[0].external_label(),
        Some("destination")
    );
    assert_eq!(signature.parameters()[1].external_label(), Some("source"));
    let function = only_ordinary_function(&checked);
    assert_eq!(function.parameters()[0].internal_name(), "source");
    assert_eq!(function.parameters()[1].internal_name(), "destination");
}

// ## Duplicate Names Within One Namespace
//
// Internal names introduce one parameter scope, while present external labels
// form the callable's label namespace. Signature checking owns both uniqueness
// rules so ordinary definitions and bodyless interface requirements diagnose
// the same invalid contracts before body checking or requirement selection.
//

#[test]
fn definitions_and_requirements_diagnose_duplicate_internal_parameter_names() {
    for text in [
        "func combine(left value: Int32, right value: Int32) -> Int32 { return value }\n",
        "interface Invalid {\n\
             func combine(this, left value: Int32, right value: Int32) -> Int32\n\
         }\n",
    ] {
        assert_duplicate_parameter_diagnostic(
            text,
            "duplicate internal parameter name `value`",
            "value",
        );
    }
}

#[test]
fn definitions_and_requirements_diagnose_duplicate_external_parameter_labels() {
    for text in [
        "func move(to first: Int32, to second: Int32) -> Int32 { return first }\n",
        "interface Invalid {\n\
             func move(this, to first: Int32, to second: Int32) -> Int32\n\
         }\n",
    ] {
        assert_duplicate_parameter_diagnostic(
            text,
            "duplicate external parameter label `to`",
            "to",
        );
    }
}

// ## Callable Identity
//
// Overload identity compares the ordered external-label vector before checked
// parameter and result types. Internal names never enter that comparison: a
// label change creates an overload, while an internal rename is a duplicate
// declaration of the same callable contract.
//

#[test]
fn different_external_labels_distinguish_ordinary_and_generic_overloads() {
    let ordinary = check(
        "func select(left value: Int32) -> Int32 { return value }\n\
         func select(right value: Int32) -> Int32 { return value }\n",
    );
    assert_eq!(overload_labels(&ordinary, "select"), ["left", "right"]);

    let generic = check(
        "func select<T>(left value: T) -> T { return value }\n\
         func select<U>(right item: U) -> U { return item }\n",
    );
    assert_eq!(overload_labels(&generic, "select"), ["left", "right"]);
}

#[test]
fn changing_only_internal_names_is_a_redeclaration() {
    for text in [
        "func same(left value: Int32) -> Int32 { return value }\n\
         func same(left item: Int32) -> Int32 { return item }\n",
        "func same<T>(left value: T) -> T { return value }\n\
         func same<U>(left item: U) -> U { return item }\n",
    ] {
        let error = check_error(text);

        assert_eq!(
            diagnostic_messages(&error),
            ["duplicate declaration `same`"]
        );
    }
}

// ## Specialization and Interface Satisfaction
//
// A specialized interface requirement substitutes checked types but copies
// labels exactly. Exact requirement matching then compares that canonical
// contract, allowing implementation-local parameter names to differ while
// rejecting a different caller-visible label.
//

#[test]
fn specialization_preserves_labels_and_matching_permits_internal_renaming() {
    let checked = check(
        "interface Project<Input: Type> {\n\
             func project(this, using value: Input) -> Input\n\
         }\n\
         implement Project<Int32> for Int {\n\
             func project(receiver: Int, using item: Int32) -> Int32 { return item }\n\
         }\n",
    );
    let interface = unique_declaration_named(&checked, "Project");
    let implementation = only_implementation_declaration(&checked, interface);
    let implementation_signature = implementation_signature(&checked, implementation);
    let proposition = implementation_signature
        .proposition()
        .expect("the conformance header should form one specialized proposition");
    let specialized = specialized_protocol_signature(&checked, proposition);
    let [requirement] = specialized.requirements() else {
        panic!("Project should retain one specialized callable requirement");
    };
    let [receiver, value] = requirement.contract().signature().parameters() else {
        panic!("project should retain its receiver and labeled value parameter");
    };

    assert_eq!(receiver.external_label(), None);
    assert_eq!(receiver.checked_type(), checked.types().int());
    assert_eq!(value.external_label(), Some("using"));
    assert_eq!(value.checked_type(), checked.types().int32());

    let template = conformance_template(&checked, implementation);
    let [mapping] = template.requirement_implementations() else {
        panic!("the internally renamed member should satisfy the exact requirement");
    };
    let implementation_callable = callable_signature(&checked, mapping.implementation());
    assert_eq!(
        implementation_callable.parameters()[1].external_label(),
        Some("using")
    );
}

#[test]
fn exact_requirement_matching_rejects_an_external_label_mismatch() {
    let error = check_error(
        "interface Project {\n\
             func project(this, using value: Int32) -> Int32\n\
         }\n\
         implement Project for Int32 {\n\
             func project(receiver: Int32, with item: Int32) -> Int32 { return item }\n\
         }\n",
    );

    assert_eq!(
        diagnostic_messages(&error),
        ["requirement `project` has no exact match"]
    );
}

// ## Call-Site Capability Boundary
//
// Signature identity is established independently from call matching. The call
// checker does not map written labels to canonical parameter ordinals, so it
// rejects a labeled call explicitly instead of silently treating it as a
// positional call.
//

#[test]
fn labeled_calls_receive_an_explicit_capability_diagnostic() {
    let error = check_error(
        "func consume(using value: Int32) -> Int32 { return value }\n\
         func main() -> Int32 { return consume(using: 1) }\n",
    );

    assert_eq!(
        diagnostic_messages(&error),
        ["external argument labels are not matched yet"]
    );
}

/// Proves the source spelling and exact spans retained by one HIR parameter.
///
fn assert_hir_parameter_source(
    parameter: &lace_sema::HIRParameter,
    text: &str,
    external_label: &str,
    external_label_ordinal: usize,
    internal_name: &str,
    internal_name_ordinal: usize,
) {
    let label = parameter
        .external_label()
        .expect("the HIR parameter should retain its external label");
    assert_eq!(label.spelling(), external_label);
    assert_span_matches(label.span(), text, external_label, external_label_ordinal);
    assert_eq!(parameter.internal_name(), internal_name);
    assert_span_matches(
        parameter.internal_name_span(),
        text,
        internal_name,
        internal_name_ordinal,
    );
}

/// Proves one duplicate diagnostic's ownership and source attribution.
///
fn assert_duplicate_parameter_diagnostic(text: &str, message: &str, repeated_spelling: &str) {
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one invalid parameter namespace should produce one diagnostic");
    };

    assert_eq!(diagnostic.message(), message);
    assert_span_matches(diagnostic.primary().span(), text, repeated_spelling, 1);
    let [first_declaration] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first declaration");
    };
    assert_eq!(first_declaration.message(), "first declared here");
    assert_span_matches(first_declaration.span(), text, repeated_spelling, 0);
}

/// Proves that one span covers the selected spelling occurrence exactly.
///
fn assert_span_matches(span: Span, text: &str, spelling: &str, ordinal: usize) {
    let start = text
        .match_indices(spelling)
        .nth(ordinal)
        .map(|(start, _)| start)
        .unwrap_or_else(|| panic!("fixture should contain occurrence {ordinal} of `{spelling}`"));

    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}

/// Returns the canonical callable signature memoized for one declaration.
///
fn callable_signature(program: &CheckedProgram, declaration: DeclRef) -> &CallableSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("checking should preserve the callable-signature query");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("a callable-signature query should preserve its matching fact");
    };

    signature
}

/// Returns the only ordinary function retained by one focused fixture.
///
fn only_ordinary_function(program: &CheckedProgram) -> &lace_sema::HIRFunction {
    let [HIRDeclaration::Function(function)] = program.modules()[0].declarations() else {
        panic!("the fixture should retain exactly one ordinary function");
    };

    function
}

/// Returns every exact declaration in one source-ordered overload set.
///
fn overloaded_declarations_named(program: &CheckedProgram, name: &str) -> Vec<DeclRef> {
    let NameLookup::Overloaded(overloads) =
        program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to an overload set");
    };

    overloads
        .candidates()
        .iter()
        .map(|candidate| candidate.declaration())
        .collect()
}

/// Returns sorted external labels for one ordinary or generic overload set.
///
fn overload_labels<'program>(program: &'program CheckedProgram, name: &str) -> Vec<&'program str> {
    let mut labels = overloaded_declarations_named(program, name)
        .into_iter()
        .map(|declaration| {
            let callable = match program
                .semantic_database()
                .record(SemanticQuery::GenericSignature(declaration))
                .map(|record| record.fact())
            {
                Some(SemanticFact::GenericSignature(signature)) => signature.inner_declaration(),
                _ => declaration,
            };
            callable_signature(program, callable).parameters()[0]
                .external_label()
                .expect("each overload should retain its distinguishing label")
        })
        .collect::<Vec<_>>();
    labels.sort_unstable();

    labels
}

/// Returns the only module declaration with one source name.
///
fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

/// Returns the only indexed implementation under the interface environment.
///
fn only_implementation_declaration(program: &CheckedProgram, context: DeclRef) -> DeclRef {
    let [binding_id] = program.declarations().implementation_bindings() else {
        panic!("the fixture should contain exactly one implementation");
    };
    let binding = program
        .declarations()
        .binding(*binding_id)
        .expect("the implementation inventory should contain valid bindings");

    program
        .declarations()
        .select_content_under_substitutions(binding.outermost_content(), context.substitutions())
        .expect("the unspecialized implementation should use the source environment")
}

/// Returns the checked header for one implementation declaration.
///
fn implementation_signature(
    program: &CheckedProgram,
    implementation: DeclRef,
) -> &ImplementationSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::ImplementationSignature(implementation))
        .expect("checking should preserve the implementation-signature query");
    let SemanticFact::ImplementationSignature(signature) = record.fact() else {
        panic!("an implementation-signature query should preserve its matching fact");
    };

    signature
}

/// Returns the specialized protocol signature for one checked proposition.
///
fn specialized_protocol_signature(
    program: &CheckedProgram,
    proposition: ProtocolPropositionID,
) -> &SpecializedProtocolSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("checking should preserve the specialized-protocol query");
    let SemanticFact::SpecializedProtocolSignature(signature) = record.fact() else {
        panic!("a specialized-protocol query should preserve its matching fact");
    };

    signature
}

/// Returns the completed requirement map for one conformance implementation.
///
fn conformance_template(program: &CheckedProgram, implementation: DeclRef) -> &ConformanceTemplate {
    let record = program
        .semantic_database()
        .record(SemanticQuery::ConformanceTemplate(implementation))
        .expect("checking should preserve the conformance-template query");
    let SemanticFact::ConformanceTemplate(Some(template)) = record.fact() else {
        panic!("the valid implementation should produce one conformance template");
    };

    template
}

/// Returns the messages emitted by one failed semantic check in source order.
///
fn diagnostic_messages(error: &SemanticError) -> Vec<&str> {
    error
        .diagnostics()
        .iter()
        .map(Diagnostic::message)
        .collect()
}

/// Checks one focused source fixture and requires semantic success.
///
fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the semantic contract fixture should check")
}

/// Checks one focused source fixture and requires a source diagnostic.
///
fn check_error(text: &str) -> SemanticError {
    check_module(&parse_module(text)).expect_err("the invalid fixture should be diagnosed")
}

/// Parses one ordinary module chunk for semantic contract testing.
///
fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("external-label-signature-contract.lace", text);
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
