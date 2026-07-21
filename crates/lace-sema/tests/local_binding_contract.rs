//! Public contracts for local identity, places, and value reads.
//!
//! A local name is source-facing presentation, not the semantic link between
//! its binding and uses. These tests require HIR to retain a function-owned
//! identity, a typed place with source-selected capabilities, and an explicit
//! place read whenever a value context consumes that place. Whole-pattern
//! annotations and wildcard bindings use the same checked statement
//! representation; only a named pattern introduces identity-bearing storage.

use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::{
    check_module, check_module_with_scraps, CheckedProgram, HIRBindingStatement, HIRDeclaration,
    HIRExpression, HIRFunction, HIRLocalBinding, HIRStatement, LocalBindingID,
    TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ModuleSyntax, ParsedStatementScrapReference, StatementSyntax,
};

#[test]
fn same_spelling_in_distinct_functions_has_distinct_function_owned_identity() {
    let text = "func first() -> Int {\n\
                    let value = 1\n\
                    return value\n\
                }\n\
                func second() -> Int { let value = 2\nreturn value }\n";
    let checked = check(text);
    let first = function_named(&checked, "first");
    let second = function_named(&checked, "second");
    let first_binding = binding_at(first, 0);
    let second_binding = binding_at(second, 0);

    assert_eq!(
        introduced_local(first_binding).id().owner(),
        first.declaration()
    );
    assert_eq!(
        introduced_local(second_binding).id().owner(),
        second.declaration()
    );
    assert_eq!(introduced_local(first_binding).id().ordinal(), 0);
    assert_eq!(introduced_local(second_binding).id().ordinal(), 0);
    assert_ne!(
        introduced_local(first_binding).id(),
        introduced_local(second_binding).id()
    );

    assert_binding_contract(
        first_binding,
        text,
        "let value = 1",
        "value = 1",
        "value",
        checked.types().int(),
    );
    assert_binding_contract(
        second_binding,
        text,
        "let value = 2",
        "value = 2",
        "value",
        checked.types().int(),
    );

    assert_local_place_read(
        returned_expression(first),
        introduced_local(first_binding).id(),
        checked.types().int(),
        text,
        "return value\n",
        "value",
    );
    assert_local_place_read(
        returned_expression(second),
        introduced_local(second_binding).id(),
        checked.types().int(),
        text,
        "return value }\n",
        "value",
    );
}

#[test]
fn initializer_sees_the_parameter_before_the_local_shadows_it() {
    let text = "func normalize(value: Int32) -> Int32 {\n\
                    let value = value\n\
                    return value\n\
                }\n";
    let checked = check(text);
    let normalize = function_named(&checked, "normalize");
    let [parameter] = normalize.parameters() else {
        panic!("normalize should retain its value parameter");
    };
    let binding = binding_at(normalize, 0);
    let HIRExpression::ParameterReference(initializer) = binding.initializer() else {
        panic!("the local initializer should resolve to the pre-existing parameter");
    };

    assert_eq!(initializer.declaration(), parameter.declaration());
    assert_eq!(initializer.checked_type(), checked.types().int32());
    assert_eq!(introduced_local(binding).name(), parameter.internal_name());
    assert_eq!(
        introduced_local(binding).id().owner(),
        normalize.declaration()
    );

    assert_local_place_read(
        returned_expression(normalize),
        introduced_local(binding).id(),
        checked.types().int32(),
        text,
        "return value",
        "value",
    );
}

#[test]
fn sequential_local_reads_feed_discard_call_argument_and_return_contexts() {
    let text = "func keep(value: Int32) -> Int32 { return value }\n\
                func keep(value: Int) -> Int { return value }\n\
                func flow() -> Int {\n\
                    let first = 1\n\
                    let _ = first\n\
                    let second = keep(first)\n\
                    return second\n\
                }\n";
    let checked = check(text);
    let flow = function_named(&checked, "flow");
    let [HIRStatement::Binding(first), HIRStatement::Binding(wildcard), HIRStatement::Binding(second), HIRStatement::Return(returned)] =
        flow.body().statements()
    else {
        panic!("flow should retain named bindings around its wildcard binding");
    };

    assert!(wildcard.pattern().introduced_local().is_none());
    assert_eq!(introduced_local(first).id().ordinal(), 0);
    assert_eq!(introduced_local(second).id().ordinal(), 1);
    assert_eq!(introduced_local(first).id().owner(), flow.declaration());
    assert_eq!(introduced_local(second).id().owner(), flow.declaration());
    assert_ne!(introduced_local(first).id(), introduced_local(second).id());

    assert_local_place_read(
        wildcard.initializer(),
        introduced_local(first).id(),
        checked.types().int(),
        text,
        "let _ = first",
        "first",
    );

    let HIRExpression::Call(call) = second.initializer() else {
        panic!("the second local should retain its checked call initializer");
    };
    let [argument] = call.arguments() else {
        panic!("keep should receive one checked argument");
    };
    assert_local_place_read(
        argument,
        introduced_local(first).id(),
        checked.types().int(),
        text,
        "keep(first)",
        "first",
    );
    assert_local_place_read(
        returned.expression(),
        introduced_local(second).id(),
        checked.types().int(),
        text,
        "return second",
        "second",
    );
}

#[test]
fn a_scrap_definition_publishes_its_binding_to_following_source() {
    let text = "func main() -> Int {\n\
                    <<local setup>>\n\
                    return from_scrap\n\
                }\n\
                <<local setup>>=\n\
                    let from_scrap = 5\n";
    let parsed = parse_source_with_scraps(text);
    let checked = check_module_with_scraps(0, &parsed.module, &[], &parsed.statement_scraps)
        .expect("a scrap definition should share the reference site's local sequence");
    let main = function_named(&checked, "main");
    let [HIRStatement::ScrapReference(reference), HIRStatement::Return(returned)] =
        main.body().statements()
    else {
        panic!("main should retain the scrap wrapper before its return");
    };
    let [definition] = reference.definition_bodies() else {
        panic!("the reference should retain its one definition body");
    };
    let [HIRStatement::Binding(binding)] = definition.statements() else {
        panic!("the definition should retain its local binding");
    };

    assert_local_place_read(
        returned.expression(),
        introduced_local(binding).id(),
        checked.types().int(),
        text,
        "return from_scrap",
        "from_scrap",
    );
}

#[test]
fn a_literate_scrap_preserves_mutable_capabilities_at_its_reference_site() {
    let text = "func main() -> Int {\n\
                    <<mutable setup>>\n\
                    return from_scrap\n\
                }\n\
                <<mutable setup>>=\n\
                    var from_scrap = 5\n";
    let parsed = parse_source_with_scraps(text);
    let checked = check_module_with_scraps(0, &parsed.module, &[], &parsed.statement_scraps)
        .expect("a scrap definition should retain its mutable binding semantics");
    let main = function_named(&checked, "main");
    let [HIRStatement::ScrapReference(reference), HIRStatement::Return(returned)] =
        main.body().statements()
    else {
        panic!("main should retain the scrap wrapper before its return");
    };
    let [definition] = reference.definition_bodies() else {
        panic!("the reference should retain its one definition body");
    };
    let [HIRStatement::Binding(binding)] = definition.statements() else {
        panic!("the definition should retain its mutable local binding");
    };
    let local = introduced_local(binding);
    assert!(local.capabilities().is_readable());
    assert!(local.capabilities().is_writable());

    let HIRExpression::PlaceRead(read) = strip_identity_coercions(returned.expression()) else {
        panic!("the reference-site return should read the mutable scrap local");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the scrap local read should not contain a field path");
    };
    assert_eq!(place.binding(), local.id());
    assert!(place.capabilities().is_readable());
    assert!(place.capabilities().is_writable());
}

#[test]
fn a_generic_local_retains_its_rigid_data_type() {
    let text = "func relay<T>(value: T) -> T {\n\
                    let stored = value\n\
                    return stored\n\
                }\n";
    let checked = check(text);
    let [HIRDeclaration::Generic(relay)] = checked.modules()[0].declarations() else {
        panic!("relay should retain its generic HIR wrapper");
    };
    let [type_parameter] = relay.parameters() else {
        panic!("relay should retain T");
    };
    let HIRDeclaration::Function(function) = relay.inner_declaration() else {
        panic!("relay's generic wrapper should contain its function");
    };
    let rigid_type = type_parameter
        .type_term()
        .expect("T should denote a rigid data type");
    let binding = binding_at(function, 0);

    assert_eq!(introduced_local(binding).stored_type(), rigid_type);
    assert_eq!(
        introduced_local(binding).id().owner(),
        function.declaration()
    );
    assert_local_place_read(
        returned_expression(function),
        introduced_local(binding).id(),
        rigid_type,
        text,
        "return stored",
        "stored",
    );
}

#[test]
fn a_named_binding_rejects_a_type_value_as_non_data() {
    let text = "func invalid<T>() -> Int32 {\n\
                    let local_type = T\n\
                    return 0\n\
                }\n";
    let error = check_module(&parse_module(text))
        .expect_err("a type value cannot become a local place's stored data");
    let [diagnostic] = error.diagnostics() else {
        panic!("the non-data initializer should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "binding initializer must produce a data value"
    );
    assert_eq!(diagnostic.primary().message(), "`Type` is not a data type");
    let initializer_start = text.find("= T").unwrap() + 2;
    assert_span_offsets(
        diagnostic.primary().span(),
        initializer_start,
        initializer_start + "T".len(),
    );
}

#[test]
fn an_active_local_callee_does_not_fall_through_to_a_same_named_declaration() {
    let text = "func target() -> Int32 { return 1 }\n\
                func caller() -> Int32 {\n\
                    let target = 2\n\
                    return target()\n\
                }\n";
    let error = check_module(&parse_module(text))
        .expect_err("an active local should shadow the module-level function completely");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported local call should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot call local binding `target` yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "calls through local values are not implemented yet"
    );
    let call_start = text.rfind("target()").unwrap();
    assert_span_offsets(
        diagnostic.primary().span(),
        call_start,
        call_start + "target".len(),
    );
}

fn assert_binding_contract(
    statement: &HIRBindingStatement,
    source: &str,
    statement_extent: &str,
    unique_name_context: &str,
    name: &str,
    stored_type: lace_sema::CheckedTypeTerm,
) {
    let binding = introduced_local(statement);
    assert_eq!(binding.name(), name);
    assert_eq!(binding.stored_type(), stored_type);
    assert!(binding.capabilities().is_readable());
    assert!(!binding.capabilities().is_writable());
    assert!(statement.control_flow_summary().has_normal_continuation());
    assert!(statement.control_flow_summary().transfers().is_empty());
    assert!(!statement
        .control_flow_summary()
        .has_untargeted_noncontinuation());

    let statement_start = source.find(statement_extent).unwrap();
    assert_span_offsets(
        statement.span(),
        statement_start,
        statement_start + statement_extent.len(),
    );
    let context_start = source.find(unique_name_context).unwrap();
    assert_span_offsets(
        binding.name_span(),
        context_start,
        context_start + name.len(),
    );
}

fn assert_local_place_read(
    expression: &HIRExpression,
    expected_binding: LocalBindingID,
    expected_type: lace_sema::CheckedTypeTerm,
    source: &str,
    unique_context: &str,
    name: &str,
) {
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(expression) else {
        panic!("a local consumed as a value should retain an explicit place read");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the local value read should not contain a field path");
    };

    assert_eq!(read.checked_type(), expected_type);
    assert_eq!(place.binding(), expected_binding);
    assert_eq!(place.stored_type(), expected_type);
    assert!(place.capabilities().is_readable());
    assert!(!place.capabilities().is_writable());
    assert_eq!(read.span(), place.span());

    let context_start = source.find(unique_context).unwrap();
    let name_start = context_start + unique_context.find(name).unwrap();
    assert_span_offsets(place.span(), name_start, name_start + name.len());
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("these same-typed local uses should need only identity evidence");
        };
        assert_eq!(identity.type_term(), coercion.operand().checked_type());
        assert_eq!(coercion.checked_type(), coercion.operand().checked_type());
        expression = coercion.operand();
    }
    expression
}

fn binding_at(function: &HIRFunction, statement_index: usize) -> &HIRBindingStatement {
    let Some(HIRStatement::Binding(binding)) = function.body().statements().get(statement_index)
    else {
        panic!("statement {statement_index} should be a checked local binding");
    };
    binding
}

fn introduced_local(statement: &HIRBindingStatement) -> &HIRLocalBinding {
    statement
        .pattern()
        .introduced_local()
        .expect("this contract position should contain a named binding pattern")
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let Some(HIRStatement::Return(statement)) = function.body().statements().last() else {
        panic!("the function should end in an explicit return");
    };
    statement.expression()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
        .find(|function| function.name() == expected_name)
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("local-binding contract source should check")
}

fn assert_span_offsets(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("local-binding-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("local-binding contract fixture should parse")
}

struct ParsedSourceWithScraps {
    module: ModuleSyntax,
    statement_scraps: Vec<ParsedStatementScrapReference>,
}

fn parse_source_with_scraps(text: &str) -> ParsedSourceWithScraps {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("local-binding-scrap-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain a module chunk");
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the fixture scraps should resolve");
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the module chunk should parse");
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the fixture should contain one function");
    };
    let [StatementSyntax::ScrapReference(reference), StatementSyntax::Return(_)] =
        function.body().statements()
    else {
        panic!("the function should reference its setup scrap before returning");
    };
    let statement_scrap = lace_syntax::parse_resolved_statement_scrap_reference(
        std::slice::from_ref(&lexed),
        &graph,
        0,
        reference,
    )
    .expect("the statement scrap reference should parse");

    ParsedSourceWithScraps {
        module,
        statement_scraps: vec![statement_scrap],
    }
}
