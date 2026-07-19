//! Public contracts for argument-directed non-generic overload selection.
//!
//! Lookup retains every same-named declaration until a call supplies evidence.
//! These tests observe selection only after semantic checking has committed one
//! candidate: checked HIR carries that declaration's stable identity, while
//! rejection, ambiguity, and unsupported generic alternatives produce one
//! call-site diagnostic without exposing speculative candidate failures.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn checked_argument_type_selects_the_only_applicable_overload() {
    let checked = check(
        "func choose(value: Type) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Int32 { return choose(value) }\n",
    );
    let caller = unique_function_named(&checked, "caller");
    let call = returned_call(caller);
    let selected =
        overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32());

    assert_eq!(call.callee(), selected.declaration());
    assert_eq!(call.checked_type(), checked.types().int32());
}

#[test]
fn source_order_does_not_override_argument_evidence() {
    let checked = check(
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Type) -> Int32 { return 0 }\n\
         func caller(value: Int32) -> Int32 { return choose(value) }\n",
    );
    let call = returned_call(unique_function_named(&checked, "caller"));
    let selected =
        overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32());

    assert_eq!(call.callee(), selected.declaration());
}

#[test]
fn exact_arity_can_select_one_overload() {
    let checked = check(
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(first: Int32, second: Int32) -> Int32 { return first }\n\
         func caller() -> Int32 { return choose(0) }\n",
    );
    let call = returned_call(unique_function_named(&checked, "caller"));
    let selected = overloaded_function_with_arity(&checked, "choose", 1);

    assert_eq!(call.callee(), selected.declaration());
}

#[test]
fn no_applicable_overload_reports_one_call_site_diagnostic_with_candidate_details() {
    let error = check_module(&parse_module(
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller(value: Type) -> Int32 { return choose(value) }\n",
    ))
    .expect_err("a Type-valued argument satisfies neither integer parameter");
    let [diagnostic] = error.diagnostics() else {
        panic!("the rejected candidate set should produce one call-site diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `choose` accepts these arguments"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "call has no applicable declaration"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .all(|label| label.message().contains("argument 1")));
}

#[test]
fn wrong_arity_rejection_recovers_an_unexamined_empty_array_argument() {
    let error = check_module(&parse_module(
        "func choose() -> Int32 { return 0 }\n\
         func choose(first: Int32, second: Int32) -> Int32 { return first }\n\
         func caller() -> Int32 { return choose([]) }\n",
    ))
    .expect_err("both candidates reject the call before inspecting its argument");
    let [diagnostic] = error.diagnostics() else {
        panic!("wrong arity and deferred recovery should produce one overload diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `choose` accepts these arguments"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .all(|label| label.message().contains("arguments")));
}

#[test]
fn early_argument_rejection_recovers_a_later_empty_array_question() {
    let error = check_module(&parse_module(
        "func choose(first: Type, second: Int) -> Int32 { return 0 }\n\
         func choose(first: Type, second: Int32) -> Int32 { return 0 }\n\
         func caller(value: Int32) -> Int32 { return choose(value, []) }\n",
    ))
    .expect_err("both candidates reject the first argument before reaching the second");
    let [diagnostic] = error.diagnostics() else {
        panic!("early rejection should still discharge every deferred argument question");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `choose` accepts these arguments"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .all(|label| label.message().contains("argument 1")));
}

#[test]
fn indeterminate_selection_recovers_its_empty_array_question() {
    let error = check_module(&parse_module(
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller() -> Int32 { return choose([]) }\n",
    ))
    .expect_err("the empty array cannot determine either overload");
    let [diagnostic] = error.diagnostics() else {
        panic!("indeterminate selection should not leak an unsolved-question diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "overload resolution for `choose` needs more argument information"
    );
}

#[test]
fn equally_applicable_contextual_literal_overloads_are_ambiguous() {
    for declarations in [
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int) -> Int32 { return 0 }\n",
    ] {
        assert_contextual_literal_ambiguity(&format!(
            "{declarations}func caller() -> Int32 {{ return choose(0) }}\n"
        ));
    }
}

#[test]
fn invalid_expected_type_suppresses_an_otherwise_ambiguous_call() {
    let error = check_module(&parse_module(
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller() -> Missing { return choose(0) }\n",
    ))
    .expect_err("the unknown result type should own contextual recovery");
    let [diagnostic] = error.diagnostics() else {
        panic!("invalid expected-type recovery should suppress overload cascades");
    };

    assert_eq!(diagnostic.message(), "unknown type `Missing`");
}

#[test]
fn invalid_expected_type_recovers_questions_nested_in_deferred_calls() {
    let error = check_module(&parse_module(
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller() -> Missing { return choose(choose([])) }\n",
    ))
    .expect_err("recovery should recursively discharge the empty-array question");
    let [diagnostic] = error.diagnostics() else {
        panic!("nested deferred recovery should retain only the unknown type");
    };

    assert_eq!(diagnostic.message(), "unknown type `Missing`");
}

#[test]
fn a_poisoned_argument_does_not_add_an_overload_diagnostic() {
    let error = check_module(&parse_module(
        "func choose(first: Int, second: Int) -> Int32 { return 0 }\n\
         func choose(first: Int32, second: Int32) -> Int32 { return first }\n\
         func caller() -> Int32 { return choose(missing, []) }\n",
    ))
    .expect_err("the unknown first argument should poison comparison before the empty array");
    let [diagnostic] = error.diagnostics() else {
        panic!("poisoned comparison should recover later questions without a cascade");
    };

    assert_eq!(diagnostic.message(), "unknown name `missing`");
}

#[test]
fn duplicate_overloads_suppress_bare_reference_ambiguity() {
    let error = check_module(&parse_module(
        "func repeated(value: Int32) -> Int32 { return value }\n\
         func repeated(value: Int32) -> Int32 { return value }\n\
         func caller() -> Int32 {\n\
             let _ = repeated\n\
             return 0\n\
         }\n",
    ))
    .expect_err("the duplicate signature should own the only diagnostic");
    let [diagnostic] = error.diagnostics() else {
        panic!("a bare reference must not add ambiguity to a duplicate declaration");
    };

    assert_eq!(diagnostic.message(), "duplicate declaration `repeated`");
}

#[test]
fn an_indeterminate_generic_candidate_prevents_premature_nongeneric_selection() {
    let error = check_module(&parse_module(
        "func choose<T>(value: T) -> T { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller() -> Int32 { return choose(0) }\n",
    ))
    .expect_err("generic inference must not be treated as candidate rejection");
    let [diagnostic] = error.diagnostics() else {
        panic!("one indeterminate candidate set should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "overload resolution for `choose` requires generic inference"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "a generic candidate remains indeterminate"
    );
}

fn assert_contextual_literal_ambiguity(text: &str) {
    let error = check_module(&parse_module(text))
        .expect_err("an integer literal can materialize at either parameter type");
    let [diagnostic] = error.diagnostics() else {
        panic!("the tied candidates should produce one ambiguity diagnostic");
    };

    assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
    assert_eq!(
        diagnostic.primary().message(),
        "more than one declaration accepts these arguments"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .all(|label| label.message() == "viable candidate declared here"));
}

fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the overload fixture should check")
}

fn unique_function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let mut matches = ordinary_functions_named(program, name).into_iter();
    let function = matches
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain `{name}`"));
    assert!(matches.next().is_none(), "`{name}` should be unique");
    function
}

fn overloaded_function_with_parameter_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    parameter_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| {
            matches!(
                function.parameters(),
                [parameter] if parameter.checked_type() == parameter_type
            )
        })
        .unwrap_or_else(|| panic!("`{name}` should have an overload with the requested parameter"))
}

fn overloaded_function_with_arity<'program>(
    program: &'program CheckedProgram,
    name: &str,
    arity: usize,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| function.parameters().len() == arity)
        .unwrap_or_else(|| panic!("`{name}` should have an overload with arity {arity}"))
}

fn ordinary_functions_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    let name = name.to_owned();
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(move |declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the caller should contain exactly one return statement");
    };
    let expression = identity_coercion_operand(statement.expression());
    let HIRExpression::Call(call) = expression else {
        panic!("the returned expression should contain a selected call");
    };
    call
}

fn identity_coercion_operand(expression: &HIRExpression) -> &HIRExpression {
    match expression {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    }
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("non-generic-overload-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
