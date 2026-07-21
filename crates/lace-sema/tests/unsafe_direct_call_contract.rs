//! Black-box contracts for direct-call authorization and overload selection.
//!
//! `unsafe` is an exact source authorization, not a conversion quality or an
//! overload tie-breaker. An unmarked call admits safe declarations; a marked
//! call admits unsafe declarations. Resolution considers that admitted class
//! first and probes the opposite class only after every admitted candidate has
//! been fully refuted. The probe includes generic inference, argument
//! conversions, and expected-result conversion, and its solver state is never
//! published merely to explain a missing or redundant marker.
//!
//! Candidate-independent label failures remain earlier than effects, while a
//! type-inapplicable opposite candidate remains an ordinary no-match. These
//! boundaries ensure that adding `unsafe` fixes exactly the diagnostic that
//! asks for it.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::{Diagnostic, Severity};
use lace_sema::{
    check_module, CallableEffects, CheckedProgram, DeclRef, HIRCallAuthorization,
    HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, SemanticError,
    SemanticFact, SemanticQuery, TypeConvertibilityWitness,
};
use lace_source::Span;

// ## Effect-Class Selection
//
// Safe and unsafe declarations may otherwise have identical signatures. The
// written authorization partitions them before ranking, independent of source
// order and of whether generic inference first specializes the declaration.
//

#[test]
fn authorization_selects_the_matching_effect_class_independently_of_source_order() {
    for declarations in [
        "func choose(value: Int32) -> Int32 { return value }\n\
         unsafe func choose(value: Int32) -> Int32 { return value }\n",
        "unsafe func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    ] {
        let text = format!(
            "{declarations}\
             func safe_use(value: Int32) -> Int32 {{ return choose(value) }}\n\
             func privileged_use(value: Int32) -> Int32 {{ return unsafe choose(value) }}\n"
        );
        let checked = check(&text);
        let safe = returned_call(function_named(&checked, "safe_use"));
        let privileged = returned_call(function_named(&checked, "privileged_use"));

        assert_eq!(
            callable_effects(&checked, safe.callee()),
            CallableEffects::SAFE
        );
        assert_eq!(safe.authorization(), HIRCallAuthorization::Unmarked);
        assert_eq!(
            callable_effects(&checked, privileged.callee()),
            CallableEffects::UNSAFE
        );
        assert_span_matches(privileged.span(), &text, "unsafe choose(value)", 0);
        let HIRCallAuthorization::ExplicitUnsafe { marker_span } = privileged.authorization()
        else {
            panic!("the unsafe overload should retain its written authorization");
        };
        assert_span_matches(marker_span, &text, "unsafe", 1);
    }
}

#[test]
fn inferred_generic_overloads_obey_the_same_effect_partition() {
    let text = "func identity<T>(value: T) -> T { return value }\n\
                unsafe func identity<T>(value: T) -> T { return value }\n\
                func safe_use(value: Int32) -> Int32 { return identity(value) }\n\
                func privileged_use(value: Int32) -> Int32 { return unsafe identity(value) }\n";
    let checked = check(text);
    let safe = returned_call(function_named(&checked, "safe_use"));
    let privileged = returned_call(function_named(&checked, "privileged_use"));

    assert_eq!(
        callable_effects(&checked, safe.callee()),
        CallableEffects::SAFE
    );
    assert_eq!(
        callable_effects(&checked, privileged.callee()),
        CallableEffects::UNSAFE
    );
    assert_eq!(safe.checked_type(), checked.types().int32());
    assert_eq!(privileged.checked_type(), checked.types().int32());
}

// ## Exact Authorization Diagnostics
//
// A one-candidate direct call follows the same effect policy as an overload
// set. Diagnostics retain the exact source token that must be added or removed
// and identify the declaration whose effects justify that repair.
//

#[test]
fn a_unique_unsafe_call_requires_an_explicit_marker() {
    let text = "unsafe func inspect(value: Int32) -> Int32 { return value }\n\
                func main(value: Int32) -> Int32 { return inspect(value) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "call to unsafe function `inspect` requires an `unsafe` marker"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "only unsafe declarations are applicable"
    );
    assert_span_matches(diagnostic.primary().span(), text, "inspect", 1);
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| { note.message() == "write `unsafe` immediately before the callee" }));
}

#[test]
fn an_unsafe_function_body_does_not_implicitly_authorize_nested_calls() {
    let text = "unsafe func inspect(value: Int32) -> Int32 { return value }\n\
                unsafe func relay(value: Int32) -> Int32 { return inspect(value) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "call to unsafe function `inspect` requires an `unsafe` marker"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "only unsafe declarations are applicable"
    );
    assert_span_matches(diagnostic.primary().span(), text, "inspect", 1);
}

#[test]
fn a_unique_safe_call_rejects_a_redundant_marker() {
    let text = "func inspect(value: Int32) -> Int32 { return value }\n\
                func main(value: Int32) -> Int32 { return unsafe inspect(value) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "redundant `unsafe` marker on call to `inspect`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this marker does not authorize an unsafe operation"
    );
    assert_span_matches(diagnostic.primary().span(), text, "unsafe", 0);
    assert_eq!(diagnostic.secondary_labels().len(), 1);
}

#[test]
fn memberwise_struct_construction_rejects_a_redundant_marker() {
    let text = "struct Box { let value: Int32 }\n\
                func main(value: Int32) -> Box { return unsafe Box(value: value) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "redundant `unsafe` marker on construction of `Box`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this marker does not authorize an unsafe operation"
    );
    assert_span_matches(diagnostic.primary().span(), text, "unsafe", 0);
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert_eq!(
        diagnostic.secondary_labels()[0].message(),
        "memberwise struct construction is safe"
    );
    assert_span_matches(diagnostic.secondary_labels()[0].span(), text, "Box", 2);
}

// ## Complete Opposite-Class Applicability
//
// Effect diagnostics are valid only after the opposite class survives the same
// inference and conversion work as an ordinary winner. Expected-result
// evidence can therefore either justify the marker repair or refute the
// candidate and preserve the ordinary no-match diagnostic.
//

#[test]
fn opposite_generic_candidates_must_match_the_expected_result_before_effect_diagnosis() {
    for (declarations, call, expected_message, primary_spelling) in [
        (
            "func choose<T>(value: T) -> Bool { return true }\n\
             unsafe func choose<T>(value: T) -> T { return value }\n",
            "choose(value)",
            "call to unsafe function `choose` requires an `unsafe` marker",
            "choose",
        ),
        (
            "unsafe func choose<T>(value: T) -> Bool { return true }\n\
             func choose<T>(value: T) -> T { return value }\n",
            "unsafe choose(value)",
            "redundant `unsafe` marker on call to `choose`",
            "unsafe",
        ),
    ] {
        let text = format!("{declarations}func main(value: Int32) -> Int32 {{ return {call} }}\n");
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(diagnostic.message(), expected_message);
        assert_span_matches(
            diagnostic.primary().span(),
            &text,
            primary_spelling,
            text.match_indices(primary_spelling).count() - 1,
        );
    }
}

#[test]
fn an_incompatible_opposite_result_is_not_misdiagnosed_as_missing_authorization() {
    let text = "unsafe func inspect(value: Int32) -> Bool { return true }\n\
                func main(value: Int32) -> Int32 { return inspect(value) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "no overload of `inspect` accepts this call"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "no declaration matches the arguments and expected result `Int32`"
    );
    assert!(!diagnostic.message().contains("unsafe"));
}

// ## Candidate-Independent And Argument Failures
//
// Label matching precedes candidate worlds, and argument conversion belongs to
// each candidate world. Neither failure becomes an authorization error merely
// because the declaration itself is unsafe.
//

#[test]
fn a_bad_label_is_not_masked_by_a_missing_unsafe_marker() {
    let text = "unsafe func consume(in value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(using: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.message(), "unexpected argument label `using`");
    assert_eq!(
        diagnostic.primary().message(),
        "this argument must use label `in`"
    );
    assert_span_matches(diagnostic.primary().span(), text, "using", 0);
}

#[test]
fn a_bad_argument_type_is_not_masked_by_a_missing_unsafe_marker() {
    let text = "unsafe func consume(value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(true) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "no overload of `consume` accepts these arguments"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "call has no applicable declaration"
    );
    assert!(!diagnostic.message().contains("unsafe"));
}

// ## Public-Boundary Test Support
//
// Fixtures enter through the ordinary parser and semantic checker. Successful
// cases inspect only public HIR and semantic facts; invalid cases inspect the
// public diagnostic collection.
//

fn callable_effects(program: &CheckedProgram, declaration: DeclRef) -> CallableEffects {
    let record = program
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("a selected call should retain its callable signature");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("the callable query should retain a callable signature");
    };
    signature.effects()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let mut expression = statement.expression();
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
            break;
        };
        expression = coercion.operand();
    }
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture function should return one checked direct call");
    };
    call
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("the focused invalid call should produce one diagnostic");
    };
    diagnostic
}

fn assert_span_matches(span: Span, text: &str, spelling: &str, ordinal: usize) {
    let start = text
        .match_indices(spelling)
        .nth(ordinal)
        .map(|(start, _)| start)
        .unwrap_or_else(|| panic!("fixture should contain occurrence {ordinal} of `{spelling}`"));
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}

fn check(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the unsafe direct-call contract fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid unsafe direct-call fixture should be diagnosed")
}
