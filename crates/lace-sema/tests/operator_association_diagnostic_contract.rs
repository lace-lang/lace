//! Black-box diagnostic contracts for infix-operator association.
//!
//! Operator metadata decides a flat sequence's tree before ordinary overload
//! resolution begins. These contracts distinguish errors owned by that
//! association step from valid trees that reach ordinary operator-call
//! overload resolution. In particular, an absent declaration,
//! non-associative chain, or necessary incomparable comparison must be
//! diagnosed at the exact operator occurrences, while independent reductions
//! and explicit grouping must not acquire an association error.

#[path = "support/operator_metadata.rs"]
mod support;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_sema::{check_module, SemanticError};
use lace_source::{SourceManager, Span};

#[test]
fn unknown_operator_diagnoses_the_exact_infix_occurrence() {
    let text = "func unknown(left: Int32, right: Int32) -> Int32 {\n\
                    return left %% right\n\
                }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one unknown occurrence should produce one diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown infix operator `%%`");
    assert_source_extent(diagnostic.primary().span(), text.rfind("%%").unwrap(), "%%");
    assert!(diagnostic.secondary_labels().is_empty());
}

#[test]
fn non_associative_group_diagnoses_both_neighboring_occurrences() {
    let expression = "left ^^ middle %% right";
    let text = format!(
        "precedence Chain {{ associativity: none }}\n\
         infix operator ^^ : Chain\n\
         infix operator %% : Chain\n\
         func compare(left: Int32, middle: Int32, right: Int32) -> Int32 {{\n\
             return {expression}\n\
         }}\n"
    );

    assert_relation_diagnostic(
        &text,
        expression,
        "precedence group `Chain` is non-associative",
        "^^",
        "%%",
    );
}

#[test]
fn incomparable_groups_diagnose_both_neighboring_occurrences() {
    let expression = "left ^^ middle %% right";
    let text = format!(
        "precedence Left {{}}\n\
         precedence Right {{}}\n\
         infix operator ^^ : Left\n\
         infix operator %% : Right\n\
         func combine(left: Int32, middle: Int32, right: Int32) -> Int32 {{\n\
             return {expression}\n\
         }}\n"
    );

    assert_relation_diagnostic(
        &text,
        expression,
        "operators `^^` and `%%` have incomparable precedence",
        "^^",
        "%%",
    );
}

#[test]
fn duplicate_metadata_remains_the_only_error_when_its_spelling_is_used() {
    let text = "precedence Chain {}\n\
                infix operator %% : Chain\n\
                infix operator %% : Chain\n\
                func use(left: Int32, right: Int32) -> Int32 {\n\
                    return left %% right\n\
                }\n";
    let error = check_error(text);

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["duplicate infix operator metadata `%%`"],
        "metadata sealing must suppress use-site association and overload cascades"
    );
}

#[test]
fn cyclic_metadata_remains_the_only_error_when_its_spelling_is_used() {
    let text = "precedence Left { higher_than: Right }\n\
                precedence Right { higher_than: Left }\n\
                infix operator ^^ : Left\n\
                func use(left: Int32, right: Int32) -> Int32 {\n\
                    return left ^^ right\n\
                }\n";
    let error = check_error(text);

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["precedence relationships form a cycle"],
        "a poisoned precedence graph must suppress use-site association and overload cascades"
    );
}

#[test]
fn incomparable_independent_high_sides_reach_operator_overload_resolution() {
    let text = "precedence A { higher_than: B }\n\
                precedence B {}\n\
                precedence C { higher_than: B }\n\
                infix operator ^^ : A\n\
                infix operator %% : B\n\
                infix operator &&& : C\n\
                func combine(a: Int32, b: Int32, c: Int32, d: Int32) -> Int32 {\n\
                    return a ^^ b %% c &&& d\n\
                }\n";

    assert_only_operator_overload_diagnostic(text);
}

#[test]
fn either_explicit_parenthesization_avoids_an_incomparable_comparison() {
    for expression in ["(a ^^ b) %% c", "a ^^ (b %% c)"] {
        let text = format!(
            "precedence Left {{}}\n\
             precedence Right {{}}\n\
             infix operator ^^ : Left\n\
             infix operator %% : Right\n\
             func grouped(a: Int32, b: Int32, c: Int32) -> Int32 {{\n\
                 return {expression}\n\
             }}\n"
        );

        assert_only_operator_overload_diagnostic(&text);
    }
}

#[test]
fn transitive_and_same_group_associations_reach_operator_overload_resolution() {
    let transitive = "precedence High { higher_than: Middle }\n\
                      precedence Middle { higher_than: Low }\n\
                      precedence Low {}\n\
                      infix operator ^^ : High\n\
                      infix operator %% : Low\n\
                      func transitive(a: Int32, b: Int32, c: Int32) -> Int32 {\n\
                          return a %% b ^^ c\n\
                      }\n";
    assert_only_operator_overload_diagnostic(transitive);

    for associativity in ["left", "right"] {
        let text = format!(
            "precedence Chain {{ associativity: {associativity} }}\n\
             infix operator ^^ : Chain\n\
             infix operator %% : Chain\n\
             func chain(a: Int32, b: Int32, c: Int32) -> Int32 {{\n\
                 return a ^^ b %% c\n\
             }}\n"
        );

        assert_only_operator_overload_diagnostic(&text);
    }
}

/// Checks the diagnostic whose decision requires comparing two occurrences.
///
/// Association reports the later operator as the primary conflict and retains
/// the earlier neighbor as secondary context. Computing both offsets inside
/// the expression avoids accidentally matching the same spellings in metadata
/// declarations above the use site.
fn assert_relation_diagnostic(
    text: &str,
    expression: &str,
    expected_message: &str,
    left_operator: &str,
    right_operator: &str,
) {
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one invalid neighboring relation should produce one diagnostic");
    };
    assert_eq!(diagnostic.message(), expected_message);

    let expression_start = text.rfind(expression).unwrap();
    let left_start = expression_start + expression.find(left_operator).unwrap();
    let right_start = expression_start + expression.find(right_operator).unwrap();
    assert_source_extent(diagnostic.primary().span(), right_start, right_operator);
    let [left_occurrence] = diagnostic.secondary_labels() else {
        panic!("the relation diagnostic should retain the earlier operator occurrence");
    };
    assert_source_extent(left_occurrence.span(), left_start, left_operator);
}

/// Proves that a valid association reached ordinary overload resolution.
///
/// Each fixture omits operator functions on purpose. A valid identity-bearing
/// tree therefore produces one no-applicable-overload diagnostic for its root
/// call rather than an association error or an implementation staging error.
fn assert_only_operator_overload_diagnostic(text: &str) {
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("a valid tree without functions should produce one overload diagnostic")
    };
    assert!(
        diagnostic.message().starts_with("no overload of `"),
        "a valid tree must reach ordinary overload resolution: {diagnostic:?}"
    );
}

fn assert_source_extent(span: Span, expected_start: usize, expected_text: &str) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_text.len());
}

fn check_error(text: &str) -> SemanticError {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let module = support::parse_module(
        &mut sources,
        "operator-association-diagnostic-contract.lace",
        text,
    );

    check_module(KernelSyntaxInput::new(kernel.module()), &module)
        .expect_err("the contract source should stop at a semantic diagnostic")
}
