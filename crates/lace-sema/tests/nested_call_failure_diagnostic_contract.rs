//! Black-box diagnostics for failures discovered inside speculative call trees.
//!
//! An outer overload candidate may be the only context that gives a nested
//! call a ground expected type. The nested call must not emit while that outer
//! interpretation remains speculative, but discarding its failure entirely
//! replaces a precise inner diagnostic with a vague complaint at the outer
//! call. These contracts require terminal resolution to restore one intrinsic
//! nested cause only when the failed outer interpretations agree on that cause.
//! Competing causes retain the enclosing diagnostic instead of acquiring a
//! declaration-order preference.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{check_module, SemanticError};
use lace_source::Span;

#[test]
fn a_unique_outer_endpoint_restores_its_nested_ambiguity_at_the_nested_call() {
    let text = "func produce(value: Int32) -> Bool { return true }\n\
                func produce<T>(value: T) -> Bool { return false }\n\
                func consume(value input: Bool) -> Bool { return input }\n\
                func consume(other input: Int32) -> Bool { return false }\n\
                func caller(value: Int32) -> Bool { return consume(value: produce(value)) }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one intrinsic nested ambiguity should produce one diagnostic");
    };

    assert_eq!(diagnostic.message(), "call to `produce` is ambiguous");
    assert_eq!(
        diagnostic.primary().message(),
        "more than one declaration accepts these arguments"
    );
    assert_eq!(
        diagnostic.secondary_labels().len(),
        2,
        "the recovered ambiguity should retain both viable declarations",
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("produce(value)").unwrap(),
        "produce(value)",
    );
}

#[test]
fn a_unique_outer_endpoint_restores_its_nested_no_applicable_diagnostic() {
    let text = "func produce() -> Int32 { return 0 }\n\
                func produce() -> Unit { return () }\n\
                func consume(value input: Bool) -> Bool { return input }\n\
                func consume(other input: Int32) -> Bool { return false }\n\
                func caller() -> Bool { return consume(value: produce()) }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one intrinsic nested failure should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `produce` accepts this call"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "no declaration matches the arguments and expected result `Bool`"
    );
    assert_eq!(
        diagnostic.secondary_labels().len(),
        2,
        "the recovered failure should retain both candidate rejections",
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("produce()").unwrap(),
        "produce()",
    );
}

#[test]
fn an_ordinary_outer_failure_prevents_a_nested_receipt_from_winning() {
    let text = "func produce() -> Int32 { return 0 }\n\
                func produce() -> Unit { return () }\n\
                func consume(value: Bool) -> Bool { return value }\n\
                func consume(value: Unit) -> Int32 { return 0 }\n\
                func caller() -> Bool { return consume(produce()) }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("a nested cause competing with an ordinary rejection should stay enclosed");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `consume` accepts this call"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("consume(produce())").unwrap(),
        "consume(produce())",
    );
}

#[test]
fn unanimous_provenance_reaches_the_deepest_failed_call() {
    let text = "func source() -> Int32 { return 0 }\n\
                func source() -> Unit { return () }\n\
                func middle(value input: Bool) -> Bool { return input }\n\
                func middle(other input: Int32) -> Bool { return false }\n\
                func outer(value input: Bool) -> Bool { return input }\n\
                func outer(other input: Int32) -> Bool { return false }\n\
                func caller() -> Bool { return outer(value: middle(value: source())) }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one unanimous failure should cross every enclosing candidate boundary");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `source` accepts this call"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("source()").unwrap(),
        "source()",
    );
}

#[test]
fn competing_nested_failures_do_not_gain_a_declaration_order_preference() {
    for declarations in [
        "func consume(value: Bool) -> Bool { return value }\n\
         func consume(value: Unit) -> Bool { return false }\n",
        "func consume(value: Unit) -> Bool { return false }\n\
         func consume(value: Bool) -> Bool { return value }\n",
    ] {
        let text = format!(
            "func produce() -> Int32 {{ return 0 }}\n\
             func produce() -> Tuple<Int32, Int32> {{ return (0, 0) }}\n\
             {declarations}\
             func caller() -> Bool {{ return consume(produce()) }}\n"
        );
        let error = check_error(&text);
        let [diagnostic] = error.diagnostics() else {
            panic!(
                "competing nested causes should produce one enclosing diagnostic: {:?}",
                error
                    .diagnostics()
                    .iter()
                    .map(|diagnostic| diagnostic.message())
                    .collect::<Vec<_>>()
            );
        };

        assert_eq!(
            diagnostic.message(),
            "no overload of `consume` accepts these arguments"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "call has no applicable declaration"
        );
        assert_source_extent(
            diagnostic.primary().span(),
            text.rfind("consume(produce())").unwrap(),
            "consume(produce())",
        );
    }
}

#[test]
fn a_successful_outer_interpretation_suppresses_a_failed_sibling_receipt() {
    let text = "func produce() -> Bool { return true }\n\
                func produce() -> Unit { return () }\n\
                func consume(value: Int32) -> Bool { return false }\n\
                func consume(value: Bool) -> Bool { return value }\n\
                func caller() -> Bool { return consume(produce()) }\n";
    let module = StandardKernelModule::parse(file!(), text);

    check_module(module.kernel_input(), module.module())
        .expect("the successful Bool interpretation must suppress the failed Int32 receipt");
}

/// Checks a kernel-only fixture whose one terminal call tree is invalid.
fn check_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the nested-call diagnostic fixture should be rejected")
}

fn assert_source_extent(span: Span, expected_start: usize, expected_text: &str) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_text.len());
}
