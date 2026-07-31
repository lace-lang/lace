//! Black-box diagnostics for infix applications that reach overload checking.
//!
//! A visible operator declaration decides that a symbolic occurrence is valid
//! syntax and supplies its stable identity; it does not guarantee a callable
//! implementation. Once association succeeds, candidate rejection and
//! ambiguity use the same diagnostics as ordinary two-argument calls. These
//! contracts also make association final: overload failure never retries a
//! different expression tree.

#[path = "support/operator_metadata.rs"]
mod support;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, ModuleSyntaxInput, PreludeSyntaxInput,
    SemanticError, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{SourceManager, Span};

#[test]
fn metadata_without_an_applicable_function_uses_the_ordinary_overload_diagnostic() {
    let text = "precedence Comparison {}\n\
                infix operator %% : Comparison\n\
                func compare(left: Int32, right: Int32) -> Int32 { return left %% right }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one implementation-less operator use should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `%%` accepts these arguments"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("left %% right").unwrap(),
        "left %% right",
    );
}

#[test]
fn bodyless_interface_requirements_are_not_executable_operator_candidates() {
    let text = "precedence Comparison {}\n\
                infix operator %% : Comparison\n\
                interface Comparable {\n\
                    infix func %%(this, right: This) -> This\n\
                }\n\
                func compare(left: Int32, right: Int32) -> Int32 { return left %% right }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("a bodyless operator contract should not become an executable candidate");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `%%` accepts these arguments"
    );
    assert!(
        diagnostic.secondary_labels().is_empty(),
        "a bodyless requirement must not be reported as a rejected function candidate"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("left %% right").unwrap(),
        "left %% right",
    );
}

#[test]
fn opposing_operand_conversions_are_ambiguous_in_either_declaration_order() {
    for declarations in [
        "infix func <+>(left: Int32, right: Int) -> Int32 { return left }\n\
         infix func <+>(left: Int, right: Int32) -> Int32 { return right }\n",
        "infix func <+>(left: Int, right: Int32) -> Int32 { return right }\n\
         infix func <+>(left: Int32, right: Int) -> Int32 { return left }\n",
    ] {
        let text = format!(
            "precedence Choice {{}}\n\
             infix operator <+> : Choice\n\
             {declarations}\
             func choose(left: Int32, right: Int32) -> Int32 {{ return left <+> right }}\n"
        );
        let error = check_error_with_embedded_prelude(&text);
        let [diagnostic] = error.diagnostics() else {
            panic!("the Pareto tie should produce one focused ambiguity diagnostic");
        };

        assert_eq!(diagnostic.message(), "call to `<+>` is ambiguous");
        assert_eq!(
            diagnostic.primary().message(),
            "more than one declaration accepts these arguments"
        );
        let [ordering_note, first_candidate, second_candidate] = diagnostic.notes() else {
            panic!("ambiguity should explain both candidates' conversion vectors");
        };
        assert_eq!(
            ordering_note.message(),
            "no candidate is better on every available conversion criterion"
        );
        let evidence = [first_candidate.message(), second_candidate.message()];
        assert!(evidence.iter().any(|message| {
            message.ends_with(
                "argument 1 uses identity; argument 2 uses user-defined conversion; result uses identity",
            )
        }));
        assert!(evidence.iter().any(|message| {
            message.ends_with(
                "argument 1 uses user-defined conversion; argument 2 uses identity; result uses identity",
            )
        }));
    }
}

#[test]
fn nested_overloaded_calls_preserve_outer_context_as_an_indeterminate_boundary() {
    let text = "func minimum() -> Int32 { return (0 - 2147483647) - 1 }\n";
    let error = check_error_with_embedded_prelude(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("the unresolved recursive context should produce one diagnostic");
    };

    // the external tracker will replace this conservative boundary with
    // candidate-isolated expected-type propagation. Until then, rejecting the
    // expression is preferable to eagerly defaulting the inner subtraction to
    // Int and silently discarding the enclosing Int32 expectation.
    assert_eq!(
        diagnostic.message(),
        "overload resolution for `-` needs more argument information"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "at least one candidate remains indeterminate"
    );
    assert_source_extent(diagnostic.primary().span(), text.rfind("- 1").unwrap(), "-");
}

#[test]
fn an_inapplicable_precedence_mandated_tree_is_never_reassociated() {
    let text = "precedence Tight { higher_than: Loose }\n\
                precedence Loose {}\n\
                infix operator ** : Tight\n\
                infix operator ++ : Loose\n\
                func type_value<T: Type>() -> Type { return T }\n\
                infix func ++(left: Int32, right: Int32) -> Type { return type_value<Int32>() }\n\
                infix func **(left: Type, right: Bool) -> Int32 { return 0 }\n\
                func combine(left: Int32, middle: Int32, right: Bool) -> Int32 {\n\
                    return left ++ middle ** right\n\
                }\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "the precedence-mandated inner call should produce one diagnostic, got {:?}",
            error
                .diagnostics()
                .iter()
                .map(|diagnostic| diagnostic.message())
                .collect::<Vec<_>>()
        );
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `**` accepts these arguments",
        "the alternative `(left ++ middle) ** right` is applicable, but types must not change association"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        text.rfind("left ++ middle ** right").unwrap() + "left ++ ".len(),
        "middle ** right",
    );
}

/// Checks a kernel-only fixture that is expected to fail semantically.
fn check_error(text: &str) -> SemanticError {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let module =
        support::parse_module(&mut sources, "operator-call-diagnostic-contract.lace", text);

    check_module(KernelSyntaxInput::new(kernel.module()), &module)
        .expect_err("the operator diagnostic fixture should be rejected")
}

/// Supplies the production prelude so ordinary user conversions are visible.
fn check_error_with_embedded_prelude(text: &str) -> SemanticError {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = support::parse_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    );
    let module = support::parse_module(
        &mut sources,
        "operator-call-conversion-diagnostic-contract.lace",
        text,
    );

    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &module)],
        &[],
        &[],
    )
    .expect_err("the ambiguous operator conversion fixture should be rejected")
}

fn assert_source_extent(span: Span, expected_start: usize, expected_text: &str) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_text.len());
}
