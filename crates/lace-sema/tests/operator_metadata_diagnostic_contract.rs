//! Black-box diagnostics and cascade suppression for invalid metadata graphs.
//!
//! These contracts distinguish independent root errors from declarations that
//! become unusable only because they depend on invalid metadata. The latter
//! must not produce redundant follow-on diagnostics.

#[path = "support/operator_metadata.rs"]
mod support;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_sema::{check_module, SemanticError};
use lace_source::SourceManager;

#[test]
fn independently_invalid_callable_arities_are_both_reported() {
    assert_messages(
        "precedence Addition {}\n\
         infix operator + : Addition\n\
         infix func +(only: Int32) -> Int32 { return only }\n\
         infix func +(a: Int32, b: Int32, c: Int32) -> Int32 { return a }\n",
        &[
            "infix operator function must declare exactly two operands",
            "infix operator function must declare exactly two operands",
        ],
    );
}

#[test]
fn unknown_operator_metadata_is_distinct_from_callable_arity() {
    assert_messages(
        "infix func **(left: Int32, right: Int32) -> Int32 { return left }\n",
        &["unknown infix operator `**`"],
    );
    assert_messages(
        "infix func **(only: Int32) -> Int32 { return only }\n",
        &[
            "unknown infix operator `**`",
            "infix operator function must declare exactly two operands",
        ],
    );
}

#[test]
fn duplicate_associativity_is_diagnosed_even_when_values_agree() {
    assert_messages(
        "precedence Addition {\n\
             associativity: left;\n\
             associativity: left\n\
         }\n",
        &["precedence group `Addition` has multiple associativity clauses"],
    );
    assert_messages(
        "precedence Addition {\n\
             associativity: left;\n\
             associativity: right\n\
         }\n",
        &["precedence group `Addition` has multiple associativity clauses"],
    );
}

#[test]
fn distinct_local_declarations_with_the_same_group_name_are_not_redeclarations() {
    let text = "precedence Addition {}\n\
                precedence Addition {}\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("two distinct same-name groups should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate precedence group `Addition`"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        text.match_indices("Addition").nth(1).unwrap().0
    );
    let [first_provider] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first provider");
    };
    assert_eq!(
        first_provider.span().start().offset(),
        text.find("Addition").unwrap()
    );

    assert_messages(
        "precedence Addition {}\n\
         precedence Addition {}\n\
         infix operator + : Addition\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        &["duplicate precedence group `Addition`"],
    );
}

#[test]
fn self_edges_and_two_and_three_group_cycles_have_focused_graph_diagnostics() {
    let self_edge_text = "precedence Recursive { higher_than: Recursive }\n";
    let self_edge = check_error(self_edge_text);
    let [diagnostic] = self_edge.diagnostics() else {
        panic!("one self-edge should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "precedence group `Recursive` cannot relate to itself"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        self_edge_text.match_indices("Recursive").nth(1).unwrap().0
    );

    let cycle_text = "precedence A { higher_than: B }\n\
                      precedence B { higher_than: C }\n\
                      precedence C { higher_than: A }\n";
    let cycle = check_error(cycle_text);
    let [diagnostic] = cycle.diagnostics() else {
        panic!("one strongly connected component should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "precedence relationships form a cycle"
    );
    assert_eq!(
        diagnostic.secondary_labels().len(),
        5,
        "the diagnostic should label two other groups and all three contributing edges"
    );

    assert_messages(
        "precedence A { higher_than: B }\n\
         precedence B { higher_than: A }\n",
        &["precedence relationships form a cycle"],
    );
}

#[test]
fn poisoned_groups_suppress_dependent_operator_and_callable_cascades() {
    assert_messages(
        "precedence Addition { higher_than: Missing }\n\
         infix operator + : Addition\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        &["unknown precedence group `Missing`"],
    );
    assert_messages(
        "precedence A { higher_than: B }\n\
         precedence B { higher_than: A }\n\
         infix operator + : A\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        &["precedence relationships form a cycle"],
    );
}

#[test]
fn poisoned_operator_declarations_suppress_missing_callable_metadata_cascades() {
    assert_messages(
        "precedence Addition {}\n\
         infix operator + : Addition\n\
         infix operator + : Addition\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        &["duplicate infix operator metadata `+`"],
    );
    assert_messages(
        "infix operator + : Missing\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        &["unknown precedence group `Missing`"],
    );
}

#[test]
fn metadata_declarations_inside_implementations_are_rejected_at_their_owner_boundary() {
    assert_messages(
        "implement Int32 {\n\
             precedence Local {}\n\
             infix operator + : Local\n\
         }\n",
        &[
            "operator metadata must be declared at provider level",
            "operator metadata must be declared at provider level",
        ],
    );
}

fn assert_messages(text: &str, expected: &[&str]) {
    let error = check_error(text);
    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        expected
    );
}

fn check_error(text: &str) -> SemanticError {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let module = support::parse_module(
        &mut sources,
        "operator-metadata-diagnostic-contract.lace",
        text,
    );
    check_module(KernelSyntaxInput::new(kernel.module()), &module)
        .expect_err("invalid operator metadata should fail semantic checking")
}
