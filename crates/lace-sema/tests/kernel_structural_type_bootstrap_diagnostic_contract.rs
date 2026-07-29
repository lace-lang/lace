//! Structural-family failure contracts for trusted compiler-kernel input.
//!
//! A malformed `tuple_type` claim occupies its role while being diagnosed, so
//! callers receive one focused structural error instead of a derived missing
//! role or a partially bootstrapped semantic program.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{check_module, KernelSyntaxInput, EMBEDDED_KERNEL_SOURCE};
use lace_source::{SourceID, SourceManager};

const TUPLE: &str = "kernel(tuple_type) type Tuple;\n";

#[test]
fn the_tuple_role_is_required() {
    let source = EMBEDDED_KERNEL_SOURCE.replace(TUPLE, "");
    let error = check(&source);
    let [diagnostic] = error.diagnostics() else {
        panic!("only the missing tuple role should diagnose");
    };

    assert_eq!(
        diagnostic.message(),
        "missing compiler-kernel role `tuple_type`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the compiler-owned kernel must claim `tuple_type` exactly once"
    );
}

#[test]
fn the_tuple_role_may_be_claimed_only_once() {
    let source = format!("{EMBEDDED_KERNEL_SOURCE}{TUPLE}");
    let (error, kernel_source_id) = check_with_source_id(&source);
    let [diagnostic] = error.diagnostics() else {
        panic!("the duplicate tuple role should diagnose once");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate compiler-kernel role `tuple_type`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    let [first_claim] = diagnostic.secondary_labels() else {
        panic!("the duplicate should point back to the first claim");
    };
    assert_eq!(
        first_claim.message(),
        "the first claim for this role is here"
    );
    assert_eq!(
        first_claim.span().start().offset(),
        source.find("tuple_type").unwrap()
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.rfind("tuple_type").unwrap()
    );
}

#[test]
fn the_tuple_role_requires_type_syntax() {
    let source =
        EMBEDDED_KERNEL_SOURCE.replace(TUPLE, "kernel(tuple_type) func Tuple() -> Unit;\n");
    let (error, kernel_source_id) = check_with_source_id(&source);
    let [diagnostic] = error.diagnostics() else {
        panic!("the wrong tuple declaration kind should diagnose once");
    };

    assert_eq!(
        diagnostic.message(),
        "compiler-kernel role `tuple_type` requires a type declaration"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("func Tuple").unwrap()
    );
    let [role_label] = diagnostic.secondary_labels() else {
        panic!("the wrong kind should point back to its role claim");
    };
    assert_eq!(
        role_label.message(),
        "this structural type role requires `type` syntax"
    );
}

#[test]
fn the_tuple_role_requires_the_exact_tuple_name() {
    let source = EMBEDDED_KERNEL_SOURCE.replace(TUPLE, "kernel(tuple_type) type Product;\n");
    let (error, kernel_source_id) = check_with_source_id(&source);
    let [diagnostic] = error.diagnostics() else {
        panic!("the wrong tuple declaration name should diagnose once");
    };

    assert_eq!(
        diagnostic.message(),
        "compiler-kernel role `tuple_type` must declare `Tuple`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Product").unwrap()
    );
    let [role_label] = diagnostic.secondary_labels() else {
        panic!("the wrong name should point back to its role claim");
    };
    assert_eq!(
        role_label.message(),
        "this role fixes the structural type declaration name"
    );
}

fn check(kernel_source: &str) -> lace_sema::SemanticError {
    check_with_source_id(kernel_source).0
}

fn check_with_source_id(kernel_source: &str) -> (lace_sema::SemanticError, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(&mut sources, "<test-kernel>", kernel_source)
        .expect("the malformed structural-kernel fixture should still parse");
    let kernel_source_id = kernel.source_id();
    let user = parse_plain_module(&mut sources, "empty-user.lace", "")
        .expect("the empty user fixture should parse");
    let error = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect_err("a malformed structural role must prevent kernel publication");

    (error, kernel_source_id)
}
