//! Primitive-role failure contracts for the trusted compiler-kernel input.
//!
//! The inventory contains primitive, structural-family, and callable roles
//! before semantic bootstrap begins. A malformed primitive claim must therefore
//! produce only kernel-owned diagnostics, never errors derived from a partial
//! registry or from user code that checking should not yet inspect.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{check_module, KernelSyntaxInput, EMBEDDED_KERNEL_SOURCE};
use lace_source::{SourceID, SourceManager};

const UNIT: &str = "kernel(unit_type) type Unit;\n";
const INT32: &str = "kernel(int32_type) type Int32;\n";

#[test]
fn missing_role_short_circuits_before_user_semantics() {
    let source = EMBEDDED_KERNEL_SOURCE.replace(UNIT, "");
    let error = check(&source, "func broken() -> Mystery { return unknown }\n");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "only the missing kernel role should diagnose, got {:?}",
            error.diagnostics()
        );
    };

    assert_eq!(
        diagnostic.message(),
        "missing compiler-kernel role `unit_type`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the compiler-owned kernel must claim `unit_type` exactly once"
    );
}

#[test]
fn unknown_role_is_rejected_and_does_not_stand_in_for_a_missing_role() {
    let source = EMBEDDED_KERNEL_SOURCE.replace(INT32, "kernel(int33_type) type Int32;\n");
    let error = check(&source, "");

    assert_eq!(error.diagnostics().len(), 2);
    assert_eq!(
        error.diagnostics()[0].message(),
        "unknown compiler-kernel role `int33_type`"
    );
    assert_eq!(
        error.diagnostics()[1].message(),
        "missing compiler-kernel role `int32_type`"
    );
}

#[test]
fn duplicate_role_points_back_to_the_first_claim() {
    let source = format!("{EMBEDDED_KERNEL_SOURCE}{INT32}");
    let (error, kernel_source_id) = check_with_source_id(&source, "");
    let [diagnostic] = error.diagnostics() else {
        panic!("the duplicate should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate compiler-kernel role `int32_type`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert_eq!(
        diagnostic.secondary_labels()[0].message(),
        "the first claim for this role is here"
    );
    assert_eq!(
        diagnostic.secondary_labels()[0].span().start().offset(),
        source.find("int32_type").unwrap()
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.rfind("int32_type").unwrap()
    );
}

#[test]
fn a_primitive_role_requires_its_exact_kind_and_declaration_name() {
    let wrong_kind =
        EMBEDDED_KERNEL_SOURCE.replace(INT32, "kernel(int32_type) func Int32() -> Int32;\n");
    let (error, kernel_source_id) = check_with_source_id(&wrong_kind, "");
    let [diagnostic] = error.diagnostics() else {
        panic!("the wrong declaration kind should diagnose once");
    };
    assert_eq!(
        diagnostic.message(),
        "compiler-kernel role `int32_type` requires a type declaration"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        wrong_kind.find("func Int32").unwrap()
    );
    let [role_label] = diagnostic.secondary_labels() else {
        panic!("the wrong kind should point back to its role claim");
    };
    assert_eq!(
        role_label.message(),
        "this primitive role requires `type` syntax"
    );
    assert_eq!(role_label.span().source_id(), kernel_source_id);
    assert_eq!(
        role_label.span().start().offset(),
        wrong_kind.rfind("int32_type").unwrap()
    );

    let wrong_name = EMBEDDED_KERNEL_SOURCE.replace(INT32, "kernel(int32_type) type Word;\n");
    let (error, kernel_source_id) = check_with_source_id(&wrong_name, "");
    let [diagnostic] = error.diagnostics() else {
        panic!("the wrong declaration name should diagnose once");
    };
    assert_eq!(
        diagnostic.message(),
        "compiler-kernel role `int32_type` must declare `Int32`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        wrong_name.find("Word").unwrap()
    );
    let [role_label] = diagnostic.secondary_labels() else {
        panic!("the wrong name should point back to its role claim");
    };
    assert_eq!(
        role_label.message(),
        "this role fixes the primitive declaration name"
    );
    assert_eq!(role_label.span().source_id(), kernel_source_id);
    assert_eq!(
        role_label.span().start().offset(),
        wrong_name.rfind("int32_type").unwrap()
    );
}

#[test]
fn ordinary_declarations_are_not_silently_ignored() {
    let source = format!("{EMBEDDED_KERNEL_SOURCE}func helper() -> Unit {{}}\n");
    let (error, kernel_source_id) = check_with_source_id(&source, "");

    let [diagnostic] = error.diagnostics() else {
        panic!("the ordinary declaration should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "compiler kernel contains an ordinary declaration"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "only `kernel(role)` declarations are allowed in compiler-owned kernel source"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("func helper").unwrap()
    );
}

fn check(kernel_source: &str, user_source: &str) -> lace_sema::SemanticError {
    check_with_source_id(kernel_source, user_source).0
}

fn check_with_source_id(
    kernel_source: &str,
    user_source: &str,
) -> (lace_sema::SemanticError, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(&mut sources, "<test-kernel>", kernel_source)
        .expect("the malformed semantic-kernel fixture should still parse");
    let kernel_source_id = kernel.source_id();
    let user = parse_plain_module(&mut sources, "kernel-diagnostic-user.lace", user_source)
        .expect("the user fixture should parse in the same source manager");
    let error = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect_err("the malformed trusted kernel must fail before checking user source");

    (error, kernel_source_id)
}
