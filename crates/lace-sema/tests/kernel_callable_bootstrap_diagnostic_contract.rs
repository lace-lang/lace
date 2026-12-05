//! Failure contracts for source-backed compiler-kernel callables.
//!
//! Callable claims first participate in the trusted kernel's complete role
//! inventory, then their types are resolved only after primitive bootstrap.
//! Either gate must fail atomically: diagnostics point into kernel source and
//! semantic checking never proceeds into the prelude or user module.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{check_module, KernelSyntaxInput};
use lace_source::{SourceID, SourceManager};

const ADD: &str = "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
const COMPLETE_KERNEL: &str = concat!(
    "kernel(type_type) type Type;\n",
    "kernel(unit_type) type Unit;\n",
    "kernel(bool_type) type Bool;\n",
    "kernel(int_type) type Int;\n",
    "kernel(int32_type) type Int32;\n",
    "kernel(tuple_type) type Tuple;\n",
    "kernel(widen_int32_to_int) func __lace_widen_int32_to_int(value: Int32) -> Int;\n",
    "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_subtract_int32) func __lace_checked_subtract_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_multiply_int32) func __lace_checked_multiply_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_divide_int32) func __lace_checked_divide_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(checked_remainder_int32) func __lace_checked_remainder_int32(left: Int32, right: Int32) -> Int32;\n",
    "kernel(signed_less_than_int32) func __lace_signed_less_than_int32(left: Int32, right: Int32) -> Bool;\n",
    "kernel(checked_add_int) func __lace_checked_add_int(left: Int, right: Int) -> Int;\n",
    "kernel(checked_subtract_int) func __lace_checked_subtract_int(left: Int, right: Int) -> Int;\n",
    "kernel(signed_less_than_int) func __lace_signed_less_than_int(left: Int, right: Int) -> Bool;\n",
    "kernel(trap) func __lace_trap() -> Unit;\n",
    "kernel(checked_multiply_int) func __lace_checked_multiply_int(left: Int, right: Int) -> Int;\n",
);

#[test]
fn missing_callable_role_short_circuits_before_user_semantics() {
    let source = COMPLETE_KERNEL.replace(ADD, "");
    let (error, kernel_source_id) = check(&source, "func broken() -> Mystery { return unknown }\n");
    let [diagnostic] = error.diagnostics() else {
        panic!("only the missing callable role should diagnose");
    };

    assert_eq!(
        diagnostic.message(),
        "missing compiler-kernel role `checked_add_int32`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().message(),
        "the compiler-owned kernel must claim `checked_add_int32` exactly once"
    );
}

#[test]
fn duplicate_callable_role_points_back_to_the_first_claim() {
    let source = format!("{COMPLETE_KERNEL}{ADD}");
    let (error, kernel_source_id) = check(&source, "");
    let [diagnostic] = error.diagnostics() else {
        panic!("the duplicate callable role should diagnose once");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate compiler-kernel role `checked_add_int32`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.rfind("kernel(checked_add_int32)").unwrap() + "kernel(".len()
    );
    let [first_claim] = diagnostic.secondary_labels() else {
        panic!("the duplicate should retain the first role claim");
    };
    assert_eq!(
        first_claim.message(),
        "the first claim for this role is here"
    );
    assert_eq!(
        first_claim.span().start().offset(),
        source.find("checked_add_int32").unwrap()
    );
}

#[test]
fn unknown_callable_role_is_rejected_and_cannot_replace_the_required_role() {
    let source = COMPLETE_KERNEL.replace("checked_add_int32", "checked_add_int33");
    let (error, kernel_source_id) = check(&source, "");
    assert_eq!(error.diagnostics().len(), 2);
    assert_eq!(
        error.diagnostics()[0].message(),
        "unknown compiler-kernel role `checked_add_int33`"
    );
    assert_eq!(
        error.diagnostics()[0].primary().span().source_id(),
        kernel_source_id
    );
    assert_eq!(
        error.diagnostics()[0].primary().span().start().offset(),
        source.find("checked_add_int33").unwrap()
    );
    assert_eq!(
        error.diagnostics()[1].message(),
        "missing compiler-kernel role `checked_add_int32`"
    );
}

#[test]
fn callable_role_requires_its_exact_declaration_kind_and_name() {
    let wrong_kind = COMPLETE_KERNEL.replace(
        ADD,
        "kernel(checked_add_int32) type __lace_checked_add_int32;\n",
    );
    assert_contract_diagnostic(
        &wrong_kind,
        "compiler-kernel role `checked_add_int32` requires a function declaration",
        "type __lace_checked_add_int32",
        "checked_add_int32",
        "this intrinsic role requires `func` syntax",
    );

    let wrong_name = COMPLETE_KERNEL.replace(
        "func __lace_checked_add_int32",
        "func __lace_impostor_add_int32",
    );
    assert_contract_diagnostic(
        &wrong_name,
        "compiler-kernel role `checked_add_int32` must declare `__lace_checked_add_int32`",
        "__lace_impostor_add_int32",
        "checked_add_int32",
        "this role fixes the intrinsic declaration name",
    );
}

#[test]
fn callable_role_requires_exact_arity_labels_and_annotations() {
    let wrong_arity = COMPLETE_KERNEL.replacen(
        "(left: Int32, right: Int32) -> Int32;\n",
        "(left: Int32) -> Int32;\n",
        1,
    );
    assert_contract_diagnostic(
        &wrong_arity,
        "compiler-kernel role `checked_add_int32` requires 2 parameters",
        "(left: Int32)",
        "checked_add_int32",
        "this role fixes the intrinsic callable signature",
    );

    let wrong_label = COMPLETE_KERNEL.replace(
        "__lace_checked_add_int32(left: Int32",
        "__lace_checked_add_int32(in left: Int32",
    );
    assert_contract_diagnostic(
        &wrong_label,
        "compiler-kernel role `checked_add_int32` parameter 1 must be unlabeled",
        "in left",
        "checked_add_int32",
        "this role fixes the intrinsic callable signature",
    );

    let missing_annotation = COMPLETE_KERNEL.replace(
        "__lace_checked_add_int32(left: Int32",
        "__lace_checked_add_int32(this",
    );
    assert_contract_diagnostic(
        &missing_annotation,
        "compiler-kernel role `checked_add_int32` parameter 1 must declare a type",
        "this",
        "checked_add_int32",
        "this role fixes the intrinsic callable signature",
    );
}

#[test]
fn callable_parameters_require_distinct_internal_names() {
    let source = COMPLETE_KERNEL.replace(
        "__lace_checked_add_int32(left: Int32, right: Int32)",
        "__lace_checked_add_int32(left: Int32, left: Int32)",
    );
    let (error, kernel_source_id) = check(&source, "");
    let [diagnostic] = error.diagnostics() else {
        panic!("one repeated internal name should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate internal parameter name `left`"
    );
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    assert_eq!(
        diagnostic.primary().message(),
        "this internal name is repeated"
    );
    let declaration_start = source.find("__lace_checked_add_int32").unwrap();
    let first_name =
        declaration_start + source[declaration_start..].find("(left").unwrap() + "(".len();
    let repeated_name =
        declaration_start + source[declaration_start..].find(", left").unwrap() + ", ".len();
    assert_eq!(diagnostic.primary().span().start().offset(), repeated_name);
    let [first_declaration] = diagnostic.secondary_labels() else {
        panic!("the repeated name should point back to its first declaration");
    };
    assert_eq!(first_declaration.message(), "first declared here");
    assert_eq!(first_declaration.span().source_id(), kernel_source_id);
    assert_eq!(first_declaration.span().start().offset(), first_name);
}

#[test]
fn callable_types_are_resolved_then_compared_with_the_identity_contract() {
    let wrong_parameter = COMPLETE_KERNEL.replace(
        "__lace_checked_add_int32(left: Int32",
        "__lace_checked_add_int32(left: Int",
    );
    assert_contract_diagnostic(
        &wrong_parameter,
        "compiler-kernel role `checked_add_int32` parameter 1 must have type `Int32`",
        "left: Int",
        "checked_add_int32",
        "this role fixes the intrinsic callable signature",
    );

    let wrong_result = COMPLETE_KERNEL.replace(
        "__lace_signed_less_than_int32(left: Int32, right: Int32) -> Bool",
        "__lace_signed_less_than_int32(left: Int32, right: Int32) -> Int32",
    );
    assert_contract_diagnostic(
        &wrong_result,
        "compiler-kernel role `signed_less_than_int32` must return `Bool`",
        "__lace_signed_less_than_int32(left: Int32, right: Int32) -> Int32",
        "signed_less_than_int32",
        "this role fixes the intrinsic callable signature",
    );
}

#[test]
fn unknown_callable_types_do_not_cascade_into_role_mismatches() {
    for source in [
        COMPLETE_KERNEL.replace(
            "__lace_checked_add_int32(left: Int32",
            "__lace_checked_add_int32(left: Mystery",
        ),
        COMPLETE_KERNEL.replace(
            "__lace_signed_less_than_int32(left: Int32, right: Int32) -> Bool",
            "__lace_signed_less_than_int32(left: Int32, right: Int32) -> Mystery",
        ),
    ] {
        let (error, kernel_source_id) = check(&source, "");
        let [diagnostic] = error.diagnostics() else {
            panic!(
                "one poisoned signature slot should retain only its unknown-type cause, got {:?}",
                error.diagnostics()
            );
        };

        assert_eq!(diagnostic.message(), "unknown type `Mystery`");
        assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
        assert_eq!(
            diagnostic.primary().span().start().offset(),
            source.find("Mystery").unwrap()
        );
    }
}

#[test]
fn semantic_signature_failure_also_short_circuits_user_checking() {
    let source = COMPLETE_KERNEL.replace(
        "__lace_checked_add_int32(left: Int32",
        "__lace_checked_add_int32(left: Int",
    );
    let (error, _) = check(&source, "func broken() -> Mystery { return unknown }\n");
    let [diagnostic] = error.diagnostics() else {
        panic!("only the kernel signature mismatch should diagnose");
    };
    assert_eq!(
        diagnostic.message(),
        "compiler-kernel role `checked_add_int32` parameter 1 must have type `Int32`"
    );
}

fn assert_contract_diagnostic(
    kernel_source: &str,
    expected_message: &str,
    primary_text: &str,
    role_name: &str,
    expected_role_label: &str,
) {
    let (error, kernel_source_id) = check(kernel_source, "");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "`{expected_message}` should be the only diagnostic, got {:?}",
            error.diagnostics()
        );
    };
    assert_eq!(diagnostic.message(), expected_message);
    assert_eq!(diagnostic.primary().span().source_id(), kernel_source_id);
    let primary_start = kernel_source
        .find(primary_text)
        .expect("the primary marker should occur in the malformed fixture");
    let primary_end = primary_start + primary_text.len();
    assert!(
        diagnostic.primary().span().start().offset() >= primary_start
            && diagnostic.primary().span().end().offset() <= primary_end,
        "the primary label should identify a token or clause within `{primary_text}`"
    );

    let [role_label] = diagnostic.secondary_labels() else {
        panic!("the contract mismatch should point back to its role claim");
    };
    assert_eq!(role_label.message(), expected_role_label);
    assert_eq!(role_label.span().source_id(), kernel_source_id);
    assert_eq!(
        role_label.span().start().offset(),
        kernel_source.find(role_name).unwrap()
    );
}

fn check(kernel_source: &str, user_source: &str) -> (lace_sema::SemanticError, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(&mut sources, "<test-kernel>", kernel_source)
        .expect("the malformed callable kernel fixture should still parse");
    let kernel_source_id = kernel.source_id();
    let user = parse_plain_module(
        &mut sources,
        "kernel-callable-diagnostic-user.lace",
        user_source,
    )
    .expect("the user fixture should parse in the same source manager");
    let error = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect_err("the malformed trusted kernel must fail before user checking");

    (error, kernel_source_id)
}
