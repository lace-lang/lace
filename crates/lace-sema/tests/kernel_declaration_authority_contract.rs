//! Semantic authority contracts for parsed kernel declarations.
//!
//! The syntax layer intentionally preserves `kernel(role)` declarations from
//! any module-shaped source. Semantic checking must not confuse that ability to
//! parse a claim with permission to define compiler-owned primitive meaning.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{SourceID, SourceManager};

const MESSAGE: &str = "`kernel` declarations require the authenticated kernel input";
const LABEL: &str = "this source domain cannot grant kernel authority";

#[test]
fn user_source_cannot_claim_kernel_type_or_callable_authority() {
    let source = "kernel(int32_type) type Int32;\n\
                  kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let user = parse_plain_module(&mut sources, "user-kernel-claim.lace", source)
        .expect("the user kernel claim should parse structurally");
    let source_id = user.source_id();
    let error = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect_err("user kernel claims must be rejected");

    assert_eq!(error.diagnostics().len(), 2);
    assert_kernel_authority_diagnostic(
        &error.diagnostics()[0],
        source_id,
        source.find("kernel").unwrap(),
    );
    let second_marker = source.rfind("kernel").unwrap();
    assert_kernel_authority_diagnostic(&error.diagnostics()[1], source_id, second_marker);

    assert!(
        error
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.message() == MESSAGE),
        "rejected source claims must not allocate declarations that trigger derived diagnostics"
    );
}

#[test]
fn a_kernel_display_filename_does_not_upgrade_ordinary_user_source() {
    let source = "kernel(unit_type) type Unit;\n";
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let user = parse_plain_module(&mut sources, "<lace-kernel>", source)
        .expect("the forged display name should still parse structurally");
    let source_id = user.source_id();
    let error = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect_err("a display filename must not grant authenticated-kernel authority");
    let [diagnostic] = error.diagnostics() else {
        panic!("the forged filename should produce one focused authority diagnostic");
    };

    assert_kernel_authority_diagnostic(diagnostic, source_id, 0);
}

#[test]
fn ordinary_prelude_source_cannot_gain_authority_by_copying_a_kernel_spelling() {
    let copied_claim =
        "kernel(checked_add_int32) func __lace_checked_add_int32(left: Int32, right: Int32) -> Int32;\n";
    let prelude_source = format!("{EMBEDDED_PRELUDE_SOURCE}\n{copied_claim}");
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        prelude_source.as_str(),
    )
    .expect("the prelude plus copied kernel claim should parse structurally");
    let prelude_source_id = prelude.source_id();
    let user = parse_plain_module(
        &mut sources,
        "user.lace",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect("the user module should parse in the shared source manager");

    let error = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(prelude.module()),
        &[ModuleSyntaxInput::new(0, user.module())],
        &[],
        &[],
    )
    .expect_err("ordinary prelude source must not declare compiler-owned primitives");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "the copied spelling should produce exactly one authority diagnostic, got {:?}",
            error.diagnostics()
        );
    };

    assert_kernel_authority_diagnostic(
        diagnostic,
        prelude_source_id,
        prelude_source.find(copied_claim).unwrap(),
    );
}

#[test]
fn ordinary_user_source_cannot_gain_tuple_authority_by_copying_its_claim() {
    let copied_claim = "kernel(tuple_type) type Tuple;\n";
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let user = parse_plain_module(&mut sources, "copied-tuple-claim.lace", copied_claim)
        .expect("the copied tuple claim should parse structurally");
    let source_id = user.source_id();
    let error = check_module(KernelSyntaxInput::new(kernel.module()), user.module())
        .expect_err("ordinary source must not authenticate the structural tuple family");
    let [diagnostic] = error.diagnostics() else {
        panic!("the copied tuple claim should produce one authority diagnostic");
    };

    assert_kernel_authority_diagnostic(diagnostic, source_id, 0);
}

fn assert_kernel_authority_diagnostic(
    diagnostic: &lace_diagnostics::Diagnostic,
    source_id: SourceID,
    marker_offset: usize,
) {
    assert_eq!(diagnostic.message(), MESSAGE);
    assert_eq!(diagnostic.primary().message(), LABEL);
    assert_eq!(diagnostic.primary().span().source_id(), source_id);
    assert_eq!(diagnostic.primary().span().start().offset(), marker_offset);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        marker_offset + "kernel".len()
    );
    assert!(diagnostic.secondary_labels().is_empty());
}
