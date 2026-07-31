//! Semantic forgery boundary for parsed target-facility declarations.
//!
//! The parser accepts `target(role)` only to preserve compiler-component source
//! exactly. Until a semantic path combines that claim with an authenticated
//! environment role and resolved target facts, ordinary source must be rejected
//! before it can acquire a declaration identity or trigger derived diagnostics.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, check_semantic_program,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    SemanticProgramCheckError, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{SourceID, SourceManager};

const MESSAGE: &str = "`target` declarations require authenticated target-facility input";
const LABEL: &str = "this source domain cannot grant target-facility authority";

#[test]
fn ordinary_source_cannot_claim_any_initial_target_facility_role() {
    let source = "target(c_int) type Int;\n\
                  target(c_size) type Size;\n\
                  target(c_raw_pointer) type RawPtr;\n\
                  target(c_pointer) type Ptr<T>;\n\
                  target(posix_ssize) type SSize;\n\
                  target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let ordinary = parse_plain_module(&mut sources, "target-claim-forgery.lace", source)
        .expect("ordinary target-facility claims should parse structurally");
    let source_id = ordinary.source_id();
    let error = check_module(KernelSyntaxInput::new(kernel.module()), ordinary.module())
        .expect_err("ordinary source must not gain target-facility authority");

    assert_eq!(error.diagnostics().len(), 6);
    for (diagnostic, marker_offset) in error
        .diagnostics()
        .iter()
        .zip(source.match_indices("target").map(|(offset, _)| offset))
    {
        assert_target_facility_authority_diagnostic(diagnostic, source_id, marker_offset);
    }
    assert!(
        error
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.message() == MESSAGE),
        "rejected claims must not allocate declarations that trigger derived diagnostics"
    );
}

#[test]
fn a_compiler_component_display_name_does_not_authenticate_a_copied_claim() {
    let source = "target(c_int) type Int;\n";
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let ordinary = parse_plain_module(&mut sources, "<lace-c>", source)
        .expect("the virtual-looking source should parse structurally");
    let source_id = ordinary.source_id();
    let error = check_module(KernelSyntaxInput::new(kernel.module()), ordinary.module())
        .expect_err("a display name must not grant target-facility authority");
    let [diagnostic] = error.diagnostics() else {
        panic!("the forged display name should produce one focused diagnostic");
    };

    assert_target_facility_authority_diagnostic(diagnostic, source_id, 0);
}

#[test]
fn compiler_distribution_under_a_non_target_module_role_grants_no_authority() {
    let source = "target(c_int) type Int;\n";
    let core_source = format!(
        "{source}core(array_type) type Array<N: Int, T>;\n\
             core(byte_type) type Byte;\n\
             core(string_type) type String;\n\
             core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
             core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n"
    );
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let core = parse_plain_module(&mut sources, "<lace-core>", core_source)
        .expect("the compiler-distributed claim should parse structurally");
    let primary = parse_plain_module(&mut sources, "primary.lace", "")
        .expect("the empty primary module should parse");
    let core_source_id = core.source_id();
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let available_modules = [EnvironmentModuleRole::Core];
    let failure = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect_err("compiler distribution without a target module role must remain untrusted");
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("a parsed forgery should remain a source diagnostic");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("the non-target environment role should produce one focused diagnostic");
    };

    assert_target_facility_authority_diagnostic(diagnostic, core_source_id, 0);
}

#[test]
fn ordinary_prelude_source_cannot_copy_target_facility_authority() {
    let copied_claim = "target(c_int) type Int;\n";
    let prelude_source = format!("{EMBEDDED_PRELUDE_SOURCE}\n{copied_claim}");
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        prelude_source.as_str(),
    )
    .expect("the prelude plus copied target claim should parse structurally");
    let prelude_source_id = prelude.source_id();
    let primary = parse_plain_module(&mut sources, "primary.lace", "")
        .expect("the empty primary module should parse");
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];

    let error = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(prelude.module()),
        &primary_chunks,
        &[],
        &[],
    )
    .expect_err("ordinary prelude source must not declare target facilities");
    let [diagnostic] = error.diagnostics() else {
        panic!("the copied prelude claim should produce one authority diagnostic");
    };

    assert_target_facility_authority_diagnostic(
        diagnostic,
        prelude_source_id,
        prelude_source.find(copied_claim).unwrap(),
    );
}

fn assert_target_facility_authority_diagnostic(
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
        marker_offset + "target".len()
    );
    assert!(diagnostic.secondary_labels().is_empty());
}
