//! Static String stops cleanly at the checked-HIR publication boundary.
//!
//! later implementation establishes permanent value and observation semantics without
//! selecting native storage. Generic LIR must therefore reject both evaluated
//! String expressions and every declaration-only String signature as an
//! explicit compiler capability gap. Function bodies, interface requirements,
//! and generic binders take different checked representation routes; these
//! black-box contracts keep all of them from accidentally stealing storage
//! work assigned to the next increment.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::lower_checked_program;
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn an_evaluated_static_string_reports_the_deferred_storage_boundary() {
    let source = "func observe() -> Int {\n\
                      return Core.utf8_code_unit_count(of: \"hello\")\n\
                  }\n";
    assert_lowering_gap(
        source,
        "\"hello\"",
        "generic LIR cannot yet represent `Core.String` runtime values",
    );
}

#[test]
fn a_signature_only_string_reports_the_same_boundary() {
    let source = "func preserve(value: String) -> String { return value }\n";
    assert_lowering_gap(
        source,
        "value: String",
        "generic LIR cannot yet represent `Core.String` runtime values",
    );
}

#[test]
fn an_interface_requirement_parameter_reports_the_same_boundary() {
    let source = "interface Consumer { func consume(value: String) -> Unit }\n\
                  func retain<T: Consumer>(value: T) -> T { return value }\n";
    assert_lowering_gap(
        source,
        "String",
        "generic LIR cannot yet represent `Core.String` runtime values",
    );
}

#[test]
fn an_interface_requirement_result_reports_the_same_boundary() {
    let source = "interface Producer { func produce() -> String }\n\
                  func retain<T: Producer>(value: T) -> T { return value }\n";
    assert_lowering_gap(
        source,
        "String",
        "generic LIR cannot yet represent `Core.String` runtime values",
    );
}

#[test]
fn a_generic_parameter_value_type_cannot_bypass_the_string_boundary() {
    let source = "func classify<Tag: String>() -> Unit { return }\n";
    assert_lowering_gap(
        source,
        "String",
        "generic LIR cannot yet represent `Core.String` runtime values",
    );
}

#[test]
fn generic_struct_fields_do_not_bypass_the_string_boundary() {
    let source = "struct Envelope<T> { let text: String }\n\
                  func preserve(value: Envelope<Int32>) -> Unit { return }\n";
    assert_lowering_gap(
        source,
        "String",
        "generic LIR cannot represent a runtime type contained by a struct field",
    );
}

#[test]
fn enum_payloads_do_not_bypass_the_string_boundary() {
    let source = "enum Message { case Text(String) }\n";
    assert_lowering_gap(
        source,
        "String",
        "generic LIR cannot yet represent `Core.String` in an enum payload",
    );
}

fn assert_lowering_gap(source: &str, expected_label_text: &str, expected_message: &str) {
    let checked = check(source);
    let failure = lower_checked_program(&checked)
        .expect_err("String runtime representation is intentionally not part of later implementation");
    let [diagnostic] = failure.diagnostics() else {
        panic!(
            "one focused capability diagnostic was expected: {:#?}",
            failure.diagnostics()
        );
    };
    assert_eq!(diagnostic.message(), expected_message);
    let expected_start = source
        .find(expected_label_text)
        .expect("the expected diagnostic source should occur");
    let primary = diagnostic.primary().span();
    assert!(
        primary.start().offset() <= expected_start
            && primary.end().offset() >= expected_start + expected_label_text.len(),
        "{diagnostic:#?}"
    );
    assert!(
        diagnostic.notes().iter().any(|note| {
            note.message().contains("intentionally deferred")
                || note.message().contains("capability limitation")
        }),
        "{diagnostic:#?}"
    );
}

fn check(source: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let primary = parse_plain_module(&mut sources, "string-lowering.lace", source)
        .expect("the primary fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("the String source should pass semantic analysis")
}
