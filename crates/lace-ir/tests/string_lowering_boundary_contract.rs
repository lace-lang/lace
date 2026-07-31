//! Public Generic-LIR contracts for authenticated static String values.
//!
//! Semantic checking has already decoded literal text, selected the exact Core
//! observations, and classified every indexed access as statically proven or
//! dynamically guarded. Generic lowering must preserve those facts while
//! replacing semantic-arena identities with LIR-owned types and SSA values.
//! The resulting representation is ordinary by-value data: signatures,
//! generic contracts, and aggregate containment all use the same String leaf.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, lower_checked_program, GenericLIRInstructionKind, GenericLIRProgram,
    LIRStringBoundsEvidence,
};
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn exact_static_utf8_and_both_observations_enter_generic_lir() {
    let program = lower(
        "func empty() -> String { return \"\" }\n\
         func nul() -> String { return \"a\\0b\" }\n\
         func non_ascii() -> String { return \"\\u{e9}\" }\n\
         func count(value: String) -> Int {\n\
             return Core.utf8_code_unit_count(of: value)\n\
         }\n\
         func known() -> Byte {\n\
             return Core.utf8_code_unit(of: \"A\\u{e9}\", at: 2)\n\
         }\n\
         func dynamic(value: String, index: Int) -> Byte {\n\
             return Core.utf8_code_unit(of: value, at: index)\n\
         }\n",
    );

    let instructions = program
        .functions()
        .iter()
        .flat_map(|function| function.blocks())
        .flat_map(|block| block.instructions())
        .collect::<Vec<_>>();
    let literals = instructions
        .iter()
        .filter_map(|instruction| match instruction.kind() {
            GenericLIRInstructionKind::StringLiteral(value) => Some((
                value.utf8_code_units().to_vec(),
                value.utf8_code_unit_count(),
            )),
            _ => None,
        })
        .collect::<Vec<_>>();
    for expected in [
        Vec::new(),
        b"a\0b".to_vec(),
        "\u{e9}".as_bytes().to_vec(),
        "A\u{e9}".as_bytes().to_vec(),
    ] {
        assert!(
            literals
                .iter()
                .any(|(bytes, count)| bytes == &expected && *count == expected.len()),
            "missing exact payload {expected:?}: {literals:?}",
        );
    }
    assert!(instructions.iter().any(|instruction| matches!(
        instruction.kind(),
        GenericLIRInstructionKind::StringCodeUnitCount { .. }
    )));
    assert!(instructions.iter().any(|instruction| matches!(
        instruction.kind(),
        GenericLIRInstructionKind::StringCodeUnit {
            bounds_evidence: LIRStringBoundsEvidence::KnownInBounds { index: 2 },
            ..
        }
    )));
    assert!(instructions.iter().any(|instruction| matches!(
        instruction.kind(),
        GenericLIRInstructionKind::StringCodeUnit {
            bounds_evidence: LIRStringBoundsEvidence::RuntimeGuardRequired,
            ..
        }
    )));
}

#[test]
fn string_is_ordinary_by_value_data_across_signatures_and_containment() {
    let program = lower(
        "interface Consumer { func consume(value: String) -> Unit }\n\
         interface Producer { func produce() -> String }\n\
         struct Envelope<Value> {\n\
             let text: String\n\
             let value: Value\n\
         }\n\
         enum Message { case Text(String); case Empty }\n\
         func identity<Value>(value: Value) -> Value { return value }\n\
         func preserve(value: String) -> String { return identity<String>(value) }\n\
         func tuple(value: String) -> (String, Int32) { return (value, 7) }\n\
         func array(value: String) -> Array<1, String> { return [value] }\n\
         func envelope(value: String) -> Envelope<Int32> {\n\
             return Envelope<Int32>(text: value, value: 11)\n\
         }\n\
         func message(value: String) -> Message { return Message.Text(value) }\n",
    );

    let dump = dump_lir_program(&program);
    for name in [
        "Envelope", "Message", "identity", "preserve", "tuple", "array", "envelope", "message",
    ] {
        assert!(dump.contains(name), "missing `{name}`:\n{dump}");
    }
    assert!(dump.contains("let text: Core.String"), "{dump}");
    assert!(dump.contains("case Text(Core.String)"), "{dump}");
    assert!(dump.contains("Array<1, Core.String>"), "{dump}");
}

#[test]
fn a_string_typed_compile_time_binder_has_a_representable_contract() {
    let program = lower("func classify<Tag: String>() -> Unit { return }\n");
    let dump = dump_lir_program(&program);
    assert!(dump.contains("classify"), "{dump}");
    assert!(dump.contains("Core.String"), "{dump}");
}

fn lower(source: &str) -> GenericLIRProgram {
    let checked = check(source);
    lower_checked_program(&checked).unwrap_or_else(|failure| {
        panic!(
            "authenticated String values should cross the Generic-LIR boundary: {:#?}",
            failure.diagnostics()
        )
    })
}

fn check(source: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    // Generic-LIR checks consume the complete Core component, whose ordinary
    // bodies depend on the production standard-prelude context.
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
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
            Some(PreludeSyntaxInput::new(prelude.module())),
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
