//! Shared source-to-monomorphic fixture construction for Core backend tests.
//!
//! Compiler-known types such as fixed Array and Byte belong to the authenticated
//! Core environment rather than the parser-only kernel used by older backend
//! tests. Keeping that environment assembly here lets each contract state only
//! the behavior it intends to prove, while every fixture still crosses parsing,
//! semantic checking, generic lowering, specialization, and the monomorphic
//! seal.

use lace_frontend_test_support::parse_plain_module;
use lace_ir::{lower_checked_program, monomorphize_lir, MonomorphicLIRProgram};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

use super::kernel_environment::parse_standard_kernel;

const CORE_SOURCE: &str = include_str!("../../../../stdlib/core.lace");

/// Checks and seals one source program with standard Core type authority.
pub(super) fn monomorphic_core_program(source_name: &str, source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let primary = parse_plain_module(&mut sources, source_name, source)
        .expect("the Core backend fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let known = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];
    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("the Core backend fixture should pass semantic analysis");
    let generic =
        lower_checked_program(&checked).expect("compiler-known Core types should lower to LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "compiler-known Core types should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}
