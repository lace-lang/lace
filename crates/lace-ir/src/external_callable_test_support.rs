//! Shared source-derived fixtures for external-callable invariant tests.
//!
//! Malformed-state tests should begin from a graph that passed every ordinary
//! source, semantic, generic-LIR, and specialization contract.  This helper
//! constructs that graph with the authenticated C target component used by the
//! production environment.  Individual validation tests can then mutate only
//! the owner, slot, signature, or linkage fact whose final publication
//! invariant they intend to exercise.

use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

use crate::{lower_checked_program, GenericLIRProgram};

/// Complete authenticated C component needed by the later implementation callable fixtures.
const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

/// Checks and lowers one primary module with the standard C component active.
pub(super) fn lower_external_program(primary_source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the embedded kernel should parse for external-callable tests");
    let c = parse_plain_module(&mut sources, "external-contract-c.lace", C_SOURCE)
        .expect("the authenticated C fixture should parse");
    let primary = parse_plain_module(
        &mut sources,
        "external-contract-primary.lace",
        primary_source,
    )
    .expect("the external-callable primary fixture should parse");
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(1, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &c_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = [EnvironmentModuleRole::C];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the external-callable fixture should pass semantic checking");
    lower_checked_program(&checked)
        .expect("the external-callable fixture should lower to generic LIR")
}
