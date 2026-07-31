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
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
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
const STANDARD_CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const STANDARD_C_SOURCE: &str = include_str!("../../../stdlib/c.lace");
const STANDARD_POSIX_SOURCE: &str = include_str!("../../../stdlib/posix.lace");
const STANDARD_POSIX_IMPLEMENTATION_SOURCE: &str =
    include_str!("../../../stdlib/posix-implementation.lace");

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

/// Checks and lowers one source program with the standard prelude and all
/// standard scalar families active.
///
/// Publication-invariant tests use this graph as valid starting evidence, then
/// corrupt one private relationship at a time. Keeping environment assembly in
/// one place ensures generic and monomorphic adversarial tests begin from the
/// same production declarations. Core is ordinary Lace source and may compose
/// prelude operations. POSIX likewise has public wrappers whose bodies depend
/// on its private implementation part. This fixture therefore preserves both
/// complete production components instead of treating either as a bodyless
/// declaration catalog.
pub(super) fn lower_scalar_program(primary_source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        EMBEDDED_KERNEL_SOURCE_NAME,
        EMBEDDED_KERNEL_SOURCE,
    )
    .expect("the embedded kernel should parse for scalar-boundary tests");
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude should parse for scalar-boundary tests");
    let core = parse_plain_module(
        &mut sources,
        "scalar-contract-core.lace",
        STANDARD_CORE_SOURCE,
    )
    .expect("the standard Core scalar component should parse");
    let c = parse_plain_module(&mut sources, "scalar-contract-c.lace", STANDARD_C_SOURCE)
        .expect("the standard C scalar component should parse");
    let posix = parse_plain_module(
        &mut sources,
        "scalar-contract-posix.lace",
        STANDARD_POSIX_SOURCE,
    )
    .expect("the standard POSIX scalar component should parse");
    let posix_implementation = parse_plain_module(
        &mut sources,
        "scalar-contract-posix-implementation.lace",
        STANDARD_POSIX_IMPLEMENTATION_SOURCE,
    )
    .expect("the standard private POSIX component should parse");
    let primary = parse_plain_module(&mut sources, "scalar-contract-primary.lace", primary_source)
        .expect("the scalar-boundary primary fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let c_chunks = [ModuleSyntaxInput::new(1, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(2, posix.module())];
    let posix_implementation_chunks = [ModuleSyntaxInput::new(3, posix_implementation.module())];
    let primary_chunks = [ModuleSyntaxInput::new(4, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::Core,
            LogicalModuleSyntaxInput::new("Core", &core_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        )
        .with_private_implementation_chunks(&posix_implementation_chunks),
    ];
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = [
        EnvironmentModuleRole::Core,
        EnvironmentModuleRole::C,
        EnvironmentModuleRole::POSIX,
    ];
    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules)
        .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
    )
    .expect("the standard scalar-boundary fixture should pass semantic checking");
    lower_checked_program(&checked)
        .expect("the standard scalar-boundary fixture should lower to generic LIR")
}
