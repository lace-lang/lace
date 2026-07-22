//! Shared checked-program harness for target-aware LIR contracts.
//!
//! These tests need the same complete C and POSIX component shells, exact
//! selected-target description, and explicit import availability. Keeping that
//! setup here lets each contract file concentrate on the compiler phase it is
//! observing instead of maintaining another subtly different environment.

use crate::kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
    ParsedScrapSyntaxInput, SemanticProgramInput,
};
use lace_source::SourceManager;

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

/// Target environment modules supplied to one checked-program fixture.
#[derive(Clone, Copy)]
#[allow(
    dead_code,
    reason = "each integration-test crate constructs only the target-module cases it exercises"
)]
pub enum TargetModules {
    /// No target-facility module is available to source.
    None,
    /// The complete C component is available for an explicit import.
    C,
    /// Complete C and POSIX components are available for explicit imports.
    CAndPOSIX,
}

/// Checks one primary module with the selected target-facility components.
pub fn check_target_program(source: &str, target_modules: TargetModules) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = matches!(target_modules, TargetModules::C | TargetModules::CAndPOSIX).then(|| {
        parse_plain_module(&mut sources, "compiler-c-source.lace", C_SOURCE)
            .expect("the complete C target component should parse")
    });
    let posix = matches!(target_modules, TargetModules::CAndPOSIX).then(|| {
        parse_plain_module(&mut sources, "compiler-posix-source.lace", POSIX_SOURCE)
            .expect("the complete POSIX target component should parse")
    });
    let primary = parse_plain_module(&mut sources, "primary.lace", source)
        .expect("the target-aware LIR fixture should parse");
    let c_chunks = c
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(11, module.module())]);
    let posix_chunks = posix
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(17, module.module())]);
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let mut environment_modules = Vec::new();
    if let Some(chunks) = c_chunks.as_ref() {
        environment_modules.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", chunks),
        ));
    }
    if let Some(chunks) = posix_chunks.as_ref() {
        environment_modules.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", chunks),
        ));
    }
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = match target_modules {
        TargetModules::None => Vec::new(),
        TargetModules::C => vec![EnvironmentModuleRole::C],
        TargetModules::CAndPOSIX => {
            vec![EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX]
        }
    };

    check_semantic_program(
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
    .expect("the target-aware LIR source should pass semantic checking")
}
