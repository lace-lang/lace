//! Black-box contracts for request-wide target evidence in semantic checking.
//!
//! Semantic analysis receives one resolved description from its caller and
//! publishes that same immutable evidence with checked HIR. Its structured
//! input also rejects environment availability that claims a target-dependent
//! module without the corresponding target capability.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, SemanticProgramCheckError,
    SemanticProgramInput, SemanticProgramInputError,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

#[test]
fn checked_program_retains_the_callers_resolved_target_description() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(
        &mut sources,
        "primary.lace",
        "func answer() -> Int32 { return 42 }\n",
    )
    .expect("the target-evidence fixture should parse");
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let target_description = resolve_target(Target::Host);

    let checked = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            target_description,
            None,
            &[],
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        ),
    )
    .expect("target-independent source should check for the selected target");

    assert_eq!(checked.target_description(), target_description);
    assert_eq!(
        checked.target_description().target(),
        target_description.target()
    );
    assert_eq!(
        checked.target_description().c_abi(),
        target_description.c_abi()
    );
    assert_eq!(
        checked.target_description().posix_abi(),
        target_description.posix_abi()
    );
}

#[test]
fn semantic_input_rejects_c_availability_without_target_abi_facts() {
    let target_description = resolve_target(Target::Host);
    if target_description.c_abi().is_some() {
        // The deterministic capability-policy unit contract exercises this
        // branch on every development host. This black-box contract additionally
        // checks the full seam whenever the actual host is unaudited.
        return;
    }

    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(&mut sources, "primary.lace", "")
        .expect("the empty target-capability fixture should parse");
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let known = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available = [EnvironmentModuleRole::C];
    let failure = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            target_description,
            None,
            &[],
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&available),
    )
    .expect_err("C availability without C ABI facts must be invalid integration input");

    assert!(matches!(
        failure,
        SemanticProgramCheckError::InvalidInput(
            SemanticProgramInputError::AvailableRoleMissingTargetCapability {
                role: EnvironmentModuleRole::C,
                ..
            }
        )
    ));
}

#[test]
fn importing_c_reports_the_missing_target_capability() {
    let target_description = resolve_target(Target::Host);
    if target_description.c_abi().is_some() {
        // See the deterministic diagnostic-policy unit contract; this test
        // extends it across parsing and checking on an unaudited actual host.
        return;
    }

    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let primary = parse_plain_module(&mut sources, "primary.lace", "import C\n")
        .expect("the target-capability import fixture should parse");
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let known = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let failure = check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            target_description,
            None,
            &[],
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known),
    )
    .expect_err("the unaudited target should reject the C import");
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("a missing target capability should remain a source diagnostic");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported target import should emit one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        format!(
            "module `C` is unavailable for target configuration `{}`",
            target_description.configuration()
        )
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the selected target does not provide the C ABI facts required by this module"
    );
}
