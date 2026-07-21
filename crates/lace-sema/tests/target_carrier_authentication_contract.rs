//! Black-box contracts for authenticating compiler-owned target-carrier claims.
//!
//! A parsed `target(role)` node is only a claim. Semantic authentication admits
//! a carrier only when the complete declaration contract appears in the exact
//! activated C or POSIX environment role. These tests inject malformed trusted
//! components through that public boundary and require source-local diagnostics
//! before ordinary declaration indexing can add derived errors.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KernelSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    SemanticProgramCheckError, SemanticProgramInput, SemanticProgramInputError,
};
use lace_source::SourceManager;

const C_WITHOUT_INT: &str = "target(c_size) type Size;\n\
                             target(c_raw_pointer) type RawPtr;\n";
const COMPLETE_C: &str = "target(c_int) type Int;\n\
                          target(c_size) type Size;\n\
                          target(c_raw_pointer) type RawPtr;\n";
const COMPLETE_POSIX: &str = "target(posix_ssize) type SSize;\n";

#[test]
fn missing_duplicate_and_unknown_carrier_roles_are_diagnosed_at_the_component() {
    let missing = check_target_component(EnvironmentModuleRole::C, C_WITHOUT_INT)
        .expect_err("the C carrier inventory must be complete");
    assert_one_diagnostic(
        missing,
        "compiler C component is missing target-carrier role `c_int`",
        "this component must declare `target(c_int) type Int;`",
    );

    let duplicate = check_target_component(
        EnvironmentModuleRole::C,
        &format!("{COMPLETE_C}target(c_int) type Int;\n"),
    )
    .expect_err("one carrier role cannot be claimed twice");
    let diagnostic = only_semantic_diagnostic(duplicate);
    assert_eq!(
        diagnostic.message(),
        "duplicate target-carrier role `c_int`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this role was already claimed"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 1);

    let unknown = check_target_component(
        EnvironmentModuleRole::C,
        &format!("{COMPLETE_C}target(c_long) type Long;\n"),
    )
    .expect_err("an unknown target role must not enter the carrier registry");
    assert_one_diagnostic(
        unknown,
        "unknown target-carrier role `c_long`",
        "this role is not part of the authenticated scalar and raw-pointer carrier vocabulary",
    );
}

#[test]
fn carrier_roles_require_their_exact_environment_module() {
    let failure = check_target_component(
        EnvironmentModuleRole::POSIX,
        &format!("target(c_int) type Int;\n{COMPLETE_POSIX}"),
    )
    .expect_err("a C carrier claim in POSIX must not authenticate");

    assert_one_diagnostic(
        failure,
        "target-carrier role `c_int` belongs to the C environment module",
        "this claim appears in the POSIX environment module",
    );
}

#[test]
fn known_carrier_roles_require_the_fixed_type_name_and_nongeneric_shape() {
    let wrong_kind = check_target_component(
        EnvironmentModuleRole::C,
        &format!("target(c_int) func Int() -> Unit;\n{C_WITHOUT_INT}"),
    )
    .expect_err("a scalar carrier cannot use operation syntax");
    assert_one_diagnostic(
        wrong_kind,
        "target-carrier role `c_int` requires a type declaration",
        "declare this role with `type Int;`",
    );

    let wrong_name = check_target_component(
        EnvironmentModuleRole::C,
        &format!("target(c_int) type Integer;\n{C_WITHOUT_INT}"),
    )
    .expect_err("the carrier role must fix the declaration name");
    assert_one_diagnostic(
        wrong_name,
        "target-carrier role `c_int` must declare `Int`",
        "expected `Int` for this role",
    );

    let generic = check_target_component(
        EnvironmentModuleRole::C,
        &format!("target(c_int) type Int<T>;\n{C_WITHOUT_INT}"),
    )
    .expect_err("the scalar carrier must not acquire a generic binder");
    assert_one_diagnostic(
        generic,
        "target-carrier role `c_int` must be nongeneric",
        "remove this generic parameter clause",
    );
}

#[test]
fn reserved_roles_are_distinct_from_unknown_carrier_spellings() {
    for claim in [
        "target(c_pointer) type Ptr<T>;\n",
        "target(c_equal) func equal(left: Int, right: Int) -> Bool;\n",
    ] {
        let failure =
            check_target_component(EnvironmentModuleRole::C, &format!("{COMPLETE_C}{claim}"))
                .expect_err("a reserved role must not enter this increment's carrier registry");
        let diagnostic = only_semantic_diagnostic(failure);
        assert!(diagnostic
            .message()
            .contains("is reserved for a later compiler increment"));
        assert_eq!(
            diagnostic.primary().message(),
            "this role is recognized but not authenticated by the scalar and raw-pointer carrier facility",
        );
    }
}

#[test]
fn an_activated_target_component_requires_one_parsed_source_chunk() {
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::C,
        LogicalModuleSyntaxInput::new("C", &[]),
    )];
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = [EnvironmentModuleRole::C];
    let input = SemanticProgramInput::new(
        None,
        &environment_modules,
        LogicalModuleSyntaxInput::new("application", &[]),
        ParsedScrapSyntaxInput::empty(),
    )
    .with_known_environment_modules(&known_modules)
    .with_available_environment_modules(&available_modules);

    assert_eq!(
        input.validate(),
        Err(
            SemanticProgramInputError::ActivatedTargetRoleHasNoSourceChunk {
                role: EnvironmentModuleRole::C,
            }
        ),
    );
}

/// Checks one exact activated component against an empty primary module.
///
/// The environment-input wrapper is the trusted compiler-integration domain;
/// the arbitrary physical filename below deliberately contributes no authority.
fn check_target_component(
    role: EnvironmentModuleRole,
    source: &str,
) -> Result<lace_sema::CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let environment = parse_plain_module(&mut sources, "ordinary-looking-source.lace", source)
        .expect("target-carrier contract source should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", "")
        .expect("the empty primary module should parse");
    let environment_chunks = [ModuleSyntaxInput::new(0, environment.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let module_name = match role {
        EnvironmentModuleRole::C => "C",
        EnvironmentModuleRole::POSIX => "POSIX",
        EnvironmentModuleRole::TestCore => "TestCore",
    };
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        role,
        LogicalModuleSyntaxInput::new(module_name, &environment_chunks),
    )];
    let known_modules = [KnownEnvironmentModule::new(role, module_name)];
    let available_modules = [role];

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
}

fn assert_one_diagnostic(
    failure: SemanticProgramCheckError,
    expected_message: &str,
    expected_primary: &str,
) {
    let diagnostic = only_semantic_diagnostic(failure);
    assert_eq!(diagnostic.message(), expected_message);
    assert_eq!(diagnostic.primary().message(), expected_primary);
}

fn only_semantic_diagnostic(failure: SemanticProgramCheckError) -> lace_diagnostics::Diagnostic {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("malformed compiler source should retain a source diagnostic");
    };
    let [diagnostic] = error.diagnostics() else {
        panic!("one malformed carrier claim should produce one focused diagnostic");
    };
    diagnostic.clone()
}
