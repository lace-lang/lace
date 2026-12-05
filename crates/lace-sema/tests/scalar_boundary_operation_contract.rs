//! Black-box contracts for the explicit integer scalar boundaries.
//!
//! The standard Core, C, and POSIX components spell the scalar boundaries as
//! ordinary bodyless functions, but those declarations acquire compiler
//! behavior only after provenance, role, exact signature, and outcome-enum
//! authentication. POSIX also owns ordinary public wrapper bodies backed by a
//! private implementation part, so tests using its complete production source
//! compose both physical parts. The contracts observe the resulting closed
//! registry and ordinary HIR call surface, then attack the component-only
//! `builtin(Int)` term and copied claims to ensure source spelling alone cannot
//! mint conversion authority.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, dump_hir_module, CheckedProgram, CompileTimeNormalForm,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    ScalarBoundaryOperation, SemanticProgramCheckError, SemanticProgramInput, TypeData,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const C_SOURCE: &str = include_str!("../../../stdlib/c.lace");
const POSIX_SOURCE: &str = include_str!("../../../stdlib/posix.lace");
const POSIX_IMPLEMENTATION_SOURCE: &str = include_str!("../../../stdlib/posix-implementation.lace");
const CHECKED_INT32_CLAIM: &str = "core(int32_from_lace_int) func checked_int32(value: Int)\n    -> Result<Int32, IntegerConversionError>;";

#[test]
fn standard_components_publish_all_boundaries_with_exact_outcome_evidence() {
    let checked = check(
        CORE_SOURCE,
        C_SOURCE,
        POSIX_SOURCE,
        "import C\n\
         import POSIX\n\
         func exercise(byte: Byte, i32: Int32, i: Int, ci: C.Int, cs: C.Size, ss: POSIX.SSize) {\n\
             let a = Core.int32(byte)\n\
             let b = Core.byte(i32)\n\
             let c = C.int(i)\n\
             let d = C.lace_int(ci)\n\
             let e = C.size(i)\n\
             let f = C.lace_int(cs)\n\
             let g = POSIX.ssize(i)\n\
             let h = POSIX.lace_int(ss)\n\
         }\n",
    )
    .expect("the standard boundary components and calls should check");

    let operations = checked
        .scalar_boundary_operations()
        .operations()
        .collect::<Vec<_>>();
    assert_eq!(operations.len(), ScalarBoundaryOperation::ALL.len());
    for operation in ScalarBoundaryOperation::ALL {
        let checked_operation = checked
            .scalar_boundary_operations()
            .operation(operation)
            .expect("every standard scalar boundary should authenticate");
        assert_eq!(checked_operation.id().operation(), operation);
        assert_eq!(
            checked_operation.outcome().is_none(),
            operation.is_total(),
            "only Core.int32 is total",
        );
        if let Some(outcome) = checked_operation.outcome() {
            assert_eq!(outcome.success_case().owner(), outcome.result_enum());
            assert_eq!(outcome.failure_case().owner(), outcome.result_enum());
            assert_eq!(
                outcome.below_minimum_case().owner(),
                outcome.integer_conversion_error_enum(),
            );
            assert_eq!(
                outcome.above_maximum_case().owner(),
                outcome.integer_conversion_error_enum(),
            );
            assert_eq!(outcome.success_payload().case(), outcome.success_case());
            assert_eq!(outcome.failure_payload().case(), outcome.failure_case());
        }
    }

    let dump = dump_hir_module(&checked, checked.primary_hir_module());
    for name in [
        "Core.int32",
        "Core.byte",
        "C.int",
        "C.lace_int",
        "C.size",
        "POSIX.ssize",
        "POSIX.lace_int",
    ] {
        assert!(
            dump.contains(name),
            "HIR should retain the selected `{name}` call"
        );
    }
    let core_dump = dump_hir_module(
        &checked,
        checked
            .environment_module(EnvironmentModuleRole::Core)
            .and_then(|module| module.hir())
            .expect("the authenticated Core component should retain HIR"),
    );
    assert!(core_dump.contains("compiler operation Core.int32"));
    assert!(core_dump.contains("outcome: total"));
    assert!(core_dump.contains("compiler operation Core.byte"));
    assert!(core_dump.contains("outcome: checked(Result enum<"));
}

#[test]
fn checked_int32_authenticates_the_exact_source_and_result_types() {
    let checked = check(
        CORE_SOURCE,
        C_SOURCE,
        POSIX_SOURCE,
        "func narrow(value: Int) -> Core.Result<Int32, Core.IntegerConversionError> {\n\
             return Core.checked_int32(value)\n\
         }\n\
         func observe_byte_literal() -> Int32 { return Core.int32(255) }\n",
    )
    .expect("Core should accept checked Int narrowing and contextual Byte literals");
    let operation = checked
        .scalar_boundary_operations()
        .operation(ScalarBoundaryOperation::CoreInt32FromLaceInt)
        .expect("Core.checked_int32 should have an authenticated operation");
    let signature = operation.signature();
    let outcome = operation
        .outcome()
        .expect("the operation returns a checked outcome");
    let [source] = signature.parameters() else {
        panic!("Core.checked_int32 should have one parameter");
    };
    assert_eq!(source.checked_type(), checked.types().int());

    let Some(TypeData::Enum(result)) = checked.types().data(signature.return_type().type_id())
    else {
        panic!("Core.checked_int32 should return a nominal enum application");
    };
    assert_eq!(result.enum_id(), outcome.result_enum());
    let application = checked
        .declarations()
        .substitution_environment(result.declaration().substitutions())
        .expect("Core.Result retains its concrete type arguments");
    let [CompileTimeNormalForm::Concrete(success), CompileTimeNormalForm::Concrete(error)] =
        application.arguments()
    else {
        panic!("Core.Result should have two concrete type arguments");
    };
    let error_type = checked
        .enum_signature(outcome.integer_conversion_error_enum())
        .expect("Core.IntegerConversionError should have an authenticated signature")
        .checked_type();
    assert_eq!(
        success.as_type_value(),
        Some(checked.types().int32().type_id())
    );
    assert_eq!(error.as_type_value(), Some(error_type.type_id()));
}

#[test]
fn component_only_builtin_int_and_copied_claims_cannot_forge_authority() {
    let builtin_failure = check(
        CORE_SOURCE,
        C_SOURCE,
        POSIX_SOURCE,
        "func forged(value: builtin(Int)) -> Unit { return }\n",
    )
    .expect_err("builtin(Int) is not a general source-level type term");
    assert!(semantic_error(builtin_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| {
            diagnostic.message().contains("compile-time calls")
                || diagnostic.primary().message().contains("compile-time")
        }));

    for claim in [
        "core(int32_from_byte) func int32(byte: Byte) -> Int32;\n",
        CHECKED_INT32_CLAIM,
    ] {
        let copied_failure = check(CORE_SOURCE, C_SOURCE, POSIX_SOURCE, claim)
            .expect_err("a copied Core claim must not authenticate");
        assert!(semantic_error(copied_failure)
            .diagnostics()
            .iter()
            .any(|diagnostic| {
                diagnostic.message().contains("`core`")
                    && diagnostic.message().contains("Core")
                    && diagnostic.message().contains("component")
            }));
    }
}

#[test]
fn scalar_boundaries_are_explicit_and_component_authority_is_not_copyable() {
    let implicit_failure = check(
        CORE_SOURCE,
        C_SOURCE,
        POSIX_SOURCE,
        "func implicit(byte: Byte) -> Int32 { return byte }\n",
    )
    .expect_err("Byte does not implicitly cross into Int32");
    let implicit_failure = semantic_error(implicit_failure);
    assert!(
        implicit_failure.diagnostics().iter().any(|diagnostic| {
            diagnostic.message().contains("expected `Int32`")
                && diagnostic.message().contains("Byte")
        }),
        "{:#?}",
        implicit_failure.diagnostics()
    );

    let coercion_failure = check(
        CORE_SOURCE,
        C_SOURCE,
        POSIX_SOURCE,
        "func coerced(byte: Byte) -> Int32 { return byte as Int32 }\n",
    )
    .expect_err("the explicit boundary is an operation, not an `as` coercion");
    let coercion_failure = semantic_error(coercion_failure);
    assert!(
        coercion_failure.diagnostics().iter().any(|diagnostic| {
            diagnostic.message().contains("expected `Int32`")
                && diagnostic.message().contains("Byte")
        }),
        "{:#?}",
        coercion_failure.diagnostics()
    );

    for (role, declaration) in [
        (
            "c_int_from_lace_int",
            "target(c_int_from_lace_int) func forged(value: Int) -> Int32;\n",
        ),
        (
            "posix_ssize_from_lace_int",
            "target(posix_ssize_from_lace_int) func forged(value: Int) -> Int32;\n",
        ),
    ] {
        let copied_failure = check(CORE_SOURCE, C_SOURCE, POSIX_SOURCE, declaration)
            .expect_err("a copied C or POSIX claim must not mint compiler authority");
        let copied_failure = semantic_error(copied_failure);
        assert!(
            copied_failure.diagnostics().iter().any(|diagnostic| {
                diagnostic
                    .message()
                    .contains("`target` declarations require authenticated")
            }),
            "copied `{role}` authority should be rejected at its provenance boundary: {:#?}",
            copied_failure.diagnostics(),
        );
    }
}

#[test]
fn malformed_or_incomplete_boundary_claim_families_fail_atomically() {
    let malformed_core = CORE_SOURCE.replace(
        "core(byte_from_int32) func byte(value: Int32)\n    -> Result<Byte, IntegerConversionError>;",
        "core(byte_from_int32) func byte(value: Int32) -> Byte;",
    );
    let core_failure = check(&malformed_core, C_SOURCE, POSIX_SOURCE, "")
        .expect_err("a forged total Core.byte signature must fail");
    assert!(semantic_error(core_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| {
            diagnostic.message().contains("Core.byte")
                && diagnostic.message().contains("wrong result type")
        }));

    let incomplete_core = CORE_SOURCE.replace(CHECKED_INT32_CLAIM, "");
    let core_failure = check(&incomplete_core, C_SOURCE, POSIX_SOURCE, "")
        .expect_err("the Core scalar family requires checked_int32");
    assert!(semantic_error(core_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| {
            diagnostic
                .message()
                .contains("Core component is missing operation role `int32_from_lace_int`")
        }));

    let incomplete_c = C_SOURCE.replace(
        "target(lace_int_from_c_size) func lace_int(value: Size)\n    -> Core.Result<builtin(Int), Core.IntegerConversionError>;",
        "",
    );
    let c_failure = check(CORE_SOURCE, &incomplete_c, POSIX_SOURCE, "")
        .expect_err("a demanded C scalar family must be complete");
    assert!(semantic_error(c_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| {
            diagnostic.message().contains("lace_int_from_c_size")
                && diagnostic.message().contains("missing")
        }));

    let missing_result = CORE_SOURCE.replace(
        "enum Result<Value, Error>\n{\n    case Success(Value)\n    case Failure(Error)\n}\n",
        "",
    );
    let missing_failure = check(&missing_result, C_SOURCE, POSIX_SOURCE, "")
        .expect_err("target boundaries must diagnose a missing Core.Result");
    assert!(semantic_error(missing_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| { diagnostic.message().contains("require `Core.Result`") }));

    let wrong_kind_error = CORE_SOURCE.replace(
        "enum IntegerConversionError\n{\n    case BelowMinimum\n    case AboveMaximum\n}",
        "struct IntegerConversionError {}",
    );
    let wrong_kind_failure = check(&wrong_kind_error, C_SOURCE, POSIX_SOURCE, "")
        .expect_err("target boundaries must diagnose a wrong-kind Core error declaration");
    assert!(semantic_error(wrong_kind_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| {
            diagnostic.message().contains("IntegerConversionError")
                && diagnostic.message().contains("enum")
        }));

    let swapped_result = CORE_SOURCE.replace(
        "case Success(Value)\n    case Failure(Error)",
        "case Success(Error)\n    case Failure(Value)",
    );
    let swapped_failure = check(&swapped_result, C_SOURCE, POSIX_SOURCE, "")
        .expect_err("Result case payloads must retain their exact generic roles");
    assert!(semantic_error(swapped_failure)
        .diagnostics()
        .iter()
        .any(|diagnostic| {
            diagnostic.message().contains("Core.Result")
                && diagnostic.message().contains("outcome contract")
        }));
}

#[test]
fn checked_int32_rejects_mismatched_types_in_its_core_claim() {
    for (written, replacement, message) in [
        ("value: Int", "value: Int32", "wrong source type"),
        ("Result<Int32,", "Result<Int,", "wrong result type"),
        ("IntegerConversionError>", "Bool>", "wrong result type"),
    ] {
        let altered_claim = CHECKED_INT32_CLAIM.replace(written, replacement);
        let altered_core = CORE_SOURCE.replace(CHECKED_INT32_CLAIM, &altered_claim);
        let failure = check(&altered_core, C_SOURCE, POSIX_SOURCE, "")
            .expect_err("signature substitutions must fail Core authentication");
        let failure = semantic_error(failure);
        assert!(
            failure.diagnostics().iter().any(|diagnostic| {
                diagnostic.message().contains("Core.checked_int32")
                    && diagnostic.message().contains(message)
            }),
            "replacing `{written}` with `{replacement}` should report {message}: {:#?}",
            failure.diagnostics(),
        );
    }
}

fn check(
    core_source: &str,
    c_source: &str,
    posix_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    // Scalar authentication uses the complete Core component, whose ordinary
    // bodies are checked under the production standard prelude.
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", core_source)
        .expect("the Core fixture should parse");
    let c =
        parse_plain_module(&mut sources, "<lace-c>", c_source).expect("the C fixture should parse");
    let posix = parse_plain_module(&mut sources, "<lace-posix>", posix_source)
        .expect("the POSIX fixture should parse");
    let posix_implementation = parse_plain_module(
        &mut sources,
        "<lace-posix-implementation>",
        POSIX_IMPLEMENTATION_SOURCE,
    )
    .expect("the private POSIX fixture should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the primary fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(1, core.module())];
    let c_chunks = [ModuleSyntaxInput::new(2, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(3, posix.module())];
    let posix_implementation_chunks = [ModuleSyntaxInput::new(4, posix_implementation.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [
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
    let catalog = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let roles = [
        EnvironmentModuleRole::Core,
        EnvironmentModuleRole::C,
        EnvironmentModuleRole::POSIX,
    ];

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
        .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
    )
}

fn semantic_error(failure: SemanticProgramCheckError) -> lace_sema::SemanticError {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the fixture should have valid compiler integration structure");
    };
    error
}
