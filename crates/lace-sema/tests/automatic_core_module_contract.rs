//! Black-box semantic contracts for the automatically imported Core module.
//!
//! `Core` is compiler-distributed source, but it enters semantic checking
//! through the same logical-module and checked-import machinery as every other
//! module. Automatic policy makes only the namespace visible. Qualified
//! `Core.Result` uses therefore retain the environment module's exact enum,
//! case, and payload identities, while bare `Result` remains absent from the
//! primary lexical scope.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedModuleImportProvenance, CheckedProgram, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, HIRDeclaration, HIREnumCaseConstructionExpression, HIRExpression,
    HIRFunction, HIRMatchPattern, HIRStatement, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramCheckError, SemanticProgramInput, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

const QUALIFIED_RESULT_SOURCE: &str = "func success() -> Core.Result<Int32, Bool> {\n\
                                          return Core.Result<Int32, Bool>.Success(7)\n\
                                      }\n\
                                      func failure() -> Core.Result<Int32, Bool> {\n\
                                          return Core.Result<Int32, Bool>.Failure(false)\n\
                                      }\n\
                                      func inspect(value: Core.Result<Int32, Bool>) -> Int32 {\n\
                                          return match value {\n\
                                          case .Success(let result): result\n\
                                          case .Failure(_): 0\n\
                                          }\n\
                                      }\n";

#[test]
fn automatic_core_exposes_qualified_result_without_flattening_its_vocabulary() {
    let checked = check_with_automatic_core(QUALIFIED_RESULT_SOURCE)
        .expect("qualified Result construction and matching should check");
    let core = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the exact automatic target should remain in the inventory");
    let primary = checked.primary_module();
    let edge = checked
        .module_inventory()
        .module_imports()
        .edge(primary.id(), core.id())
        .expect("automatic policy should create an ordinary direct edge");

    assert_eq!(edge.module_name().as_str(), "Core");
    assert_eq!(
        edge.provenances(),
        &[CheckedModuleImportProvenance::Automatic {
            role: EnvironmentModuleRole::Core,
        }]
    );
    assert_eq!(
        checked
            .module_inventory()
            .module_imports()
            .visible_module(primary.id(), "Core"),
        Some(core.id()),
    );
    assert_eq!(
        checked
            .declarations()
            .lookup(primary.declaration_scope(), "Result"),
        NameLookup::NotFound,
        "automatic namespace import must not flatten Core declarations",
    );

    let core_hir = core.hir().expect("ordinary Core source should retain HIR");
    let [result] = core_hir.nominal_enums() else {
        panic!("Core should publish exactly its Result enum");
    };
    let result_definition = checked
        .enums()
        .definition(*result)
        .expect("the Core-owned enum identity should resolve");
    let [success_case, failure_case] = result_definition.cases() else {
        panic!("Result should retain Success and Failure in source order");
    };

    let success = returned_construction(function_named(&checked, "success"));
    let failure = returned_construction(function_named(&checked, "failure"));
    assert_eq!(success.case(), success_case.id());
    assert_eq!(failure.case(), failure_case.id());
    assert_eq!(success.case().owner(), *result);
    assert_eq!(failure.case().owner(), *result);
    assert_eq!(
        checked.types().display(success.checked_type()).to_string(),
        "Core.Result<Int32, Bool>",
    );
    assert_eq!(success.initializers()[0].slot().case(), success_case.id());
    assert_eq!(success.initializers()[0].slot().ordinal(), 0);
    assert_eq!(failure.initializers()[0].slot().case(), failure_case.id());
    assert_eq!(failure.initializers()[0].slot().ordinal(), 0);

    let matched = returned_match_expression(function_named(&checked, "inspect"));
    assert_eq!(
        checked
            .types()
            .display(matched.scrutinee().checked_type())
            .to_string(),
        "Core.Result<Int32, Bool>",
    );
    assert_eq!(
        matched
            .arms()
            .iter()
            .map(|arm| {
                let HIRMatchPattern::EnumCase { case, payload, .. } = arm.pattern() else {
                    panic!("each Result arm should retain an exact enum-case pattern");
                };
                let [payload] = payload.as_ref() else {
                    panic!("each Result arm should retain one payload position");
                };
                assert_eq!(payload.slot().case(), *case);
                *case
            })
            .collect::<Vec<_>>(),
        [success_case.id(), failure_case.id()],
    );
}

#[test]
fn unqualified_result_is_rejected_even_though_core_is_automatic() {
    let failure = check_with_automatic_core(
        "func bad() -> Unit {\n\
             let value = Result\n\
             return\n\
         }\n",
    )
    .expect_err("automatic import should not make bare Result visible");
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the valid program input should fail during semantic checking");
    };

    assert!(
        error
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message().contains("Result")),
        "the source diagnostic should identify the unavailable bare name: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn equal_core_source_receives_distinct_enum_and_case_identities_per_program_owner() {
    let first = check_with_automatic_core(QUALIFIED_RESULT_SOURCE)
        .expect("the first semantic owner should check");
    let second = check_with_automatic_core(QUALIFIED_RESULT_SOURCE)
        .expect("the second semantic owner should check");
    let first_result = core_result(&first);
    let second_result = core_result(&second);
    let first_success = returned_construction(function_named(&first, "success"));
    let second_success = returned_construction(function_named(&second, "success"));

    assert_ne!(
        first_result, second_result,
        "equal source declarations in different checked programs must not share nominal identity",
    );
    assert_ne!(
        first_success.case(),
        second_success.case(),
        "case identity includes the exact semantic-program owner",
    );
    assert_eq!(first_success.case().owner(), first_result);
    assert_eq!(second_success.case().owner(), second_result);
}

fn check_with_automatic_core(
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the embedded prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the ordinary Core source should parse");
    let primary = parse_plain_module(&mut sources, "automatic-core-primary.lace", primary_source)
        .expect("the primary source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
}

fn core_result(program: &CheckedProgram) -> lace_sema::EnumID {
    let core = program
        .environment_module(EnvironmentModuleRole::Core)
        .and_then(|module| module.hir())
        .expect("Core should retain ordinary HIR");
    let [result] = core.nominal_enums() else {
        panic!("Core should publish exactly Result");
    };
    *result
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_construction(function: &HIRFunction) -> &HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(statement.expression())
    else {
        panic!("the fixture function should return one enum construction");
    };
    construction
}

fn returned_match_expression(function: &HIRFunction) -> &lace_sema::HIRMatchExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::Match(matched) = strip_identity_coercions(statement.expression()) else {
        panic!("the fixture function should return one match expression");
    };
    matched
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}
