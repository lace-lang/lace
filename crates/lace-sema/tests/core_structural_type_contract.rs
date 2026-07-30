//! Black-box contracts for authenticated Core structural type-family claims.
//!
//! `core(array_type)` is parsed source evidence, not authority. The semantic
//! seam below proves that only the exact compiler-selected Core component can
//! publish the structural `Array` constructor, and that automatic Core policy
//! projects that one existing declaration into the primary root without
//! flattening adjacent Core vocabulary.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CoreStructuralType, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, NameLookup, ParsedScrapSyntaxInput, SemanticProgramCheckError,
    SemanticProgramInput, SemanticProgramInputError,
};
use lace_source::SourceManager;

const VALID_ARRAY_CLAIM: &str = "core(array_type) type Array<N: Int, T>;\n";

#[test]
fn activated_core_requires_a_parsed_source_chunk() {
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &[]),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];
    let input = SemanticProgramInput::new(
        None,
        &environments,
        LogicalModuleSyntaxInput::new("application", &[]),
        ParsedScrapSyntaxInput::empty(),
    )
    .with_known_environment_modules(&catalog)
    .with_available_environment_modules(&roles);

    assert_eq!(
        input.validate(),
        Err(
            SemanticProgramInputError::ActivatedEnvironmentRoleHasNoSourceChunk {
                role: EnvironmentModuleRole::Core,
            },
        ),
    );
}

#[test]
fn automatic_core_projects_the_authenticated_array_binding_without_flattening_neighbors() {
    let checked = check(
        VALID_ARRAY_CLAIM,
        "enum Result { case Success }\n",
        "",
        true,
    )
    .expect("the exact Core array claim should authenticate");
    let core = checked
        .environment_module(EnvironmentModuleRole::Core)
        .expect("the activated Core component should remain in the inventory");
    let array = checked
        .core()
        .array_constructor()
        .expect("activated Core should publish its required array constructor");

    assert_eq!(array.structural_type(), CoreStructuralType::Array);
    assert_eq!(array.module(), core.id());
    assert_eq!(array.parameter_names(), ["N", "T"]);

    let NameLookup::Unique(qualified) = checked
        .declarations()
        .lookup_direct(core.declaration_scope(), "Array")
    else {
        panic!("Core should retain one exact qualified Array binding");
    };
    let NameLookup::Unique(bare) = checked
        .declarations()
        .lookup_direct(checked.module_scope(), "Array")
    else {
        panic!("automatic Core policy should project one bare Array binding");
    };
    assert_eq!(qualified.declaration(), array.declaration());
    assert_eq!(bare.declaration(), array.declaration());
    assert_eq!(
        checked
            .declarations()
            .lookup_direct(checked.module_scope(), "Result"),
        NameLookup::NotFound,
        "the narrow Array projection must not flatten adjacent Core declarations",
    );
}

#[test]
fn a_core_claim_copied_into_primary_source_has_no_authority() {
    let error = check(
        VALID_ARRAY_CLAIM,
        "",
        "core(array_type) type Array<N: Int, T>;\n",
        true,
    )
    .expect_err("ordinary source cannot copy Core authority");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("`core`")
            && diagnostic.message().contains("Core")
            && diagnostic.message().contains("component")
    }));
}

#[test]
fn the_element_classifier_may_use_implicit_sugar_or_exact_kernel_type() {
    check(
        "core(array_type) type Array<N: Int, T: Type>;\n",
        "",
        "",
        false,
    )
    .expect("an explicit exact kernel Type classifier should authenticate");
}

#[test]
fn malformed_missing_and_duplicate_array_roles_receive_focused_diagnostics() {
    for (core_prefix, expected_message) in [
        (
            "core(array_type) type Other<N: Int, T>;\n",
            "must declare `Array`",
        ),
        (
            "core(array_type) type Array;\n",
            "requires exactly two generic parameters",
        ),
        (
            "core(array_type) type Array<N: Int>;\n",
            "requires exactly two generic parameters",
        ),
        (
            "core(array_type) type Array<Count: Int, T>;\n",
            "first parameter must be named `N`",
        ),
        (
            "core(array_type) type Array<N, T>;\n",
            "`N` requires a written classifier",
        ),
        (
            "core(array_type) type Array<N: Bool, T>;\n",
            "parameter classifiers must resolve to kernel `Int` and `Type`",
        ),
        (
            "core(array_type) type Array<N: Int, Element>;\n",
            "second parameter must be named `T`",
        ),
    ] {
        let error = check(core_prefix, "", "", false)
            .expect_err("a malformed authenticated Core claim must fail");
        let SemanticProgramCheckError::Semantic(error) = error else {
            panic!("the component inventory is structurally valid");
        };
        assert!(
            error
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.message().contains(expected_message)),
            "expected `{expected_message}` in {:#?}",
            error.diagnostics(),
        );
    }

    let missing = check("", "", "", false).expect_err("Core must declare its array role");
    let SemanticProgramCheckError::Semantic(missing) = missing else {
        panic!("the component inventory is structurally valid");
    };
    assert!(missing.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("missing") && diagnostic.message().contains("array_type")
    }));

    let duplicate = check(
        &format!("{VALID_ARRAY_CLAIM}{VALID_ARRAY_CLAIM}"),
        "",
        "",
        false,
    )
    .expect_err("Core cannot claim one structural role twice");
    let SemanticProgramCheckError::Semantic(duplicate) = duplicate else {
        panic!("the component inventory is structurally valid");
    };
    assert!(duplicate.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("duplicate")
            && diagnostic.message().contains("array_type")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn automatic_array_projection_diagnoses_a_primary_root_collision() {
    let error = check(VALID_ARRAY_CLAIM, "", "struct Array {}\n", true)
        .expect_err("automatic projection must not silently shadow a primary declaration");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("Array")
            && diagnostic.message().contains("Core")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn the_authenticated_family_name_must_be_unique_inside_core() {
    let error = check(VALID_ARRAY_CLAIM, "struct Array {}\n", "", false)
        .expect_err("an ordinary Core declaration must not compete with the structural family");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("Core.Array")
            && diagnostic.message().contains("conflicts")
            && diagnostic.secondary_labels().len() == 1
    }));
}

fn check(
    core_prefix: &str,
    core_suffix: &str,
    primary_source: &str,
    automatic: bool,
) -> Result<lace_sema::CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let core_source = format!("{core_prefix}{core_suffix}");
    let core = parse_plain_module(&mut sources, "<lace-core>", core_source)
        .expect("the Core fixture should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the primary fixture should parse");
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
    let input = SemanticProgramInput::new(
        None,
        &environment_modules,
        LogicalModuleSyntaxInput::new("application", &primary_chunks),
        ParsedScrapSyntaxInput::empty(),
    )
    .with_known_environment_modules(&catalog)
    .with_available_environment_modules(&roles);
    let input = if automatic {
        input.with_automatic_environment_imports(&roles)
    } else {
        input
    };

    check_semantic_program(lace_sema::KernelSyntaxInput::new(kernel.module()), input)
}
