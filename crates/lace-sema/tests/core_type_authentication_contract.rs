//! Black-box authentication contracts for compiler-known Core type claims.
//!
//! A `core(...)` prefix is parsed source evidence, not authority. The semantic
//! seam below proves that only the exact compiler-selected Core component can
//! publish the structural `Array` constructor, scalar `Byte` identity, and
//! permanent `String` value identity. It also proves that automatic Core policy
//! projects those existing declarations into the primary root without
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
const VALID_BYTE_CLAIM: &str = "core(byte_type) type Byte;\n";
const VALID_STRING_CLAIMS: &str = "core(string_type) type String;\n\
    core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
    core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n";
const VALID_CORE_CLAIMS: &str = "core(array_type) type Array<N: Int, T>;\n\
    core(byte_type) type Byte;\n\
    core(string_type) type String;\n\
    core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
    core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n";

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
fn automatic_core_projects_authenticated_value_bindings_without_flattening_neighbors() {
    let checked = check(
        VALID_CORE_CLAIMS,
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
    let byte = checked
        .core()
        .byte_type()
        .expect("activated Core should publish its required Byte type");
    let string = checked
        .core()
        .string_type()
        .expect("activated Core should publish its required String type");

    assert_eq!(array.structural_type(), CoreStructuralType::Array);
    assert_eq!(array.module(), core.id());
    assert_eq!(array.parameter_names(), ["N", "T"]);
    assert_eq!(byte.module(), core.id());
    assert_eq!(
        checked.types().display(byte.checked_type()).to_string(),
        "Core.Byte",
    );
    assert_eq!(string.module(), core.id());
    assert_eq!(
        checked.types().display(string.checked_type()).to_string(),
        "Core.String",
    );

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
    let NameLookup::Unique(qualified_byte) = checked
        .declarations()
        .lookup_direct(core.declaration_scope(), "Byte")
    else {
        panic!("Core should retain one exact qualified Byte binding");
    };
    let NameLookup::Unique(bare_byte) = checked
        .declarations()
        .lookup_direct(checked.module_scope(), "Byte")
    else {
        panic!("automatic Core policy should project one bare Byte binding");
    };
    assert_eq!(qualified_byte.declaration(), byte.declaration());
    assert_eq!(bare_byte.declaration(), byte.declaration());
    let NameLookup::Unique(qualified_string) = checked
        .declarations()
        .lookup_direct(core.declaration_scope(), "String")
    else {
        panic!("Core should retain one exact qualified String binding");
    };
    let NameLookup::Unique(bare_string) = checked
        .declarations()
        .lookup_direct(checked.module_scope(), "String")
    else {
        panic!("automatic Core policy should project one bare String binding");
    };
    assert_eq!(qualified_string.declaration(), string.declaration());
    assert_eq!(bare_string.declaration(), string.declaration());
    assert_eq!(
        checked
            .declarations()
            .lookup_direct(checked.module_scope(), "Result"),
        NameLookup::NotFound,
        "the narrow Core type projections must not flatten adjacent declarations",
    );
}

#[test]
fn bracket_and_generic_spellings_have_one_canonical_array_identity() {
    let checked = check(
        VALID_CORE_CLAIMS,
        "",
        "func compare(\n\
         bracket: Array [2] Int32,\n\
         generic: Array<2, Int32>,\n\
         matrix_bracket: Array [2][3] Int32,\n\
         matrix_generic: Array<2, Array<3, Int32>>\n\
         ) -> Unit { return }\n",
        true,
    )
    .expect("both fixed-array spellings should resolve");
    let (_, function) = checked
        .function_definitions()
        .next()
        .expect("the fixture should retain its checked function");
    let [bracket, generic, matrix_bracket, matrix_generic] = function.parameters() else {
        panic!("the checked function should retain all four parameters");
    };

    assert_eq!(bracket.checked_type(), generic.checked_type());
    assert_eq!(matrix_bracket.checked_type(), matrix_generic.checked_type());
    assert_eq!(
        checked
            .types()
            .display(matrix_bracket.checked_type())
            .to_string(),
        "Core.Array<2, Core.Array<3, Int32>>",
        "dimensions should fold right in source order",
    );
}

#[test]
fn aliases_admit_bracket_array_types_through_the_shared_type_resolver() {
    let checked = check(
        VALID_CORE_CLAIMS,
        "",
        "alias Pair = Array [2] Int32\n\
         func preserve(value: Pair) -> Array<2, Int32> { return value }\n",
        true,
    )
    .expect("a bracket-array alias should denote the canonical structural type");
    let (_, function) = checked
        .function_definitions()
        .next()
        .expect("the fixture should retain its checked function");

    assert_eq!(
        function.parameters()[0].checked_type(),
        function.return_type(),
        "alias evaluation and direct generic spelling should converge on one type",
    );
}

#[test]
fn bracket_syntax_preserves_rigid_count_parameters() {
    let checked = check(
        VALID_CORE_CLAIMS,
        "",
        "func preserve<N: Int>(value: Array [N] Int32) -> Array<N, Int32> {\n\
             return value\n\
         }\n",
        true,
    )
    .expect("a bracket count should use the ordinary rigid Int parameter");
    let (_, function) = checked
        .function_definitions()
        .next()
        .expect("the fixture should retain its checked function");

    assert_eq!(
        function.parameters()[0].checked_type(),
        function.return_type(),
    );
}

#[test]
fn unknown_count_brackets_are_reserved_but_not_valid_array_types() {
    let error = check(
        VALID_CORE_CLAIMS,
        "",
        "func deferred(value: Array [] Int32) -> Unit { return }\n",
        true,
    )
    .expect_err("unknown-count Array syntax remains outside the fixed subset");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("unknown-count")
            && diagnostic.message().contains("not implemented")
            && diagnostic.primary().message().contains("fixed count")
    }));
}

#[test]
fn bracket_syntax_reuses_fixed_count_and_element_validation() {
    for (source, expected_message) in [
        (
            "func invalid(value: Array [-1] Int32) -> Unit { return }\n",
            "count must be non-negative",
        ),
        (
            "func invalid(value: Array [1] Type) -> Unit { return }\n",
            "requires a runtime data type",
        ),
    ] {
        let error = check(VALID_CORE_CLAIMS, "", source, true)
            .expect_err("bracket syntax must share the canonical Array argument rules");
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
}

#[test]
fn a_core_claim_copied_into_primary_source_has_no_authority() {
    let error = check(
        VALID_CORE_CLAIMS,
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
fn a_byte_claim_copied_into_primary_source_has_no_authority() {
    let error = check(VALID_CORE_CLAIMS, "", "core(byte_type) type Byte;\n", true)
        .expect_err("ordinary source cannot copy Core scalar authority");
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
fn a_string_claim_copied_into_primary_source_has_no_authority() {
    let error = check(
        VALID_CORE_CLAIMS,
        "",
        "core(string_type) type String;\n",
        true,
    )
    .expect_err("ordinary source cannot copy Core String authority");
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
fn malformed_missing_and_duplicate_string_roles_receive_focused_diagnostics() {
    for (string_claim, expected_message) in [
        ("core(string_type) type Text;\n", "must declare `String`"),
        (
            "core(string_type) type String<T>;\n",
            "cannot declare generic parameters",
        ),
    ] {
        let core_source = format!(
            "{VALID_ARRAY_CLAIM}{VALID_BYTE_CLAIM}{string_claim}\
             core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
             core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n"
        );
        let error = check(&core_source, "", "", false)
            .expect_err("a malformed authenticated Core String claim must fail");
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

    let missing = check(
        &format!("{VALID_ARRAY_CLAIM}{VALID_BYTE_CLAIM}"),
        "",
        "",
        false,
    )
    .expect_err("Core must declare its String role");
    let SemanticProgramCheckError::Semantic(missing) = missing else {
        panic!("the component inventory is structurally valid");
    };
    assert!(missing.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("missing") && diagnostic.message().contains("string_type")
    }));

    let duplicate = check(
        &format!(
            "{VALID_ARRAY_CLAIM}{VALID_BYTE_CLAIM}\
             core(string_type) type String;\n\
             core(string_type) type String;\n\
             core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n\
             core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;\n"
        ),
        "",
        "",
        false,
    )
    .expect_err("Core cannot claim the String role twice");
    let SemanticProgramCheckError::Semantic(duplicate) = duplicate else {
        panic!("the component inventory is structurally valid");
    };
    assert!(duplicate.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("duplicate")
            && diagnostic.message().contains("string_type")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn the_element_classifier_may_use_implicit_sugar_or_exact_kernel_type() {
    check(
        &format!(
            "core(array_type) type Array<N: Int, T: Type>;\n\
             {VALID_BYTE_CLAIM}{VALID_STRING_CLAIMS}"
        ),
        "",
        "",
        false,
    )
    .expect("an explicit exact kernel Type classifier should authenticate");
}

#[test]
fn malformed_missing_and_duplicate_byte_roles_receive_focused_diagnostics() {
    for (byte_claim, expected_message) in [
        ("core(byte_type) type Octet;\n", "must declare `Byte`"),
        (
            "core(byte_type) type Byte<T>;\n",
            "cannot declare generic parameters",
        ),
    ] {
        let core_source = format!("{VALID_ARRAY_CLAIM}{byte_claim}{VALID_STRING_CLAIMS}");
        let error = check(&core_source, "", "", false)
            .expect_err("a malformed authenticated Core Byte claim must fail");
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

    let missing = check(
        &format!("{VALID_ARRAY_CLAIM}{VALID_STRING_CLAIMS}"),
        "",
        "",
        false,
    )
    .expect_err("Core must declare its Byte role");
    let SemanticProgramCheckError::Semantic(missing) = missing else {
        panic!("the component inventory is structurally valid");
    };
    assert!(missing.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("missing") && diagnostic.message().contains("byte_type")
    }));

    let duplicate = check(
        &format!("{VALID_ARRAY_CLAIM}{VALID_BYTE_CLAIM}{VALID_BYTE_CLAIM}{VALID_STRING_CLAIMS}"),
        "",
        "",
        false,
    )
    .expect_err("Core cannot claim the Byte role twice");
    let SemanticProgramCheckError::Semantic(duplicate) = duplicate else {
        panic!("the component inventory is structurally valid");
    };
    assert!(duplicate.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("duplicate")
            && diagnostic.message().contains("byte_type")
            && diagnostic.secondary_labels().len() == 1
    }));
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
        let core_source = format!("{core_prefix}{VALID_BYTE_CLAIM}{VALID_STRING_CLAIMS}");
        let error = check(&core_source, "", "", false)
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

    let missing = check(
        &format!("{VALID_BYTE_CLAIM}{VALID_STRING_CLAIMS}"),
        "",
        "",
        false,
    )
    .expect_err("Core must declare its array role");
    let SemanticProgramCheckError::Semantic(missing) = missing else {
        panic!("the component inventory is structurally valid");
    };
    assert!(missing.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("missing") && diagnostic.message().contains("array_type")
    }));

    let duplicate = check(
        &format!("{VALID_ARRAY_CLAIM}{VALID_ARRAY_CLAIM}{VALID_BYTE_CLAIM}{VALID_STRING_CLAIMS}"),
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
    let error = check(
        VALID_CORE_CLAIMS,
        "",
        "struct Array {}\n\
         func use(value: Array [1] Int32) -> Unit { return }\n",
        true,
    )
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
fn automatic_byte_projection_diagnoses_a_primary_root_collision() {
    let error = check(
        VALID_CORE_CLAIMS,
        "",
        "struct Byte {}\n\
         func use(value: Byte) -> Unit { return }\n",
        true,
    )
    .expect_err("automatic Byte projection must not shadow a primary declaration");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("Byte")
            && diagnostic.message().contains("Core")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn automatic_string_projection_diagnoses_a_primary_root_collision() {
    let error = check(
        VALID_CORE_CLAIMS,
        "",
        "struct String {}\n\
         func use(value: String) -> Unit { return }\n",
        true,
    )
    .expect_err("automatic String projection must not shadow a primary declaration");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("String")
            && diagnostic.message().contains("Core")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn bracket_syntax_cannot_promote_a_same_spelled_visible_declaration() {
    let error = check(
        VALID_CORE_CLAIMS,
        "",
        "struct Array<N: Int, T> {}\n\
         func use(value: Array [1] Int32) -> Unit { return }\n",
        false,
    )
    .expect_err("bracket syntax must authenticate the declaration selected by lookup");
    let SemanticProgramCheckError::Semantic(error) = error else {
        panic!("the component inventory is structurally valid");
    };

    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("authenticated `Core.Array`")
            && diagnostic
                .primary()
                .message()
                .contains("different declaration")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn the_authenticated_family_name_must_be_unique_inside_core() {
    let error = check(VALID_CORE_CLAIMS, "struct Array {}\n", "", false)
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
