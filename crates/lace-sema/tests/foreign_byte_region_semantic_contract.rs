//! Black-box contracts for call-scoped C byte regions.
//!
//! Regions are foreign-call operands, not Lace values. These tests activate the
//! authentic Core and C components so success depends on exact Array/Byte or
//! String source identity and target-facility identity rather than copied
//! spelling. The positive matrix observes the bounds obligation retained in
//! HIR; the rejection matrix proves every partially known, necessarily invalid
//! interval fails before lowering.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, dump_hir_program, CheckedProgram, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    SemanticError, SemanticProgramCheckError, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");
const C_SOURCE: &str = include_str!("../../../stdlib/c.lace");
const FOREIGN_DECLARATION: &str = "import C\n\
foreign(\"C\", symbol: \"lace_inspect\")\n\
unsafe func inspect(from bytes: C.ReadOnlyByteRegion) -> C.Int;\n";

#[test]
fn region_operation_roles_do_not_trust_component_type_spelling() {
    let wrong_classifier = replace_once(
        C_SOURCE,
        "read_only_byte_region<N: builtin(Int)>",
        "read_only_byte_region<N: Int>",
    );
    let wrong_count_argument = replace_once(
        C_SOURCE,
        "from source: Core.Array<N, Core.Byte>",
        "from source: Core.Array<0, Core.Byte>",
    );
    let copied_byte = replace_once(
        &replace_once(C_SOURCE, "import Core", "import Core\nstruct Byte {}"),
        "from source: Core.Array<N, Core.Byte>",
        "from source: Core.Array<N, Byte>",
    );
    let shadowed_core = replace_once(C_SOURCE, "import Core", "import Core\nstruct Core {}");
    let wrong_bounds_carrier = replace_once(
        C_SOURCE,
        "from source: Core.Array<N, Core.Byte>,\n    starting_at start: builtin(Int)",
        "from source: Core.Array<N, Core.Byte>,\n    starting_at start: Int",
    );
    let wrong_result = replace_once(
        C_SOURCE,
        concat!(
            "from source: Core.Array<N, Core.Byte>,\n",
            "    starting_at start: builtin(Int),\n",
            "    count selected_count: builtin(Int)) -> ReadOnlyByteRegion;",
        ),
        concat!(
            "from source: Core.Array<N, Core.Byte>,\n",
            "    starting_at start: builtin(Int),\n",
            "    count selected_count: builtin(Int)) -> MutableByteRegion;",
        ),
    );
    let unqualified_string =
        replace_once(C_SOURCE, "from source: Core.String", "from source: String");
    let missing_string_overload = replace_once(
        C_SOURCE,
        concat!(
            "target(c_read_only_string_byte_region)\n",
            "func read_only_byte_region(\n",
            "    from source: Core.String,\n",
            "    starting_at start: builtin(Int),\n",
            "    count selected_count: builtin(Int)) -> ReadOnlyByteRegion;\n",
        ),
        "",
    );
    let partial_family = replace_once(
        C_SOURCE,
        concat!(
            "target(c_mutable_array_byte_region)\n",
            "func mutable_byte_region<N: builtin(Int)>(\n",
            "    into destination: inout Core.Array<N, Core.Byte>,\n",
            "    starting_at start: builtin(Int),\n",
            "    count selected_count: builtin(Int)) -> MutableByteRegion;\n",
        ),
        "",
    );

    for (source, expected_message) in [
        (
            wrong_classifier,
            "foreign byte-region operation `read_only_byte_region` has the wrong count classifier",
        ),
        (
            wrong_count_argument,
            "foreign byte-region operation `read_only_byte_region` has the wrong source type",
        ),
        (
            copied_byte,
            "foreign byte-region operation `read_only_byte_region` has the wrong source type",
        ),
        (
            shadowed_core,
            "foreign byte-region operation `read_only_byte_region` has the wrong source type",
        ),
        (
            wrong_bounds_carrier,
            "foreign byte-region operation `read_only_byte_region` has the wrong bounds type",
        ),
        (
            wrong_result,
            "foreign byte-region operation `read_only_byte_region` has the wrong result type",
        ),
        (
            unqualified_string,
            "foreign byte-region operation `read_only_byte_region` has the wrong source type",
        ),
        (
            partial_family,
            "compiler C component is missing foreign byte-region operation `c_mutable_array_byte_region`",
        ),
        (
            missing_string_overload,
            "compiler C component is missing foreign byte-region operation `c_read_only_string_byte_region`",
        ),
    ] {
        let error = semantic_error(
            check_with_c_source("", &source)
                .expect_err("a near-miss component signature must not acquire compiler authority"),
        );
        assert!(
            error
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.message() == expected_message),
            "expected `{expected_message}`, got {:#?}",
            error.diagnostics(),
        );
    }
}

#[test]
fn authenticated_region_operation_bucket_rejects_ordinary_members() {
    let source = format!(
        "{C_SOURCE}\n\
         func read_only_byte_region(from value: Core.String) -> Core.String {{\n\
             return value\n\
         }}\n",
    );
    let error = semantic_error(
        check_with_c_source("", &source)
            .expect_err("an ordinary function must not enter the authenticated region bucket"),
    );

    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message() == "duplicate declaration `read_only_byte_region`"
        }),
        "the mixed bucket should be rejected at its declarations: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn string_regions_select_by_exact_source_identity_and_never_defer_extent() {
    let checked = check(&format!(
        "{FOREIGN_DECLARATION}\
         func literal() -> C.Int {{\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: \"A\\0é\", starting_at: 1, count: 3))\n\
         }}\n\
         func transported(text: String, start: Int, count: Int) -> C.Int {{\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: text, starting_at: start, count: count))\n\
         }}\n\
         func generic_context<T: Type>(text: String) -> C.Int {{\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: text, starting_at: 0, count: 0))\n\
         }}\n"
    ))
    .expect("literal and transported String sources should select the authenticated overload");
    let dump = dump_hir_program(&checked);

    assert_eq!(
        dump.matches("read-only String source").count(),
        3,
        "HIR should retain String rather than an Array-shaped source:\n{dump}",
    );
    assert!(
        dump.contains("foreign byte region KnownInBounds { start: 1, count: 3 }"),
        "the exact four-byte literal should discharge its partial region:\n{dump}",
    );
    assert_eq!(
        dump.matches("foreign byte region RuntimeGuardRequired")
            .count(),
        2,
        "transported String descriptors should retain runtime count guards:\n{dump}",
    );
    assert!(
        !dump.contains("DeferredToSpecialization"),
        "String extent never depends on a generic specialization:\n{dump}",
    );
}

#[test]
fn static_string_region_failures_use_the_literal_utf8_extent() {
    for (start, count) in [(-1, 0), (4, 0), (0, 4), (2, 2), (0, -1)] {
        let error = semantic_error(
            check(&format!(
                "{FOREIGN_DECLARATION}\
                 func bad() -> C.Int {{\n\
                     return unsafe inspect(from: C.read_only_byte_region(\n\
                         from: \"abc\", starting_at: {start}, count: {count}))\n\
                 }}\n",
            ))
            .expect_err("a necessarily invalid literal String interval must be rejected"),
        );

        assert!(
            error.diagnostics().iter().any(|diagnostic| {
                diagnostic.message() == "byte-region bounds are statically out of range"
            }),
            "String interval ({start}, {count}) should receive the static bounds diagnostic: {:#?}",
            error.diagnostics(),
        );
    }
}

#[test]
fn read_only_string_overload_requires_the_authenticated_core_identity() {
    let error = semantic_error(
        check(&format!(
            "{FOREIGN_DECLARATION}\
             struct OtherString {{}}\n\
             func bad(text: OtherString) -> C.Int {{\n\
                 return unsafe inspect(from: C.read_only_byte_region(\n\
                     from: text, starting_at: 0, count: 0))\n\
             }}\n",
        ))
        .expect_err("a nominal lookalike must not select the Core.String overload"),
    );

    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message()
                == "read-only byte-region source must be a fixed Byte Array or String"
        }),
        "the copied nominal identity should receive the source-type diagnostic: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn string_cannot_back_a_mutable_region() {
    let error = semantic_error(
        check(
            "import C\n\
             foreign(\"C\", symbol: \"lace_mutate\")\n\
             unsafe func mutate(into bytes: C.MutableByteRegion);\n\
             func bad(text: inout String) {\n\
                 unsafe mutate(into: C.mutable_byte_region(\n\
                     into: inout text, starting_at: 0, count: 0))\n\
             }\n",
        )
        .expect_err("String storage must remain read-only at the foreign-region boundary"),
    );

    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message() == "mutable byte-region source must be a fixed Array"
        }),
        "the mutable String attempt should receive the Array-only diagnostic: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn array_and_string_read_only_regions_coexist_in_source_order() {
    check(
        "import C\n\
         foreign(\"C\", symbol: \"lace_mix\")\n\
         unsafe func mix(\n\
             first bytes: C.ReadOnlyByteRegion,\n\
             marker marker_value: C.Int,\n\
             second text: C.ReadOnlyByteRegion) -> C.Int;\n\
         func invoke(bytes: Array<4, Byte>, text: String, marker: C.Int) -> C.Int {\n\
             return unsafe mix(\n\
                 first: C.read_only_byte_region(\n\
                     from: bytes, starting_at: 1, count: 2),\n\
                 marker: marker,\n\
                 second: C.read_only_byte_region(\n\
                     from: text, starting_at: 0, count: 0))\n\
         }\n",
    )
    .expect("authenticated Array and String overloads should coexist in one foreign call");
}

#[test]
fn hir_distinguishes_discharged_runtime_and_specialization_bounds() {
    let checked = check(&format!(
        "{FOREIGN_DECLARATION}\
         func known(bytes: Array<4, Byte>) -> C.Int {{\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: 1, count: 2))\n\
         }}\n\
         func runtime(bytes: Array<4, Byte>, start: Int, count: Int) -> C.Int {{\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: start, count: count))\n\
         }}\n\
         func deferred<N: Int>(bytes: Array<N, Byte>) -> C.Int {{\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: 0, count: 0))\n\
         }}\n"
    ))
    .expect("valid static, runtime, and generic regions should all check");
    let dump = dump_hir_program(&checked);

    for evidence in [
        "KnownInBounds { start: 1, count: 2 }",
        "RuntimeGuardRequired",
        "DeferredToSpecialization { start: Some(0), count: Some(0) }",
    ] {
        assert!(
            dump.contains(&format!("foreign byte region {evidence}")),
            "HIR should retain `{evidence}`:\n{dump}",
        );
    }
}

#[test]
fn every_partially_known_necessary_bounds_failure_is_static() {
    for body in [
        "func bad(bytes: Array<4, Byte>, count: Int) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: -1, count: count))\n\
         }\n",
        "func bad(bytes: Array<4, Byte>, start: Int) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: start, count: -1))\n\
         }\n",
        "func bad(bytes: Array<4, Byte>, count: Int) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: 5, count: count))\n\
         }\n",
        "func bad(bytes: Array<4, Byte>, start: Int) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: start, count: 5))\n\
         }\n",
        "func bad<N: Int>(bytes: Array<N, Byte>) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: -1, count: 0))\n\
         }\n",
        "func bad<N: Int>(bytes: Array<N, Byte>) -> C.Int {\n\
             return unsafe inspect(from: C.read_only_byte_region(\n\
                 from: bytes, starting_at: 0, count: -1))\n\
         }\n",
    ] {
        let error = semantic_error(
            check(&format!("{FOREIGN_DECLARATION}{body}"))
                .expect_err("necessarily invalid bounds must fail semantic checking"),
        );
        assert!(
            error.diagnostics().iter().any(|diagnostic| {
                diagnostic.message() == "byte-region bounds are statically out of range"
            }),
            "the invalid interval should receive the focused static diagnostic: {:#?}",
            error.diagnostics(),
        );
    }
}

#[test]
fn region_capabilities_cannot_escape_into_ordinary_type_positions() {
    for (body, expected_message) in [
        (
            "func bad(value: C.ReadOnlyByteRegion) -> Unit { return }\n",
            "`C.ReadOnlyByteRegion` is only valid as a value-mode foreign parameter",
        ),
        (
            "func bad() -> C.MutableByteRegion { return () }\n",
            "`C.MutableByteRegion` cannot be a function result",
        ),
        (
            "alias Escaped = C.ReadOnlyByteRegion\n",
            "byte-region capabilities cannot be named by aliases",
        ),
        (
            "alias Escaped = Func (C.ReadOnlyByteRegion) -> Unit\n",
            "`C.ReadOnlyByteRegion` cannot be a function-type parameter",
        ),
        (
            "func bad(callback: Func (C.ReadOnlyByteRegion) -> Unit) { return }\n",
            "`C.ReadOnlyByteRegion` cannot be a function-type parameter",
        ),
        (
            "func bad() -> Func () -> C.MutableByteRegion { return () }\n",
            "`C.MutableByteRegion` cannot be a function-type result",
        ),
        (
            "struct Box<T> { let value: T }\n\
             alias Bad = Box<Func (C.ReadOnlyByteRegion) -> Unit>\n",
            "`C.ReadOnlyByteRegion` cannot be a function-type parameter",
        ),
        (
            "struct Bad { let region: C.MutableByteRegion }\n",
            "stored field annotation must denote a data type",
        ),
        (
            "enum Bad { case Region(C.ReadOnlyByteRegion) }\n",
            "enum payload annotation must denote a data type",
        ),
        (
            "struct Box<T> { let value: T }\n\
             alias Bad = Box<C.MutableByteRegion>\n",
            "byte-region capabilities cannot be used as generic arguments",
        ),
    ] {
        let error = semantic_error(
            check(&format!("import C\n{body}"))
                .expect_err("a region capability must not escape its direct foreign slot"),
        );
        assert!(
            error
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.message() == expected_message),
            "the escape should receive `{expected_message}`, got {:#?}",
            error.diagnostics(),
        );
    }
}

#[test]
fn a_foreign_region_parameter_must_name_the_authenticated_type_directly() {
    let error = semantic_error(
        check(
            "import C\n\
             alias RegionAlias = C.ReadOnlyByteRegion\n\
             foreign(\"C\", symbol: \"bad\")\n\
             unsafe func bad(from bytes: RegionAlias) -> C.Int;\n",
        )
        .expect_err("an alias must not reconstruct direct foreign capability authority"),
    );
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "byte-region capabilities cannot be named by aliases"
    }));
}

#[test]
fn distinct_whole_array_regions_coexist_with_mixed_logical_parameters() {
    check(
        "import C\n\
         foreign(\"C\", symbol: \"lace_mix\")\n\
         unsafe func mix(\n\
             prefix prefix_value: Unit,\n\
             first first_region: C.MutableByteRegion,\n\
             marker marker_value: C.Int,\n\
             second second_region: C.MutableByteRegion,\n\
             source source_region: C.ReadOnlyByteRegion,\n\
             suffix suffix_value: Unit) -> C.Int;\n\
         func invoke(\n\
             first: inout Array<4, Byte>,\n\
             second: inout Array<4, Byte>,\n\
             source: Array<4, Byte>,\n\
             marker: C.Int) -> C.Int {\n\
             return unsafe mix(\n\
                 prefix: (),\n\
                 first: C.mutable_byte_region(\n\
                     into: inout first, starting_at: 0, count: 2),\n\
                 marker: marker,\n\
                 second: C.mutable_byte_region(\n\
                     into: inout second, starting_at: 2, count: 2),\n\
                 source: C.read_only_byte_region(\n\
                     from: source, starting_at: 4, count: 0),\n\
                 suffix: ())\n\
         }\n",
    )
    .expect("distinct mutable roots and a read-only root should be pairwise disjoint");
}

#[test]
fn two_mutable_regions_cannot_borrow_the_same_array_in_one_call() {
    let error = semantic_error(
        check(
            "import C\n\
             foreign(\"C\", symbol: \"lace_pair\")\n\
             unsafe func pair(\n\
                 first first_region: C.MutableByteRegion,\n\
                 second second_region: C.MutableByteRegion);\n\
             func bad(bytes: inout Array<4, Byte>) {\n\
                 unsafe pair(\n\
                     first: C.mutable_byte_region(\n\
                         into: inout bytes, starting_at: 0, count: 2),\n\
                     second: C.mutable_byte_region(\n\
                         into: inout bytes, starting_at: 2, count: 2))\n\
             }\n",
        )
        .expect_err("whole-Array mutable regions overlap even for disjoint selected extents"),
    );
    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message() == "simultaneous `inout` arguments are not proven disjoint"
        }),
        "unexpected diagnostics: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn later_arguments_cannot_read_an_array_under_mutable_region_access() {
    let error = semantic_error(
        check(
            "import C\n\
             foreign(\"C\", symbol: \"lace_observe\")\n\
             unsafe func observe(\n\
                 into bytes: C.MutableByteRegion,\n\
                 from observed: C.ReadOnlyByteRegion);\n\
             func bad(bytes: inout Array<4, Byte>) {\n\
                 unsafe observe(\n\
                     into: C.mutable_byte_region(\n\
                         into: inout bytes, starting_at: 0, count: 4),\n\
                     from: C.read_only_byte_region(\n\
                         from: bytes, starting_at: 0, count: 4))\n\
             }\n",
        )
        .expect_err("later value evaluation must not overlap the active mutable region"),
    );
    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message() == "later argument conflicts with an active `inout` argument"
        }),
        "unexpected diagnostics: {:#?}",
        error.diagnostics(),
    );
}

#[test]
fn a_region_constructor_cannot_materialize_a_local_value() {
    let error = semantic_error(
        check(
            "import C\n\
             func bad(bytes: Array<4, Byte>) {\n\
                 let escaped = C.read_only_byte_region(\n\
                     from: bytes, starting_at: 0, count: 4)\n\
             }\n",
        )
        .expect_err("a constructor outside its foreign argument slot must not form a value"),
    );
    assert!(
        !error.diagnostics().is_empty(),
        "the failed escape should retain one focused source diagnostic",
    );
}

/// Checks one primary module under the same Core/C authority as the driver.
fn check(source: &str) -> Result<CheckedProgram, SemanticProgramCheckError> {
    check_with_c_source(source, C_SOURCE)
}

/// Checks with a caller-selected C component for authentication attacks.
///
/// Ordinary tests use the compiler-distributed source. Adversarial cases alter
/// one apparently plausible annotation while preserving the target role and
/// all remaining component structure, proving that exact declaration identity
/// rather than copied spelling closes the privileged binding path.
fn check_with_c_source(
    source: &str,
    c_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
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
    let c = parse_plain_module(&mut sources, "<lace-c>", c_source)
        .expect("the compiler-distributed C source should parse");
    let primary = parse_plain_module(&mut sources, "foreign-byte-region-contract.lace", source)
        .expect("the region contract source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let c_chunks = [ModuleSyntaxInput::new(0, c.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::Core,
            LogicalModuleSyntaxInput::new("Core", &core_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
    ];
    let known = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::Core, "Core"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
    ];
    let available = [EnvironmentModuleRole::Core, EnvironmentModuleRole::C];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new_for_target(
            resolve_target(Target::Host),
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&available)
        .with_automatic_environment_imports(&[EnvironmentModuleRole::Core]),
    )
}

fn replace_once(source: &str, pattern: &str, replacement: &str) -> String {
    assert_eq!(
        source.matches(pattern).count(),
        1,
        "an authentication mutation must name one exact source occurrence",
    );
    source.replacen(pattern, replacement, 1)
}

fn semantic_error(failure: SemanticProgramCheckError) -> SemanticError {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the region fixture should have valid compiler integration structure")
    };
    error
}
