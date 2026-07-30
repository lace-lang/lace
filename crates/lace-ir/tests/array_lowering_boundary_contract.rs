//! Fixed-array readiness at the checked-to-generic-LIR boundary.
//!
//! Semantic checking owns `Core.Array` before any executable representation
//! exists. This contract prevents the source-level structural family from
//! masquerading as an empty nominal product, tuple, or other already-supported
//! runtime type. Lowering fails atomically with a source diagnostic while the
//! generic-LIR vocabulary has no honest compact Array representation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn semantic_array_use_stops_at_the_generic_lir_readiness_boundary() {
    let source = "func preserve(value: Array<4, Int32>) -> Core.Array<4, Int32> { return value }\n";
    let (checked, primary_source) = check_source(source);

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("generic LIR must not invent an array representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one array occurrence should produce one readiness diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<4, Int32>`",
    );
    assert!(diagnostic
        .primary()
        .message()
        .contains("generic IR has no fixed-array representation"));
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("semantic checking accepted")));
    assert_eq!(
        diagnostic.primary().span().source_id(),
        primary_source,
        "readiness failure should remain anchored in the source that used Array",
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<4, Int32>").unwrap(),
        "a parameter occurrence should highlight its type expression",
    );
}

#[test]
fn bracket_array_spelling_reaches_the_same_readiness_boundary() {
    let source = "func preserve(value: Array [4] Int32) -> Unit { return }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("bracket spelling must not bypass the Array representation boundary");
    let [diagnostic] = error.diagnostics() else {
        panic!("one bracket Array type should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<4, Int32>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array [4] Int32").unwrap(),
        "the complete bracket type expression should own the lowering remedy",
    );
}

#[test]
fn an_inferred_array_literal_reaches_the_same_readiness_boundary() {
    let source = "func make() -> Unit {\n    let values = [1, 2]\n    return\n}\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("an inferred Array value must not bypass representation readiness");
    let [diagnostic] = error.diagnostics() else {
        panic!("one inferred Array type should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<2, Int>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("[1, 2]").unwrap(),
        "the inferred literal should own the lowering remedy when no type annotation exists",
    );
}

#[test]
fn an_annotation_and_literal_of_one_array_type_share_one_readiness_diagnostic() {
    let source = "func make() -> Unit {\n\
                      let values: Array<2, Int32> = [1, 2]\n\
                      return\n\
                  }\n";
    let (checked, _) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("one Array identity still lacks representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("the annotation and value should share canonical diagnostic deduplication");
    };

    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the explicit annotation should own the shared remedy",
    );
}

#[test]
fn a_return_array_diagnostic_uses_the_exact_result_type_expression() {
    let source = "enum Never {}\n\
                  func produce(value: Never) -> Array<4, Int32> { return match value {} }\n";
    let (checked, _) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("generic LIR must diagnose the unsupported result representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one result occurrence should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<4, Int32>").unwrap(),
        "the result annotation, rather than the full function, owns the remedy",
    );
}

#[test]
fn an_unused_core_array_family_is_inert_during_generic_lir_lowering() {
    let (checked, _) = check_source("func unaffected() -> Unit { return }\n");
    lace_ir::lower_checked_program(&checked)
        .expect("an unused structural-family declaration should demand no representation");
}

#[test]
fn a_nested_array_is_found_through_structural_type_children() {
    let (checked, primary_source) =
        check_source("func nested(value: (Bool, Array<2, Int32>)) -> Unit { return }\n");
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a tuple must not hide its fixed-array child from readiness");
    let [diagnostic] = error.diagnostics() else {
        panic!("one nested array occurrence should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<2, Int32>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
}

#[test]
fn enum_payloads_cannot_hide_arrays_from_inventory_lowering() {
    let source = "enum Wrapped { case Value(Array<2, Int32>) }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("an enum payload must not reach the array-unaware type copier");
    let [diagnostic] = error.diagnostics() else {
        panic!("one payload slot should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<2, Int32>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the payload annotation, rather than the enclosing enum, owns the remedy",
    );
}

#[test]
fn generic_struct_templates_cannot_hide_arrays_from_inventory_lowering() {
    let source = "struct Box<T: Type> { let values: Array<2, T> }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a generic field must not reach the array-unaware type copier");
    let [diagnostic] = error.diagnostics() else {
        panic!("one generic field should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<2, T>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, T>").unwrap(),
        "the field annotation, rather than the generic declaration, owns the remedy",
    );
}

#[test]
fn nominal_specialization_arguments_cannot_hide_arrays_from_lowering() {
    let source = "struct Box<T: Type> { let value: T }\n\
                  func preserve(value: Box<Array<2, Int32>>) -> Box<Array<2, Int32>> {\n\
                      return value\n\
                  }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a nominal specialization must expose its structural type argument");
    let [diagnostic] = error.diagnostics() else {
        panic!("one callable declaration should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<2, Int32>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the nested argument expression should own the remedy",
    );
}

#[test]
fn generic_parameter_classifiers_cannot_bypass_array_readiness() {
    let source = "func preserve<X: Array<2, Int32>>() -> Unit { return }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a generic binder classifier must not reach the array-unaware type copier");
    let [diagnostic] = error.diagnostics() else {
        panic!("one classifier Array should produce one readiness diagnostic");
    };

    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the exact classifier expression should own the lowering remedy",
    );
}

#[test]
fn generic_requirement_arguments_cannot_bypass_array_readiness() {
    let source = "interface Wraps<T: Type> {}\n\
                  func preserve<T: Wraps<Array<2, Int32>>>() -> Unit { return }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a proposition argument must not reach the array-unaware type copier");
    let [diagnostic] = error.diagnostics() else {
        panic!("one proposition Array should produce one readiness diagnostic");
    };

    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the exact proposition argument should own the lowering remedy",
    );
}

#[test]
fn selected_generic_call_arguments_cannot_bypass_array_readiness() {
    let source = "func observe<T: Type>() -> Int32 { return 0 }\n\
                  func use() -> Int32 { return observe<Array<2, Int32>>() }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a selected call environment must not reach the array-unaware type copier");
    let [diagnostic] = error.diagnostics() else {
        panic!("one call-site Array should produce one readiness diagnostic");
    };

    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the explicit generic argument should own the lowering remedy",
    );
}

#[test]
fn interface_requirement_signatures_share_the_array_readiness_boundary() {
    let source = "interface StoresArray { func store(this, value: Array<2, Int32>) -> Unit }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("a requirement contract must not claim an unsupported Array representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one requirement Array should produce one readiness diagnostic");
    };

    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<2, Int32>").unwrap(),
        "the requirement parameter annotation should own the lowering remedy",
    );
}

#[test]
fn a_materialized_callable_array_reaches_the_lir_boundary() {
    let source = "enum Never {}\n\
                  func make<N: Int, T: Type>(never: Never) -> Array<N, T> {\n\
                      return match never {}\n\
                  }\n\
                  func use(never: Never) -> Unit {\n\
                      let _ = make<3, Int32>(never)\n\
                  }\n";
    let (checked, primary_source) = check_source(source);
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("semantic substitution must precede the honest LIR readiness barrier");
    let [diagnostic] = error.diagnostics() else {
        panic!("the generic array result should produce one readiness diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent fixed-array runtime type `Core.Array<N, T>`",
    );
    assert_eq!(diagnostic.primary().span().source_id(), primary_source);
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("Array<N, T>").unwrap(),
        "the generic result contract should own the lowering remedy",
    );
}

fn check_source(source: &str) -> (lace_sema::CheckedProgram, lace_source::SourceID) {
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
    let primary = parse_plain_module(&mut sources, "unused-array.lace", source)
        .expect("the valid primary source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let known = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    let primary_source = primary.source_id();
    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("the source should check before the lowering boundary");
    (checked, primary_source)
}
