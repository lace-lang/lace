//! Fixed arrays at the checked-to-generic-LIR boundary.
//!
//! Semantic `Core.Array` structure crosses this boundary directly. Written
//! type spellings, inferred literals, generic counts and elements, and nested
//! nominal uses all converge on one compact `ArrayType { count, element }`
//! term. Executable values retain ordered construction and type-derived count
//! operations without inventing N fields or lowering a place projection as an
//! aggregate read.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, lower_checked_program, GenericLIRCompileTimeTermKind,
    GenericLIRInstructionKind,
};
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn both_array_type_spellings_lower_to_compact_structural_terms() {
    let program = lower(
        "func generic(value: Array<4, Int32>) -> Array<4, Int32> { return value }\n\
         func bracket(value: Array [4] Int32) -> Array [4] Int32 { return value }\n",
    );
    let generic = function_named(&program, "generic");
    let bracket = function_named(&program, "bracket");

    assert_eq!(
        generic.parameters()[0].type_(),
        bracket.parameters()[0].type_()
    );
    assert_eq!(generic.return_type(), bracket.return_type());
    let term = program
        .term(generic.return_type().term())
        .expect("a lowered Array type belongs to its generic-LIR program");
    let GenericLIRCompileTimeTermKind::ArrayType { count, element } = term.kind() else {
        panic!("Core.Array should lower to compact structural Array LIR")
    };
    assert!(matches!(
        program
            .term(*count)
            .expect("the Array count belongs to this program")
            .kind(),
        GenericLIRCompileTimeTermKind::Concrete(_)
    ));
    assert!(matches!(
        program
            .term(element.term())
            .expect("the Array element belongs to this program")
            .kind(),
        GenericLIRCompileTimeTermKind::Concrete(_)
    ));
}

#[test]
fn generic_array_terms_retain_count_and_element_binders_once() {
    let program = lower(
        "func preserve<N: Int, T: Type>(value: Array<N, T>) -> Array<N, T> {\n\
             return value\n\
         }\n",
    );
    let function = function_named(&program, "preserve");
    let term = program
        .term(function.return_type().term())
        .expect("a generic Array type belongs to its program");
    let GenericLIRCompileTimeTermKind::ArrayType { count, element } = term.kind() else {
        panic!("a generic Array retains compact structure")
    };
    assert!(matches!(
        program.term(*count).map(|term| term.kind()),
        Some(GenericLIRCompileTimeTermKind::Binder(_))
    ));
    assert!(matches!(
        program.term(element.term()).map(|term| term.kind()),
        Some(GenericLIRCompileTimeTermKind::Binder(_))
    ));
}

#[test]
fn literal_construction_preserves_only_written_ordered_operands() {
    let program = lower(
        "func make(first: Int32, second: Int32) -> Array<2, Int32> {\n\
             return [first, second]\n\
         }\n",
    );
    let function = function_named(&program, "make");
    let instructions = function.blocks()[0].instructions();
    let [instruction] = instructions else {
        panic!("one literal should introduce one construction instruction")
    };
    let GenericLIRInstructionKind::ConstructArray { elements } = instruction.kind() else {
        panic!("an Array literal should lower as Array construction")
    };
    assert_eq!(
        elements,
        &function
            .parameters()
            .iter()
            .map(|parameter| parameter.value())
            .collect::<Vec<_>>()
    );
}

#[test]
fn count_retains_value_evaluation_but_does_not_read_a_place() {
    let program = lower(
        "func make(first: Int32, second: Int32) -> Array<2, Int32> {\n\
             return [first, second]\n\
         }\n\
         func from_place(values: Array<2, Int32>) -> Int {\n\
             var stored = values\n\
             return stored.count\n\
         }\n\
         func from_value(first: Int32, second: Int32) -> Int {\n\
             return make(first, second).count\n\
         }\n",
    );
    let place_count = only_array_count(function_named(&program, "from_place"));
    let value_count = only_array_count(function_named(&program, "from_value"));
    let GenericLIRInstructionKind::ArrayCount {
        evaluated_base: place_base,
        ..
    } = place_count.kind()
    else {
        unreachable!()
    };
    let GenericLIRInstructionKind::ArrayCount {
        evaluated_base: value_base,
        ..
    } = value_count.kind()
    else {
        unreachable!()
    };
    assert!(
        place_base.is_none(),
        "designating a parameter place for `.count` performs no aggregate read",
    );
    assert!(
        value_base.is_some(),
        "a value-producing base is evaluated and retained exactly once",
    );
}

#[test]
fn arrays_cross_nested_and_nominal_generic_type_inventories() {
    let program = lower(
        "struct Box<T: Type> { let value: T }\n\
         struct Stored<T: Type> { let values: Array<2, T> }\n\
         enum Wrapped { case Value(Array<2, Int32>) }\n\
         func nested(value: Box<Array<2, Int32>>) -> (Bool, Array<2, Int32>) {\n\
             return (true, value.value)\n\
         }\n",
    );
    let dump = dump_lir_program(&program);
    for expected in [
        "Array<2, T",
        "Array<2, Int32>",
        "Tuple<Bool, Array<2, Int32>>",
    ] {
        assert!(
            dump.contains(expected),
            "all inventories should retain `{expected}`:\n{dump}",
        );
    }
}

#[test]
fn checked_array_indexing_stops_at_an_explicit_generic_lir_boundary() {
    let checked = check(
        "func select(values: Array<2, Int32>, index: Int) -> Int32 {\n\
             return values[index]\n\
         }\n",
    );
    let error = lower_checked_program(&checked)
        .expect_err("the semantic Array-selection contract must not reach unsupported lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("one checked Array selection should produce one capability diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot yet represent fixed Array indexing"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this checked Array selection has no generic-LIR operation yet"
    );
    let [note] = diagnostic.notes() else {
        panic!("the capability boundary should explain the semantic/runtime split");
    };
    assert_eq!(
        note.message(),
        "semantic checking accepted this operation; this is a compiler capability limitation"
    );
}

fn only_array_count(function: &lace_ir::GenericLIRFunction) -> &lace_ir::GenericLIRInstruction {
    let matching = function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ArrayCount { .. }
            )
        })
        .collect::<Vec<_>>();
    let [instruction] = matching.as_slice() else {
        panic!("expected one Array count instruction")
    };
    instruction
}

fn function_named<'program>(
    program: &'program lace_ir::GenericLIRProgram,
    name: &str,
) -> &'program lace_ir::GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("expected one generic-LIR function named `{name}`"))
}

fn lower(source: &str) -> lace_ir::GenericLIRProgram {
    let checked = check(source);
    lower_checked_program(&checked).unwrap_or_else(|error| {
        panic!(
            "fixed arrays should lower to compact generic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn check(source: &str) -> lace_sema::CheckedProgram {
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
    let primary = parse_plain_module(&mut sources, "array-lowering.lace", source)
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
    check_semantic_program(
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
    .expect("the fixed-array source should pass semantic analysis")
}
