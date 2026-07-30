//! Compact fixed-array identity through specialization and monomorphic LIR.
//!
//! An `Array<N, T>` is one structural type with two pieces of metadata, not a
//! nominal product and not `N` synthesized fields. Generic LIR retains a
//! compile-time count term; specialization closes that term to a nonnegative
//! native cardinality; monomorphic LIR then publishes one canonical descriptor.
//! Literal construction and structural `count` remain ordinary typed
//! instructions without choosing addresses, pointer decay, or a foreign ABI.
//!
//! Runtime-layout dependencies are deliberately narrower than logical type
//! dependencies. A zero-count Array still remembers `T`, but no value of `T`
//! can inhabit its storage. The combined structural registry therefore orders
//! positive tuple/Array children before parents while omitting the zero Array's
//! element as a physical edge.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, lower_checked_program, monomorphize_lir,
    MonomorphicLIRFunction, MonomorphicLIRInstructionKind, MonomorphicLIRProgram,
    MonomorphicLIRStructuralType, MonomorphicLIRType,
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
fn array_literals_and_count_have_compact_generic_and_monomorphic_operations() {
    let source = "func make(first: Int32, second: Int32) -> Array<2, Int32> {\n\
                      return [first, second]\n\
                  }\n\
                  func count_place(values: Array<2, Int32>) -> Int {\n\
                      return values.count\n\
                  }\n\
                  func count_value(first: Int32, second: Int32) -> Int {\n\
                      return make(first, second).count\n\
                  }\n";
    let generic = lower(source);
    let generic_dump = dump_lir_program(&generic);
    for expected in [
        "Array<2, Int32>",
        "array(%0, %1) : Array<2, Int32>",
        "array count Array<2, Int32> : Int",
    ] {
        assert!(
            generic_dump.contains(expected),
            "generic Array LIR should retain `{expected}`:\n{generic_dump}",
        );
    }

    let program = monomorphize_lir(&generic)
        .unwrap_or_else(|error| panic!("fixed arrays should seal: {:?}", error.diagnostics()));
    let make = function_named(&program, "make");
    let construction = only_instruction_matching(make, |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::ConstructArray { .. })
    });
    let MonomorphicLIRInstructionKind::ConstructArray { elements } = construction.kind() else {
        unreachable!("the selected operation constructs an Array")
    };
    assert_eq!(
        elements,
        &make
            .parameters()
            .iter()
            .map(|parameter| parameter.value())
            .collect::<Vec<_>>(),
        "Array construction preserves exact source evaluation order",
    );

    let MonomorphicLIRType::Array(array) = construction.result_type() else {
        panic!("Array construction should produce a compact Array identity")
    };
    let descriptor = program
        .array_type(array)
        .expect("a program-owned Array identity resolves in the same program");
    assert_eq!(descriptor.count(), 2);
    assert_eq!(descriptor.element(), MonomorphicLIRType::Int32);
    assert!(descriptor.requires_runtime_layout());

    for function in [
        function_named(&program, "count_place"),
        function_named(&program, "count_value"),
    ] {
        let count = only_instruction_matching(function, |kind| {
            matches!(kind, MonomorphicLIRInstructionKind::ArrayCount { .. })
        });
        assert_eq!(count.result_type(), MonomorphicLIRType::Int);
    }
    let value_count = function_named(&program, "count_value");
    let instructions = value_count
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .collect::<Vec<_>>();
    let call_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call { .. }
            )
        })
        .expect("the value-base count evaluates its call");
    let count_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::ArrayCount { .. }
            )
        })
        .expect("the value-base count produces its structural result");
    assert!(
        call_position < count_position,
        "value-base effects execute before type-derived count materialization",
    );
}

#[test]
fn specialization_closes_symbolic_count_and_element_without_expansion() {
    let program = monomorphize(
        "func identity<N: Int, T: Type>(value: Array<N, T>) -> Array<N, T> {\n\
             return value\n\
         }\n\
         func use(value: Array<3, Unit>) -> Array<3, Unit> {\n\
             return identity<3, Unit>(value)\n\
         }\n",
    );
    let identity = function_named(&program, "identity");
    let MonomorphicLIRType::Array(array) = identity.return_type() else {
        panic!("the specialized generic result should be an Array")
    };
    let descriptor = program
        .array_type(array)
        .expect("the specialized Array identity belongs to its program");
    assert_eq!(descriptor.count(), 3);
    assert_eq!(descriptor.element(), MonomorphicLIRType::Unit);
    assert_eq!(identity.parameters()[0].type_(), identity.return_type());
    assert_eq!(
        program.array_types().len(),
        1,
        "equal closed `(N, T)` pairs share one descriptor instead of expanding into fields",
    );
}

#[test]
fn zero_count_retains_element_identity_without_a_runtime_layout_edge() {
    let program = monomorphize(
        "enum Never {}\n\
         func empty_int(value: Array<0, Int32>) -> Array<0, Int32> { return value }\n\
         func empty_unit(value: Array<0, Unit>) -> Array<0, Unit> { return value }\n\
         func empty_never(value: Array<0, Never>) -> Array<0, Never> { return value }\n\
         func units(a: Unit, b: Unit, c: Unit) -> Array<3, Unit> { return [a, b, c] }\n",
    );
    let empty_int = array_descriptor_for_return(&program, "empty_int");
    let empty_unit = array_descriptor_for_return(&program, "empty_unit");
    let empty_never = array_descriptor_for_return(&program, "empty_never");
    let units = array_descriptor_for_return(&program, "units");

    assert_eq!(empty_int.count(), 0);
    assert_eq!(empty_int.element(), MonomorphicLIRType::Int32);
    assert_eq!(empty_unit.count(), 0);
    assert_eq!(empty_unit.element(), MonomorphicLIRType::Unit);
    assert_eq!(empty_never.count(), 0);
    assert!(matches!(empty_never.element(), MonomorphicLIRType::Enum(_)));
    assert!(
        !empty_int.requires_element_runtime_layout()
            && !empty_unit.requires_element_runtime_layout()
            && !empty_never.requires_element_runtime_layout(),
        "zero Arrays retain logical T without demanding a physical T carrier",
    );
    assert_eq!(units.count(), 3);
    assert!(units.requires_element_runtime_layout());
    assert_ne!(
        function_named(&program, "empty_int").return_type(),
        function_named(&program, "empty_unit").return_type(),
        "equal zero-sized carriers do not collapse distinct Array element identities",
    );
    assert_ne!(
        function_named(&program, "empty_unit").return_type(),
        MonomorphicLIRType::Unit,
        "a zero Array remains a first-class materialized value",
    );
}

#[test]
fn mixed_tuple_array_layout_dependencies_share_one_child_first_order() {
    let program = monomorphize(
        "func nested(value: Array<2, Tuple<Array<3, Int32>, Unit>>) \
             -> Array<2, Tuple<Array<3, Int32>, Unit>> {\n\
             return value\n\
         }\n",
    );
    let structural = program.structural_types();
    assert_eq!(structural.len(), 3);
    assert!(matches!(
        structural[0],
        MonomorphicLIRStructuralType::Array(_)
    ));
    assert!(matches!(
        structural[1],
        MonomorphicLIRStructuralType::Tuple(_)
    ));
    assert!(matches!(
        structural[2],
        MonomorphicLIRStructuralType::Array(_)
    ));

    let dump = dump_monomorphic_lir(&program);
    assert!(dump.contains("Array<2, Tuple<Array<3, Int32>, Unit>>"));
}

fn array_descriptor_for_return<'program>(
    program: &'program MonomorphicLIRProgram,
    function: &str,
) -> &'program lace_ir::MonomorphicLIRArrayType {
    let MonomorphicLIRType::Array(array) = function_named(program, function).return_type() else {
        panic!("`{function}` should return an Array")
    };
    program
        .array_type(array)
        .expect("a returned Array identity resolves in its program")
}

fn only_instruction_matching(
    function: &MonomorphicLIRFunction,
    predicate: impl Fn(&MonomorphicLIRInstructionKind) -> bool,
) -> &lace_ir::MonomorphicLIRInstruction {
    let matching = function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter(|instruction| predicate(instruction.kind()))
        .collect::<Vec<_>>();
    let [instruction] = matching.as_slice() else {
        panic!(
            "expected one matching instruction in `{}`",
            function.display_name()
        )
    };
    instruction
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    let generic = lower(source);
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "fixed-array values should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn lower(source: &str) -> lace_ir::GenericLIRProgram {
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
    let primary = parse_plain_module(&mut sources, "array-monomorphization.lace", source)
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
    .expect("the Array contract should pass semantic analysis");
    lower_checked_program(&checked).unwrap_or_else(|error| {
        panic!(
            "fixed-array values should lower to generic LIR: {:?}",
            error.diagnostics()
        )
    })
}
