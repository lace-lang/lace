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
    dump_lir_program, dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    MonomorphicLIRArrayBoundsEvidence, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRProgram, MonomorphicLIRStructuralType, MonomorphicLIRType,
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
fn repeated_arrays_preserve_one_operand_and_close_their_count_without_expansion() {
    let source = "func repeat<N: Int>(value: Int32) -> Array<N, Int32> { return [value; N] }\n\
         func use(value: Int32) -> Array<256, Int32> { return repeat<256>(value) }\n";
    let generic = lower(source);
    let generic_dump = dump_lir_program(&generic);
    assert!(
        generic_dump.contains("repeat array %0; N"),
        "generic LIR should retain one operand and its symbolic count:\n{generic_dump}",
    );

    let program = monomorphize_lir(&generic)
        .expect("the reachable repeated Array should specialize to a concrete count");
    let repeat = function_named(&program, "repeat");
    let instruction = only_instruction_matching(repeat, |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::RepeatArray { .. })
    });
    let MonomorphicLIRInstructionKind::RepeatArray { element, count } = instruction.kind() else {
        unreachable!("the selected instruction should be repeated Array construction")
    };
    assert_eq!(*element, repeat.parameters()[0].value());
    assert_eq!(*count, 256);
    let MonomorphicLIRType::Array(array) = instruction.result_type() else {
        panic!("a repeated Array instruction should produce one Array type")
    };
    assert_eq!(
        program
            .array_type(array)
            .expect("the repeated result should belong to this program")
            .count(),
        256,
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
fn specialization_resolves_generic_count_and_index_bounds_without_erasing_runtime_operands() {
    let source = "func select_count<N: Int>(values: Array<N, Int32>, index: Int) -> Int32 {\n\
             return values[index]\n\
         }\n\
         func use_count(values: Array<3, Int32>, index: Int) -> Int32 {\n\
             return select_count<3>(values, index)\n\
         }\n\
         func select_index<I: Int>(values: Array<3, Int32>) -> Int32 {\n\
             return values[I]\n\
         }\n\
         func use_index(values: Array<3, Int32>) -> Int32 {\n\
             return select_index<1>(values)\n\
         }\n";
    let generic = lower(source);
    let plan = plan_monomorphic_specializations(&generic)
        .expect("both reachable generic Array selections should close");
    let plan_dump = dump_monomorphization_plan(&generic, &plan);
    assert!(
        plan_dump.contains("[runtime guard]") && plan_dump.contains("[known index 1]"),
        "the plan dump should expose both discharged bounds states:\n{plan_dump}",
    );
    let specialized_dump = dump_type_specialized_lir(&generic, &plan);
    assert!(
        specialized_dump.contains("[runtime guard]")
            && specialized_dump.contains("[known index 1]"),
        "the private draft should expose both specialization-complete bounds states:\n{specialized_dump}",
    );

    let program =
        monomorphize_lir(&generic).expect("specialization-complete Array selections should seal");
    let monomorphic_dump = dump_monomorphic_lir(&program);
    assert!(
        monomorphic_dump.contains("[runtime guard]")
            && monomorphic_dump.contains("[known index 1]"),
        "the sealed dump should preserve both executable bounds states:\n{monomorphic_dump}",
    );
    let count_check = only_instruction_matching(function_named(&program, "select_count"), |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::CheckArrayIndex { .. })
    });
    let MonomorphicLIRInstructionKind::CheckArrayIndex {
        array,
        index,
        bounds_evidence,
    } = count_check.kind()
    else {
        unreachable!("the selected instruction is an Array index check")
    };
    assert_eq!(
        program
            .array_type(*array)
            .expect("the selected Array belongs to its monomorphic program")
            .count(),
        3,
    );
    assert_eq!(
        *bounds_evidence,
        MonomorphicLIRArrayBoundsEvidence::RuntimeGuardRequired,
    );
    let count_selection =
        only_instruction_matching(function_named(&program, "select_count"), |kind| {
            matches!(
                kind,
                MonomorphicLIRInstructionKind::SelectArrayElement { .. }
            )
        });
    let MonomorphicLIRInstructionKind::SelectArrayElement {
        base,
        checked_index,
        ..
    } = count_selection.kind()
    else {
        unreachable!("the selected instruction is an Array element selection")
    };
    assert_eq!(*checked_index, count_check.result());
    assert_ne!(
        base, index,
        "the dynamic selection retains distinct runtime base and index operands",
    );

    let known_check = only_instruction_matching(function_named(&program, "select_index"), |kind| {
        matches!(kind, MonomorphicLIRInstructionKind::CheckArrayIndex { .. })
    });
    let MonomorphicLIRInstructionKind::CheckArrayIndex {
        bounds_evidence, ..
    } = known_check.kind()
    else {
        unreachable!("the selected instruction is an Array index check")
    };
    assert_eq!(
        *bounds_evidence,
        MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index: 1 },
    );
}

#[test]
fn specialization_rejects_newly_known_invalid_indices_at_the_generic_index() {
    for (source, needle, expected_message, expected_label) in [
        (
            "func select<N: Int>(values: Array<N, Int32>, index: Int) -> Int32 {\n\
                 return values[index]\n\
             }\n\
             func use(values: Array<0, Int32>, index: Int) -> Int32 {\n\
                 return select<0>(values, index)\n\
             }\n",
            "values[index]",
            "cannot index an empty Array",
            "this Array has no elements",
        ),
        (
            "func select<I: Int>(values: Array<3, Int32>) -> Int32 {\n\
                 return values[I]\n\
             }\n\
             func use(values: Array<3, Int32>) -> Int32 {\n\
                 return select<-1>(values)\n\
             }\n",
            "values[I]",
            "array index -1 is out of range for 3 elements",
            "valid indices are 0 through 2",
        ),
        (
            "func select<I: Int>(values: Array<3, Int32>) -> Int32 {\n\
                 return values[I]\n\
             }\n\
             func use(values: Array<3, Int32>) -> Int32 {\n\
                 return select<3>(values)\n\
             }\n",
            "values[I]",
            "array index 3 is out of range for 3 elements",
            "valid indices are 0 through 2",
        ),
        (
            "func select<I: Int>(values: Array<3, Int32>) -> Int32 {\n\
                 return values[I]\n\
             }\n\
             func use(values: Array<3, Int32>) -> Int32 {\n\
                 return select<4>(values)\n\
             }\n",
            "values[I]",
            "array index 4 is out of range for 3 elements",
            "valid indices are 0 through 2",
        ),
    ] {
        let generic = lower(source);
        let error = plan_monomorphic_specializations(&generic)
            .expect_err("the reachable specialization makes this index necessarily invalid");
        let [diagnostic] = error.diagnostics() else {
            panic!("one invalid specialized selection should produce one diagnostic")
        };
        assert_eq!(diagnostic.message(), expected_message);
        assert_eq!(diagnostic.primary().message(), expected_label);
        let selection_offset = source
            .find(needle)
            .expect("the test source contains its generic selection");
        let index_start =
            selection_offset + needle.find('[').expect("the selection contains an index") + 1;
        let index_end =
            selection_offset + needle.find(']').expect("the selection closes its index");
        assert_eq!(diagnostic.primary().span().start().offset(), index_start);
        assert_eq!(diagnostic.primary().span().end().offset(), index_end,);
    }
}

#[test]
fn specialization_does_not_diagnose_a_deferred_index_in_a_pruned_arm() {
    let program = monomorphize(
        "enum Result<Value, Error> {\n\
             case Success(Value)\n\
             case Failure(Error)\n\
         }\n\
         enum Impossible {}\n\
         func select<I: Int, Error>(values: Array<3, Int32>, result: Result<Unit, Error>) -> Int32 {\n\
             match result {\n\
             case .Success(_): return values[0]\n\
             case .Failure(_): return values[I]\n\
             }\n\
         }\n\
         func use(values: Array<3, Int32>, result: Result<Unit, Impossible>) -> Int32 {\n\
             return select<3, Impossible>(values, result)\n\
         }\n",
    );
    let select = function_named(&program, "select");
    let checks = select
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::CheckArrayIndex { .. }
            )
        })
        .collect::<Vec<_>>();
    let [check] = checks.as_slice() else {
        panic!("only the possible Success arm should retain an Array index check")
    };
    let MonomorphicLIRInstructionKind::CheckArrayIndex {
        bounds_evidence, ..
    } = check.kind()
    else {
        unreachable!("the selected instruction is an Array index check")
    };
    assert_eq!(
        *bounds_evidence,
        MonomorphicLIRArrayBoundsEvidence::KnownInBounds { index: 0 },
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
