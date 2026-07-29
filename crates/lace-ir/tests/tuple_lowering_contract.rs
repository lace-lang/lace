//! Public generic-LIR contracts for structural tuple types and values.
//!
//! Checked HIR has already resolved one canonical ordered product type and each
//! positional selection. Generic lowering preserves that meaning without
//! manufacturing nominal declarations or layout identities: tuple types remain
//! recursive compile-time structure, while construction and projection name
//! only ordered SSA values and logical ordinals. Unit keeps its existing exact
//! empty-product path.

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRBuiltinType,
    GenericLIRCallableReference, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIRDeclarationID, GenericLIRFunction, GenericLIRInstruction, GenericLIRInstructionKind,
    GenericLIRProgram, GenericLIRType, MonomorphicLIRType,
};
use lace_sema::{check_module, CheckedProgram};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

#[test]
fn singleton_and_nested_generic_tuple_types_remain_recursive_structure() {
    let program = lower(
        "func nest<T : Type>(value: T) -> Tuple<Tuple<T>, T> {\n\
             return (Tuple(value), value)\n\
         }\n",
    );
    let nest = function_named(&program, "nest");
    let [value] = nest.parameters() else {
        panic!("nest should retain its one runtime parameter");
    };
    let [singleton, outer] = tuple_type_elements(&program, nest.return_type()) else {
        panic!("nest should return one two-element structural tuple type");
    };
    let [nested_element] = tuple_type_elements(&program, *singleton) else {
        panic!("the first result element should retain a singleton tuple");
    };

    assert_eq!(*nested_element, value.type_());
    assert_eq!(*outer, value.type_());
    assert!(matches!(
        compile_time_kind(&program, value.type_()),
        GenericLIRCompileTimeTermKind::Binder(_)
    ));

    let instructions = nest.blocks()[0].instructions();
    let [inner_construction, outer_construction] = instructions else {
        panic!("nest should construct the inner singleton before the outer tuple");
    };
    assert_tuple_construction(inner_construction, &[value.value()], *singleton);
    assert_tuple_construction(
        outer_construction,
        &[inner_construction.result(), value.value()],
        nest.return_type(),
    );
}

#[test]
fn construction_evaluates_every_operand_left_to_right_before_forming_the_tuple() {
    let source = "func first() -> Int32 { return 1 }\n\
                  func second() -> Int32 { return 2 }\n\
                  func make() -> Tuple<Int32, Unit, Int32> {\n\
                      return (first(), (), second())\n\
                  }\n";
    let program = lower(source);
    let make = function_named(&program, "make");
    let [first_call, marker, second_call, construction] = make.blocks()[0].instructions() else {
        panic!("make should evaluate three operands and then construct their tuple");
    };

    assert_called_name(&program, first_call, "first");
    assert!(matches!(
        marker.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_called_name(&program, second_call, "second");
    assert_tuple_construction(
        construction,
        &[first_call.result(), marker.result(), second_call.result()],
        make.return_type(),
    );
    assert_eq!(source_text(source, construction), "(first(), (), second())");
    assert!(
        dump_lir_program(&program).contains("%3 = tuple(%0, %1, %2) : Tuple<Int32, Unit, Int32>")
    );
}

#[test]
fn nested_projection_retains_ordinals_result_types_and_source_spans() {
    let source = "func read<T : Type>(value: Tuple<Tuple<T>, Unit>) -> T { return value.0.0 }\n";
    let program = lower(source);
    let read = function_named(&program, "read");
    let [parameter] = read.parameters() else {
        panic!("read should retain its tuple parameter");
    };
    let [inner_type, unit_type] = tuple_type_elements(&program, parameter.type_()) else {
        panic!("read should receive a two-element structural tuple");
    };
    assert_builtin_type(&program, *unit_type, GenericLIRBuiltinType::Unit);
    let [first_projection, second_projection] = read.blocks()[0].instructions() else {
        panic!("nested source selection should emit one projection per tuple edge");
    };

    assert_tuple_projection(first_projection, parameter.value(), 0, *inner_type);
    assert_eq!(source_text(source, first_projection), "value.0");
    assert_tuple_projection(
        second_projection,
        first_projection.result(),
        0,
        read.return_type(),
    );
    assert_eq!(source_text(source, second_projection), "value.0.0");
    assert!(dump_lir_program(&program).contains("%2 = project tuple[0] from %1 : T"));
}

#[test]
fn empty_and_nonempty_all_unit_products_keep_distinct_generic_lir_paths() {
    let program = lower(
        "func empty() -> Tuple<> { return Tuple() }\n\
         func markers() -> Tuple<Unit, Unit> { return ((), ()) }\n",
    );
    let empty = function_named(&program, "empty");
    let markers = function_named(&program, "markers");

    assert_builtin_type(&program, empty.return_type(), GenericLIRBuiltinType::Unit);
    assert!(matches!(
        empty.blocks()[0].instructions()[0].kind(),
        GenericLIRInstructionKind::UnitConstant
    ));

    let [first, second] = tuple_type_elements(&program, markers.return_type()) else {
        panic!("the nonempty all-Unit product must remain a two-element tuple type");
    };
    assert_builtin_type(&program, *first, GenericLIRBuiltinType::Unit);
    assert_builtin_type(&program, *second, GenericLIRBuiltinType::Unit);
    let [first_unit, second_unit, construction] = markers.blocks()[0].instructions() else {
        panic!("both Unit operands should remain logical values before tuple construction");
    };
    assert!(matches!(
        first_unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert!(matches!(
        second_unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_tuple_construction(
        construction,
        &[first_unit.result(), second_unit.result()],
        markers.return_type(),
    );
}

#[test]
fn structural_tuple_runtime_crosses_the_monomorphic_boundary_without_nominalization() {
    let program = lower(
        "func identity(value: Tuple<Int32, Unit>) -> Tuple<Int32, Unit> {\n\
             return value\n\
         }\n",
    );
    let sealed =
        monomorphize_lir(&program).expect("structural tuples should reach monomorphic LIR");
    let identity = sealed
        .functions()
        .iter()
        .find(|function| function.display_name() == "identity")
        .expect("the identity function should remain reachable");
    let MonomorphicLIRType::Tuple(tuple) = identity.return_type() else {
        panic!("the nonempty tuple should retain structural monomorphic identity")
    };
    assert_eq!(
        sealed
            .tuple_type(tuple)
            .expect("the returned tuple type should resolve in its program")
            .elements(),
        &[MonomorphicLIRType::Int32, MonomorphicLIRType::Unit],
    );
}

fn assert_tuple_construction(
    instruction: &GenericLIRInstruction,
    expected_elements: &[lace_ir::GenericLIRValueID],
    expected_type: GenericLIRType,
) {
    let GenericLIRInstructionKind::ConstructTuple { elements } = instruction.kind() else {
        panic!("the instruction should construct one structural tuple");
    };
    assert_eq!(elements, expected_elements);
    assert_eq!(instruction.result_type(), expected_type);
}

fn assert_tuple_projection(
    instruction: &GenericLIRInstruction,
    expected_base: lace_ir::GenericLIRValueID,
    expected_ordinal: usize,
    expected_type: GenericLIRType,
) {
    let GenericLIRInstructionKind::ProjectTupleElement { base, ordinal } = instruction.kind()
    else {
        panic!("the instruction should project one structural tuple element");
    };
    assert_eq!((*base, *ordinal), (expected_base, expected_ordinal));
    assert_eq!(instruction.result_type(), expected_type);
}

fn assert_called_name(
    program: &GenericLIRProgram,
    instruction: &GenericLIRInstruction,
    expected: &str,
) {
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(reference),
        ..
    } = instruction.kind()
    else {
        panic!("`{expected}` should be evaluated through an ordinary call");
    };
    let function = program
        .function(reference.template())
        .expect("the called template should belong to this generic-LIR program");
    assert_eq!(declaration_name(program, function.declaration()), expected);
}

fn tuple_type_elements(program: &GenericLIRProgram, type_: GenericLIRType) -> &[GenericLIRType] {
    let GenericLIRCompileTimeTermKind::TupleType { elements } = compile_time_kind(program, type_)
    else {
        panic!("the type should remain structural tuple compile-time data");
    };
    elements
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    assert_eq!(
        compile_time_kind(program, type_),
        &GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(expected))
    );
}

fn compile_time_kind(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
) -> &GenericLIRCompileTimeTermKind {
    program
        .term(type_.term())
        .expect("the type term should belong to this generic-LIR program")
        .kind()
}

fn source_text<'source>(source: &'source str, instruction: &GenericLIRInstruction) -> &'source str {
    let span = instruction
        .source_span()
        .expect("source tuple operations should retain their complete extent");
    &source[span.start().offset()..span.end().offset()]
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| declaration_name(program, function.declaration()) == expected_name)
        .unwrap_or_else(|| panic!("expected lowered function `{expected_name}`"))
}

fn declaration_name(program: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    let declaration = program
        .declaration(declaration)
        .expect("the declaration should belong to this generic-LIR program");
    program
        .binding(declaration.binding())
        .expect("the declaration binding should belong to this generic-LIR program")
        .name()
        .text()
        .expect("the fixture declaration should have a written name")
}

fn lower(source: &str) -> GenericLIRProgram {
    let checked = checked_program(source);
    lower_checked_program(&checked).expect("the tuple fixture should reach generic LIR")
}

fn checked_program(source: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse("tuple-lowering-contract.lace", source);
    check_module(module.kernel_input(), module.module())
        .expect("the tuple fixture should pass semantic checking")
}
