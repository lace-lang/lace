//! Black-box generic-LIR contracts for tuple binding decomposition.
//!
//! Binding lowering evaluates the initializer once, then projects each
//! non-wildcard child from its immediate parent tuple in source order. The
//! flat and nested cases inspect those projection bases and ordinals, along
//! with the use of a named leaf's projected value by a later local read.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    GenericLIRCallableReference, GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRTerminatorKind,
};

#[test]
fn tuple_binding_evaluates_one_initializer_then_projects_named_leaves_in_order() {
    let program = lower(
        "func make(left: Int32, right: Int32) -> Tuple<Int32, Unit, Int32> {\n\
             return (left, (), right)\n\
         }\n\
         func unpack() -> Int32 {\n\
             let (left, _, right) = make(20, 3)\n\
             return right\n\
         }\n",
    );
    let make = function_named(&program, "make");
    let unpack = function_named(&program, "unpack");
    let [block] = unpack.blocks() else {
        panic!("unpack should lower to one straight-line block")
    };
    let [left_literal, right_literal, call, left_projection, right_projection] =
        block.instructions()
    else {
        panic!("the source should emit two literals, one call, and two named projections")
    };

    assert!(matches!(
        left_literal.kind(),
        GenericLIRInstructionKind::IntegerConstant(20)
    ));
    assert!(matches!(
        right_literal.kind(),
        GenericLIRInstructionKind::IntegerConstant(3)
    ));
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(target),
        arguments,
        ..
    } = call.kind()
    else {
        panic!("the tuple initializer should remain one direct call")
    };
    assert_eq!(target.template(), make.id());
    assert_eq!(
        arguments,
        &[left_literal.result(), right_literal.result()],
        "the call should consume the two written arguments once"
    );
    assert!(matches!(
        left_projection.kind(),
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal: 0 }
            if *base == call.result()
    ));
    assert!(matches!(
        right_projection.kind(),
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal: 2 }
            if *base == call.result()
    ));
    let GenericLIRTerminatorKind::Return(value) = block.terminator().kind() else {
        panic!("unpack should end by returning its right local")
    };
    assert_eq!(*value, right_projection.result());
}

#[test]
fn nested_tuple_binding_projects_each_child_from_its_parent_value() {
    let program = lower(
        "func make() -> Tuple<Int32, Tuple<Int32, Unit, Int32>> {\n\
             return (5, (7, (), 11))\n\
         }\n\
         func unpack() -> Int32 {\n\
             let (header, (left, _, right)): Tuple<Int32, Tuple<Int32, Unit, Int32>> = make()\n\
             return right\n\
         }\n",
    );
    let make = function_named(&program, "make");
    let unpack = function_named(&program, "unpack");
    let [block] = unpack.blocks() else {
        panic!("unpack should lower to one straight-line block")
    };
    let [call, header_projection, inner_tuple_projection, left_projection, right_projection] =
        block.instructions()
    else {
        panic!("unpack should emit one call and four projections, skipping the wildcard")
    };

    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(target),
        arguments,
        ..
    } = call.kind()
    else {
        panic!("the nested tuple initializer should remain one direct call")
    };
    assert_eq!(target.template(), make.id());
    assert!(arguments.is_empty());

    assert!(matches!(
        header_projection.kind(),
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal: 0 }
            if *base == call.result()
    ));
    assert!(matches!(
        inner_tuple_projection.kind(),
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal: 1 }
            if *base == call.result()
    ));
    assert!(matches!(
        left_projection.kind(),
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal: 0 }
            if *base == inner_tuple_projection.result()
    ));
    assert!(matches!(
        right_projection.kind(),
        GenericLIRInstructionKind::ProjectTupleElement { base, ordinal: 2 }
            if *base == inner_tuple_projection.result()
    ));
    let GenericLIRTerminatorKind::Return(value) = block.terminator().kind() else {
        panic!("unpack should end by returning its right local")
    };
    assert_eq!(*value, right_projection.result());
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = StandardKernelModule::parse(file!(), source);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the tuple-binding lowering source should check");
    lace_ir::lower_checked_program(&checked).expect("tuple bindings should lower to generic LIR")
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            let declaration = program
                .declaration(function.declaration())
                .expect("a function belongs to its generic LIR program");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("generic LIR should contain `{expected_name}`"))
}
