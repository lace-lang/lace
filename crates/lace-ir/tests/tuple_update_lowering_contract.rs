//! Public contracts for functional tuple-element update in Generic LIR.
//!
//! Source assignment designates a local-rooted place, while Generic LIR keeps
//! the local's current contents as an SSA value. Lowering evaluates the
//! replacement, reads every then-current containing aggregate, and rebuilds
//! nominal fields and structural tuple elements from the leaf upward. An
//! `UpdateTupleElement` is a pure value operation: it preserves unaffected tuple
//! elements, retains Unit as a logical operand, and carries the exact
//! structural ordinal.

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRDeclarationID,
    GenericLIRFunction, GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRValueID, MonomorphicLIRInstructionKind, MonomorphicLIRType,
};
use lace_sema::{check_module, CheckedProgram};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;

#[test]
fn direct_tuple_assignments_preserve_ordinals_and_logical_unit_replacement() {
    let lir = lower(
        "func replace(input: Tuple<Int32, Unit>, replacement: Int32) \
             -> Tuple<Int32, Unit> {\n\
             var current = input\n\
             current.0 = replacement\n\
             current.1 = ()\n\
             return current\n\
         }\n",
    );
    let replace = function_named(&lir, "replace");
    let [input, replacement] = replace.parameters() else {
        panic!("replace should retain its tuple and replacement inputs");
    };
    let [update_value, unit, update_unit] = replace.blocks()[0].instructions() else {
        panic!("the two assignments should emit update, Unit, and update operations");
    };

    assert_tuple_update(
        update_value,
        input.value(),
        0,
        replacement.value(),
        replace.return_type(),
    );
    assert!(matches!(
        unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_tuple_update(
        update_unit,
        update_value.result(),
        1,
        unit.result(),
        replace.return_type(),
    );
    assert!(dump_lir_program(&lir).contains("update tuple[1] in %2 with %3 : Tuple<Int32, Unit>"));
}

#[test]
fn a_mixed_path_captures_forward_and_rebuilds_in_exact_reverse_order() {
    let lir = lower(
        "struct Leaf { var value: Int32 }\n\
         struct Envelope { var payload: Tuple<Unit, Leaf> }\n\
         func replace(input: Envelope, replacement: Int32) -> Envelope {\n\
             var current = input\n\
             current.payload.1.value = replacement\n\
             return current\n\
         }\n",
    );
    let replace = function_named(&lir, "replace");
    let [input, replacement] = replace.parameters() else {
        panic!("replace should retain its aggregate and replacement inputs");
    };
    let [project_payload, project_leaf, update_value, update_leaf, update_payload] =
        replace.blocks()[0].instructions()
    else {
        panic!("mixed assignment should capture twice and rebuild three edges");
    };

    let GenericLIRInstructionKind::ProjectField { base, .. } = project_payload.kind() else {
        panic!("the outer nominal field should be captured first");
    };
    assert_eq!(*base, input.value());
    assert_tuple_projection(project_leaf, project_payload.result(), 1);
    let GenericLIRInstructionKind::UpdateField { base, value, .. } = update_value.kind() else {
        panic!("the terminal Leaf field should be rebuilt first");
    };
    assert_eq!(
        (*base, *value),
        (project_leaf.result(), replacement.value())
    );
    assert_tuple_update(
        update_leaf,
        project_payload.result(),
        1,
        update_value.result(),
        project_payload.result_type(),
    );
    let GenericLIRInstructionKind::UpdateField { base, value, .. } = update_payload.kind() else {
        panic!("the enclosing Envelope should be rebuilt last");
    };
    assert_eq!((*base, *value), (input.value(), update_leaf.result()));
    assert_eq!(update_payload.result_type(), replace.return_type());
}

#[test]
fn a_mixed_path_reads_containers_after_evaluating_one_effectful_rhs() {
    let lir = lower(
        "struct Leaf { var value: Int32 }\n\
         struct Envelope { var payload: Tuple<Unit, Leaf> }\n\
         func replacement(value: Int32) -> Int32 { return value }\n\
         func replace(input: Envelope, source: Int32) -> Envelope {\n\
             var current = input\n\
             current.payload.1.value = replacement(source)\n\
             return current\n\
         }\n",
    );
    let replace = function_named(&lir, "replace");
    let [input, source] = replace.parameters() else {
        panic!("replace should retain its aggregate and replacement inputs");
    };
    let [call, project_payload, project_leaf, update_value, update_leaf, update_payload] =
        replace.blocks()[0].instructions()
    else {
        panic!("mixed assignment should call once, read twice, and rebuild three edges");
    };

    let GenericLIRInstructionKind::Call { arguments, .. } = call.kind() else {
        panic!("the replacement expression should be evaluated exactly once");
    };
    assert_eq!(arguments, &[source.value()]);
    let GenericLIRInstructionKind::ProjectField { base, .. } = project_payload.kind() else {
        panic!("the outer nominal field should be read after the RHS call");
    };
    assert_eq!(*base, input.value());
    assert_tuple_projection(project_leaf, project_payload.result(), 1);
    let GenericLIRInstructionKind::UpdateField { base, value, .. } = update_value.kind() else {
        panic!("the terminal Leaf field should be rebuilt after the RHS call");
    };
    assert_eq!((*base, *value), (project_leaf.result(), call.result()));
    assert_tuple_update(
        update_leaf,
        project_payload.result(),
        1,
        update_value.result(),
        project_payload.result_type(),
    );
    let GenericLIRInstructionKind::UpdateField { base, value, .. } = update_payload.kind() else {
        panic!("the enclosing Envelope should be rebuilt last");
    };
    assert_eq!((*base, *value), (input.value(), update_leaf.result()));
}

#[test]
fn updating_one_tuple_local_leaves_an_independently_bound_copy_unchanged() {
    let lir = lower(
        "func observe(input: Tuple<Int32, Unit>, replacement: Int32) -> Int32 {\n\
             let original = input\n\
             var copied = original\n\
             copied.0 = replacement\n\
             return original.0\n\
         }\n",
    );
    let observe = function_named(&lir, "observe");
    let [input, replacement] = observe.parameters() else {
        panic!("observe should retain its tuple and replacement inputs");
    };
    let [update, original_value] = observe.blocks()[0].instructions() else {
        panic!("observe should rebuild the copy and then read the original");
    };
    assert_tuple_update(update, input.value(), 0, replacement.value(), input.type_());
    assert_tuple_projection(original_value, input.value(), 0);
}

#[test]
fn tuple_update_reaches_closed_monomorphic_lir_without_nominal_identity() {
    let lir = lower(
        "func replace(input: Tuple<Int32, Unit>, replacement: Int32) \
             -> Tuple<Int32, Unit> {\n\
             var current = input\n\
             current.0 = replacement\n\
             return current\n\
         }\n",
    );
    let monomorphic =
        monomorphize_lir(&lir).expect("reachable tuple update should enter monomorphic LIR");
    let update = monomorphic.functions()[0].blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::UpdateTupleElement { .. }
            )
        })
        .expect("replace should retain one sealed tuple update");
    let MonomorphicLIRInstructionKind::UpdateTupleElement { ordinal, .. } = update.kind() else {
        unreachable!("the preceding search found the tuple update")
    };

    assert_eq!(*ordinal, 0);
    assert!(matches!(update.result_type(), MonomorphicLIRType::Tuple(_)));
}

fn assert_tuple_projection(
    instruction: &GenericLIRInstruction,
    expected_base: GenericLIRValueID,
    expected_ordinal: usize,
) {
    let GenericLIRInstructionKind::ProjectTupleElement { base, ordinal } = instruction.kind()
    else {
        panic!("the instruction should project one tuple element");
    };
    assert_eq!((*base, *ordinal), (expected_base, expected_ordinal));
}

fn assert_tuple_update(
    instruction: &GenericLIRInstruction,
    expected_base: GenericLIRValueID,
    expected_ordinal: usize,
    expected_value: GenericLIRValueID,
    expected_type: lace_ir::GenericLIRType,
) {
    let GenericLIRInstructionKind::UpdateTupleElement {
        base,
        ordinal,
        value,
    } = instruction.kind()
    else {
        panic!("the instruction should rebuild one tuple element");
    };
    assert_eq!(
        (*base, *ordinal, *value),
        (expected_base, expected_ordinal, expected_value,)
    );
    assert_eq!(instruction.result_type(), expected_type);
}

fn function_named<'program>(
    lir: &'program GenericLIRProgram,
    expected: &str,
) -> &'program GenericLIRFunction {
    lir.functions()
        .iter()
        .find(|function| declaration_name(lir, function.declaration()) == expected)
        .unwrap_or_else(|| panic!("generic LIR should contain function `{expected}`"))
}

fn declaration_name(lir: &GenericLIRProgram, declaration: GenericLIRDeclarationID) -> &str {
    let declaration = lir
        .declaration(declaration)
        .expect("the declaration should belong to this LIR program");
    lir.binding(declaration.binding())
        .expect("the declaration binding should belong to this LIR program")
        .name()
        .text()
        .expect("the fixture declaration should have a written name")
}

fn lower(text: &str) -> GenericLIRProgram {
    lower_checked_program(&checked_program(text))
        .expect("the tuple update fixture should reach Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse("tuple-update-lowering-contract.lace", text);
    check_module(module.kernel_input(), module.module())
        .expect("the tuple update fixture should check")
}
