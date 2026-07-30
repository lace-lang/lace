//! Cross-phase contracts for direct synchronous `inout` lowering.
//!
//! Checked HIR designates caller places, but every LIR phase remains an SSA
//! value model. A callee receives each `inout` parameter's initial value and
//! returns one hidden structural tuple containing its logical result followed
//! by the final values of its `inout` parameters. The caller projects that
//! outcome only after normal return, then rebuilds and republishes every
//! prepared place. These tests observe that contract without presuming an
//! address, pointer ABI, or physical tuple layout.

use lace_ir::{
    lower_checked_program, monomorphize_lir, GenericLIRBlock, GenericLIRBuiltinType,
    GenericLIRCallableReference, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIRFunction, GenericLIRIncomingOperand, GenericLIRInstruction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRTerminatorKind, GenericLIRType,
    LIRParameterPassingMode, MonomorphicLIRProgram, MonomorphicLIRType,
};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput,
    PreludeSyntaxInput, SemanticProgramInput, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

// ## Callee Outcome and Caller Writeback

#[test]
fn an_inout_call_threads_one_value_without_introducing_storage() {
    let program = lower(
        "func set(value: inout Int32) -> Unit {\n\
             value = 7\n\
         }\n\
         func caller(initial: Int32) -> Int32 {\n\
             var value = initial\n\
             set(inout value)\n\
             return value\n\
         }\n",
    );
    let set = generic_function_named(&program, "set", 1);
    let caller = generic_function_named(&program, "caller", 1);

    assert_eq!(
        set.parameters()[0].passing_mode(),
        LIRParameterPassingMode::Inout
    );
    assert_builtin_type(
        &program,
        set.logical_result_type(),
        GenericLIRBuiltinType::Unit,
    );
    assert_tuple_type(
        &program,
        set.return_type(),
        &[set.logical_result_type(), set.parameters()[0].type_()],
    );

    let set_entry = entry_block(set);
    let returned = returned_value(set_entry);
    let outcome = instruction_defining(set_entry, returned);
    let GenericLIRInstructionKind::ConstructTuple { elements } = outcome.kind() else {
        panic!("an inout callee should construct its hidden outcome before returning")
    };
    assert_eq!(elements.len(), 2);
    assert_ne!(
        elements[1],
        set.parameters()[0].value(),
        "the final writeback should be the assignment's new SSA version"
    );

    let caller_entry = entry_block(caller);
    let call = caller_entry
        .instructions()
        .iter()
        .find(|instruction| matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. }))
        .expect("the caller should retain one physical call");
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(target),
        arguments,
        ..
    } = call.kind()
    else {
        panic!("the direct inout call should target one Lace function")
    };
    assert_eq!(target.template(), set.id());
    assert_eq!(arguments, &[caller.parameters()[0].value()]);
    assert_eq!(call.result_type(), set.return_type());

    let writeback = caller_entry
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ProjectTupleElement {
                    base,
                    ordinal: 1
                } if *base == call.result()
            )
        })
        .expect("the caller should project the final inout value");
    assert_eq!(
        returned_value(caller_entry),
        writeback.result(),
        "a later place read should observe the projected writeback"
    );
}

#[test]
fn projected_writeback_rebuilds_the_containing_aggregate_after_the_call() {
    let program = lower(
        "struct Pair { var left: Int32\n var right: Int32 }\n\
         func set(value: inout Int32) -> Unit {\n\
             value = 7\n\
             return\n\
         }\n\
         func caller(input: Pair) -> Int32 {\n\
             var pair = input\n\
             set(inout pair.left)\n\
             return pair.left\n\
         }\n",
    );
    let caller = generic_function_named(&program, "caller", 1);
    let entry = entry_block(caller);
    let call_position = entry
        .instructions()
        .iter()
        .position(|instruction| {
            matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. })
        })
        .expect("the projected call should remain explicit");
    let update_position = entry
        .instructions()
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::UpdateField { .. }
            )
        })
        .expect("the returned field value should rebuild its containing struct");

    assert!(
        update_position > call_position,
        "no caller place is republished until the call returns normally"
    );
    let update = &entry.instructions()[update_position];
    let final_read = instruction_defining(entry, returned_value(entry));
    assert!(matches!(
        final_read.kind(),
        GenericLIRInstructionKind::ProjectField { base, .. }
            if *base == update.result()
    ));
}

#[test]
fn multiple_inout_values_keep_source_order_in_one_grouped_outcome() {
    let program = lower(
        "func replace(left: inout Int32, right: inout Int32) -> Unit {\n\
             left = 1\n\
             right = 2\n\
         }\n\
         func caller(first: Int32, second: Int32) -> Int32 {\n\
             var left = first\n\
             var right = second\n\
             replace(inout left, inout right)\n\
             return left\n\
         }\n",
    );
    let replace = generic_function_named(&program, "replace", 2);
    let caller = generic_function_named(&program, "caller", 2);
    assert_tuple_type(
        &program,
        replace.return_type(),
        &[
            replace.logical_result_type(),
            replace.parameters()[0].type_(),
            replace.parameters()[1].type_(),
        ],
    );

    let entry = entry_block(caller);
    let call = entry
        .instructions()
        .iter()
        .find(|instruction| matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. }))
        .expect("the caller should contain one physical call");
    let projected_ordinals = entry
        .instructions()
        .iter()
        .filter_map(|instruction| match instruction.kind() {
            GenericLIRInstructionKind::ProjectTupleElement { base, ordinal }
                if *base == call.result() =>
            {
                Some(*ordinal)
            }
            _ => None,
        })
        .collect::<Vec<_>>();

    assert_eq!(
        projected_ordinals,
        vec![0, 1, 2],
        "logical result and both final place values should be projected together in source order"
    );
}

#[test]
fn a_conditional_join_feeds_its_merged_inout_version_to_implicit_return() {
    let program = lower(
        "func maybe_replace(value: inout Int32, replacement: Int32, condition: Bool) -> Unit {\n\
             if condition { value = replacement }\n\
         }\n",
    );
    let function = generic_function_named(&program, "maybe_replace", 3);
    let join = block_named(function, "conditional.0.join");
    let [merged_value] = join.parameters() else {
        panic!("the differing true and no-else paths should merge the inout root")
    };
    let returned = returned_value(join);
    let outcome = instruction_defining(join, returned);
    let GenericLIRInstructionKind::ConstructTuple { elements } = outcome.kind() else {
        panic!("implicit completion should package the post-join hidden outcome")
    };

    assert_eq!(
        elements[1],
        merged_value.value(),
        "the final writeback must come from the join rather than the entry parameter"
    );
    assert_ne!(merged_value.value(), function.parameters()[0].value());
}

#[test]
fn projected_and_effectful_arguments_prepare_strictly_left_to_right() {
    let program = lower(
        "struct Pair { var left: Int32\n var right: Int32 }\n\
         func observe(value: Int32) -> Int32 { return value }\n\
         func combine(first: inout Int32, middle: Int32, second: inout Int32) -> Unit {}\n\
         func caller(first_input: Pair, middle: Int32, second_input: Pair) -> Unit {\n\
             var first = first_input\n\
             var second = second_input\n\
             combine(inout first.left, observe(middle), inout second.right)\n\
         }\n",
    );
    let observe = generic_function_named(&program, "observe", 1);
    let combine = generic_function_named(&program, "combine", 3);
    let caller = generic_function_named(&program, "caller", 3);
    let instructions = entry_block(caller).instructions();
    let projection_positions = instructions
        .iter()
        .enumerate()
        .filter_map(|(position, instruction)| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ProjectField { .. }
            )
            .then_some(position)
        })
        .collect::<Vec<_>>();
    let nested_call = call_position_targeting(instructions, observe.id());
    let outer_call = call_position_targeting(instructions, combine.id());
    let [first_projection, second_projection] = projection_positions.as_slice() else {
        panic!("each projected inout argument should prepare one field value")
    };
    let GenericLIRInstructionKind::Call { arguments, .. } = instructions[outer_call].kind() else {
        unreachable!("the selected outer position contains a call")
    };

    assert!(
        *first_projection < nested_call
            && nested_call < *second_projection
            && *second_projection < outer_call,
        "argument preparation should preserve projected-inout, nested-call, projected-inout order"
    );
    assert_eq!(
        arguments,
        &[
            instructions[*first_projection].result(),
            instructions[nested_call].result(),
            instructions[*second_projection].result(),
        ],
        "the outer call should consume exactly the values prepared in source order"
    );
}

// ## Mutable Array Place Preparation

#[test]
fn dynamic_array_assignment_checks_before_its_rhs_and_reuses_the_proof_for_update() {
    let program = lower_with_core(
        "func replacement(value: Int32) -> Int32 { return value }\n\
         func update(values: inout Array [3] Int32, index: Int, value: Int32) -> Unit {\n\
             values[index] = replacement(value)\n\
         }\n",
    );
    let replacement = generic_function_named(&program, "replacement", 1);
    let update = generic_function_named(&program, "update", 3);
    let instructions = entry_block(update).instructions();
    let check_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::CheckArrayIndex { .. }
            )
        })
        .expect("the dynamic destination should perform one bounds check");
    let rhs_position = call_position_targeting(instructions, replacement.id());
    let update_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::UpdateArrayElements { .. }
            )
        })
        .expect("assignment should functionally replace one Array element");

    assert!(
        check_position < rhs_position && rhs_position < update_position,
        "destination preparation should trap before the RHS and publish only afterward",
    );
    let GenericLIRInstructionKind::UpdateArrayElements { base, updates, .. } =
        instructions[update_position].kind()
    else {
        unreachable!("the selected position contains an Array update");
    };
    assert_eq!(
        *base,
        update.parameters()[0].value(),
        "assignment should rebuild from the root current after the RHS",
    );
    assert_eq!(updates.len(), 1);
    assert_eq!(
        updates[0].checked_index(),
        instructions[check_position].result(),
        "writeback must reuse the destination's sole checked-index result",
    );
    assert!(
        !instructions[..rhs_position]
            .iter()
            .any(|instruction| matches!(
                instruction.kind(),
                GenericLIRInstructionKind::SelectArrayElement { .. }
            )),
        "replacing a complete element does not read its old payload",
    );
}

#[test]
fn assignment_rebuilds_from_rhs_mutations_to_a_disjoint_element() {
    let program = lower_with_core(
        "func mutate_and_return(other: inout Int32) -> Int32 {\n\
             other = 41\n\
             return 37\n\
         }\n\
         func update(values: inout Array [2] Int32) -> Unit {\n\
             values[0] = mutate_and_return(inout values[1])\n\
         }\n",
    );
    let update = generic_function_named(&program, "update", 1);
    let instructions = entry_block(update).instructions();
    let array_updates = instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::UpdateArrayElements { .. }
            )
        })
        .collect::<Vec<_>>();
    let [rhs_writeback, assignment] = array_updates.as_slice() else {
        panic!("the RHS writeback and destination write should each rebuild the Array");
    };
    let GenericLIRInstructionKind::UpdateArrayElements { base, .. } = assignment.kind() else {
        unreachable!("the selected instruction is the assignment's Array update");
    };

    assert_eq!(
        *base,
        rhs_writeback.result(),
        "the destination write must preserve the RHS mutation below the same root",
    );
}

#[test]
fn dynamic_array_inout_checks_once_before_later_arguments_and_reuses_its_index() {
    let program = lower_with_core(
        "func observe(value: Int32) -> Int32 { return value }\n\
         func replace(destination: inout Int32, replacement: Int32) -> Unit {\n\
             destination = replacement\n\
         }\n\
         func caller(values: inout Array [3] Int32, index: Int, value: Int32) -> Unit {\n\
             replace(inout values[index], observe(value))\n\
         }\n",
    );
    let observe = generic_function_named(&program, "observe", 1);
    let replace = generic_function_named(&program, "replace", 2);
    let caller = generic_function_named(&program, "caller", 3);
    let instructions = entry_block(caller).instructions();
    let check_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::CheckArrayIndex { .. }
            )
        })
        .expect("the mutable element should perform one bounds check");
    let selection_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::SelectArrayElement { .. }
            )
        })
        .expect("the callee should receive the selected old element");
    let later_argument_position = call_position_targeting(instructions, observe.id());
    let outer_call_position = call_position_targeting(instructions, replace.id());
    let update_position = instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::UpdateArrayElements { .. }
            )
        })
        .expect("normal return should rebuild the mutable element");

    assert!(
        check_position < selection_position
            && selection_position < later_argument_position
            && later_argument_position < outer_call_position
            && outer_call_position < update_position,
        "inout designation and read should precede later argument effects and writeback",
    );
    let GenericLIRInstructionKind::SelectArrayElement { checked_index, .. } =
        instructions[selection_position].kind()
    else {
        unreachable!("the selected position contains an Array read");
    };
    let GenericLIRInstructionKind::UpdateArrayElements { updates, .. } =
        instructions[update_position].kind()
    else {
        unreachable!("the selected position contains an Array update");
    };
    assert_eq!(updates.len(), 1);
    assert_eq!(*checked_index, instructions[check_position].result());
    assert_eq!(updates[0].checked_index(), *checked_index);
}

#[test]
fn same_root_constant_elements_rebuild_in_one_distinct_index_batch() {
    let program = lower_with_core(
        "func swap(left: inout Int32, right: inout Int32) -> Unit {\n\
             let old = left\n\
             left = right\n\
             right = old\n\
         }\n\
         func caller(values: inout Array [2] Int32) -> Unit {\n\
             swap(inout values[0], inout values[1])\n\
         }\n",
    );
    let caller = generic_function_named(&program, "caller", 1);
    let instructions = entry_block(caller).instructions();
    let updates = instructions
        .iter()
        .filter_map(|instruction| match instruction.kind() {
            GenericLIRInstructionKind::UpdateArrayElements { updates, .. } => Some(updates),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [updates] = updates.as_slice() else {
        panic!("same-root swap should publish one grouped Array rebuild");
    };

    assert_eq!(
        updates.len(),
        2,
        "both disjoint elements should be replaced in one functional batch",
    );
    assert_ne!(
        updates[0].checked_index(),
        updates[1].checked_index(),
        "each source argument retains its own checked-index SSA identity",
    );
}

#[test]
fn nested_same_root_groups_rebuild_each_common_array_node_once() {
    let program = lower_with_core(
        "struct Row { var cells: Array<2, Int32> }\n\
         struct Grid { var rows: Array<2, Row> }\n\
         func rotate(first: inout Int32, second: inout Int32, third: inout Int32) -> Unit {\n\
             let old_first = first\n\
             first = second\n\
             second = third\n\
             third = old_first\n\
         }\n\
         func caller(grid: inout Grid) -> Unit {\n\
             rotate(\n\
                 inout grid.rows[0].cells[0],\n\
                 inout grid.rows[1].cells[0],\n\
                 inout grid.rows[1].cells[1])\n\
         }\n",
    );
    let caller = generic_function_named(&program, "caller", 1);
    let mut update_sizes = entry_block(caller)
        .instructions()
        .iter()
        .filter_map(|instruction| match instruction.kind() {
            GenericLIRInstructionKind::UpdateArrayElements { updates, .. } => Some(updates.len()),
            _ => None,
        })
        .collect::<Vec<_>>();
    update_sizes.sort_unstable();

    assert_eq!(
        update_sizes,
        vec![1, 2, 2],
        "one inner row receives one element, the other receives two, and the outer Array receives both rebuilt rows",
    );
}

// ## Loop-Carried Place State

#[test]
fn an_inout_call_nested_in_a_loop_body_discovers_its_root_as_a_carrier() {
    let program = lower(
        "func set(value: inout Int32) -> Unit {\n\
             value = 7\n\
             return\n\
         }\n\
         func cycle(condition: Bool, initial: Int32) -> Int32 {\n\
             var running = condition\n\
             var current = initial\n\
             while running {\n\
                 if running { set(inout current) }\n\
                 running = false\n\
             }\n\
             return current\n\
         }\n",
    );
    let cycle = generic_function_named(&program, "cycle", 2);
    let header = block_named(cycle, "while.0.header");

    assert_eq!(
        header.parameters().len(),
        2,
        "running and the nested call's writeback root must both cross the backedge"
    );
    assert!(
        cycle
            .blocks()
            .iter()
            .flat_map(GenericLIRBlock::instructions)
            .any(|instruction| matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ProjectTupleElement { ordinal: 1, .. }
            )),
        "the nested direct call should still perform its grouped writeback"
    );
}

#[test]
fn an_inout_call_in_a_loop_condition_publishes_state_to_body_and_exit() {
    let program = lower(
        "func stop(value: inout Int32) -> Bool {\n\
             value = 7\n\
             return false\n\
         }\n\
         func cycle(initial: Int32) -> Int32 {\n\
             var current = initial\n\
             while stop(inout current) {}\n\
             return current\n\
         }\n",
    );
    let cycle = generic_function_named(&program, "cycle", 1);
    let header = block_named(cycle, "while.0.header");
    let body = block_named(cycle, "while.0.body");
    let exit = block_named(cycle, "while.0.exit");

    assert_eq!(header.parameters().len(), 1);
    let writeback = header
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ProjectTupleElement { ordinal: 1, .. }
            )
        })
        .expect("the condition should project its final inout value");
    let GenericLIRTerminatorKind::Branch(backedge) = body.terminator().kind() else {
        panic!("the empty loop body should branch back to its header")
    };
    assert_eq!(
        backedge.incoming(),
        &[GenericLIRIncomingOperand::Value(writeback.result())],
        "the true path should carry the condition's writeback into the next iteration"
    );
    assert_eq!(
        returned_value(exit),
        writeback.result(),
        "the false path should expose the same post-condition place version"
    );
}

// ## Specialization Identity

#[test]
fn value_and_inout_overloads_keep_distinct_modes_outcomes_and_linkage() {
    let program = monomorphize(
        "func inspect(value: Int32) -> Int32 { return 1 }\n\
         func inspect(value: inout Int32) -> Int32 { return value }\n\
         func main() -> Int32 {\n\
             var value: Int32 = 4\n\
             return inspect(inout value)\n\
         }\n",
    );
    let mut overloads = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == "inspect")
        .collect::<Vec<_>>();
    overloads.sort_by_key(|function| {
        function.parameters()[0].passing_mode() == LIRParameterPassingMode::Inout
    });
    let [value, inout] = overloads.as_slice() else {
        panic!("both inspect overloads should survive as concrete functions")
    };

    assert_eq!(
        value.parameters()[0].passing_mode(),
        LIRParameterPassingMode::Value
    );
    assert_eq!(
        inout.parameters()[0].passing_mode(),
        LIRParameterPassingMode::Inout
    );
    assert_eq!(value.return_type(), value.logical_result_type());
    assert_ne!(inout.return_type(), inout.logical_result_type());
    assert_ne!(value.linkage_name(), inout.linkage_name());
    assert_eq!(inout.logical_result_type(), MonomorphicLIRType::Int32);
    let MonomorphicLIRType::Tuple(outcome) = inout.return_type() else {
        panic!("the concrete inout overload should retain a tuple outcome")
    };
    assert_eq!(
        program
            .tuple_type(outcome)
            .expect("the hidden outcome tuple should resolve")
            .elements(),
        &[MonomorphicLIRType::Int32, MonomorphicLIRType::Int32]
    );
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = StandardKernelModule::parse("direct-inout-lowering-contract.lace", text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the direct-inout fixture should check");
    lower_checked_program(&checked).expect("the checked direct-inout fixture should lower")
}

fn lower_with_core(text: &str) -> GenericLIRProgram {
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
    let primary = parse_plain_module(&mut sources, "mutable-array-inout.lace", text)
        .expect("the mutable-Array contract source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];
    let checked = check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
    .expect("the mutable-Array direct-inout fixture should check");
    lower_checked_program(&checked)
        .expect("the checked mutable-Array direct-inout fixture should lower")
}

fn monomorphize(text: &str) -> MonomorphicLIRProgram {
    monomorphize_lir(&lower(text)).expect("the direct-inout fixture should monomorphize")
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
    parameter_count: usize,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            function.parameters().len() == parameter_count
                && program
                    .declaration(function.declaration())
                    .and_then(|declaration| program.binding(declaration.binding()))
                    .and_then(|binding| binding.name().text())
                    == Some(name)
        })
        .unwrap_or_else(|| panic!("expected lowered function `{name}`/{parameter_count}"))
}

fn entry_block(function: &GenericLIRFunction) -> &GenericLIRBlock {
    function
        .find_block(function.entry_block_id())
        .expect("a function should resolve its entry block")
}

fn block_named<'function>(
    function: &'function GenericLIRFunction,
    name: &str,
) -> &'function GenericLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some(name))
        .unwrap_or_else(|| panic!("expected block `{name}`"))
}

fn returned_value(block: &GenericLIRBlock) -> lace_ir::GenericLIRValueID {
    let GenericLIRTerminatorKind::Return(value) = block.terminator().kind() else {
        panic!("the selected block should return")
    };
    *value
}

fn instruction_defining(
    block: &GenericLIRBlock,
    value: lace_ir::GenericLIRValueID,
) -> &GenericLIRInstruction {
    block
        .instructions()
        .iter()
        .find(|instruction| instruction.result() == value)
        .expect("the selected SSA value should be defined in this block")
}

fn call_position_targeting(
    instructions: &[GenericLIRInstruction],
    target: lace_ir::GenericLIRFunctionID,
) -> usize {
    instructions
        .iter()
        .position(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::Call {
                    callable: GenericLIRCallableReference::Function(reference),
                    ..
                } if reference.template() == target
            )
        })
        .expect("the selected direct call should occur in this block")
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    assert!(matches!(
        program
            .term(type_.term())
            .expect("the runtime type should belong to this program")
            .kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn assert_tuple_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected_elements: &[GenericLIRType],
) {
    let GenericLIRCompileTimeTermKind::TupleType { elements } = program
        .term(type_.term())
        .expect("the tuple type should belong to this program")
        .kind()
    else {
        panic!("the internal outcome should be a structural tuple")
    };
    assert_eq!(elements, expected_elements);
}
