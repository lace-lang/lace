//! White-box contracts for the sealed monomorphic publication boundary.
//!
//! Valid graphs enter through the complete generic-to-monomorphic pipeline and
//! use the shared generic CFG fixtures. Negative contracts then mutate only the
//! sealed records under test. This division proves both that specialization can
//! publish real diamonds and backedges and that validation does not trust their
//! construction history when presented with malformed backend input.

use super::*;
use crate::generic_cfg_test_support::{
    body_defined_backedge_program, generic_diamond_program, lower_program, BlockPresentation,
};
use crate::MonomorphicLIRKernelIntrinsic;
use crate::{
    monomorphize_lir, MonomorphicLIRBlockParameter, MonomorphicLIRBranchDestination,
    MonomorphicLIRIncomingOperand, MonomorphicLIRInstruction,
};

// Valid graphs establish the ordinary cases before individual invariants are
// broken below. Reversed presentation is intentional: neither mapping nor
// dominance may infer semantics from the block vector.

#[test]
fn a_reversed_generic_diamond_satisfies_every_sealed_cfg_invariant() {
    diamond_program().assert_structural_invariants();
}

#[test]
fn a_body_defined_backedge_value_is_available_at_its_edge_site() {
    let program = backedge_program();
    let function = function(&program, "loop_shape", MonomorphicLIRType::Int32);
    let body = block(function, "body");
    let header = block(function, "header");
    let [next] = &body.instructions[..] else {
        panic!("the backedge body should define its next carried value")
    };
    let MonomorphicLIRTerminatorKind::Branch(destination) = &body.terminator.kind else {
        panic!("the backedge body should branch to the header")
    };

    assert_eq!(destination.target, header.id);
    assert_eq!(
        destination.incoming,
        [MonomorphicLIRIncomingOperand::Value(next.result)]
    );
    program.assert_structural_invariants();
}

// Sealing retains both halves of a source function's result contract: its
// logical Lace result and its internal value-result outcome. These mutations
// keep each return instruction locally well typed, leaving the outcome
// publication check responsible for detecting the broken relationship.

#[test]
#[should_panic(expected = "a sealed value-only function returns its logical result directly")]
fn value_only_functions_reject_a_distinct_logical_result_type() {
    let mut program = monomorphize_source(
        "func value() -> Int32 { return 0 }\n\
         func unit() -> Unit {}\n",
    );
    let unit = program
        .functions
        .iter()
        .find(|function| function.display_name == "unit")
        .expect("unit should survive as a monomorphic root")
        .logical_result_type;
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == "value")
        .expect("value should survive as a monomorphic root")
        .logical_result_type = unit;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed inout outcome retains logical result and writebacks in source order"
)]
fn inout_functions_reject_reordered_hidden_writebacks() {
    let mut program = monomorphize_source(
        "func forward(first: inout Int32, second: inout Bool) -> Unit {}\n\
         func reverse(first: inout Bool, second: inout Int32) -> Unit {}\n",
    );
    let reversed_outcome = program
        .functions
        .iter()
        .find(|function| function.display_name == "reverse")
        .expect("reverse should survive as a monomorphic root")
        .return_type;
    let forward = program
        .functions
        .iter_mut()
        .find(|function| function.display_name == "forward")
        .expect("forward should survive as a monomorphic root");
    let outcome = forward
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction.kind,
                MonomorphicLIRInstructionKind::ConstructTuple { .. }
            )
        })
        .expect("an inout function should construct its hidden outcome");
    let MonomorphicLIRInstructionKind::ConstructTuple { elements } = &mut outcome.kind else {
        unreachable!("the search selected a tuple construction")
    };
    elements.swap(1, 2);
    outcome.result_type = reversed_outcome;
    forward.return_type = reversed_outcome;

    program.assert_structural_invariants();
}

// Block inventories and targets must be exact before a graph algorithm can use
// them. These failures deliberately precede edge typing and dominance.

#[test]
#[should_panic(expected = "a sealed block belongs to its enclosing function")]
fn block_records_reject_foreign_identities() {
    let mut program = diamond_program();
    let foreign = function(&program, "select_i32", MonomorphicLIRType::Int32).entry_block_id;
    function_mut(&mut program, "select", MonomorphicLIRType::Int32).blocks[0].id = foreign;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed function presents each block exactly once")]
fn duplicate_block_identities_are_rejected_during_inventory() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    function.blocks[1].id = function.blocks[0].id;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed entry block belongs to its enclosing function")]
fn entry_rejects_a_foreign_block_identity() {
    let mut program = diamond_program();
    let foreign = function(&program, "select_i32", MonomorphicLIRType::Int32).entry_block_id;
    function_mut(&mut program, "select", MonomorphicLIRType::Int32).entry_block_id = foreign;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed entry block resolves in its enclosing function")]
fn entry_rejects_an_unknown_owned_block_identity() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    function.entry_block_id = MonomorphicLIRBlockID::new(function.id, usize::MAX);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed branch target belongs to its enclosing function")]
fn branches_reject_foreign_targets() {
    let mut program = diamond_program();
    let foreign = function(&program, "select_i32", MonomorphicLIRType::Int32).entry_block_id;
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    branch_destination_mut(block_mut(function, "when_true")).target = foreign;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed branch target resolves in its enclosing function")]
fn branches_reject_unknown_owned_targets() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let unknown = MonomorphicLIRBlockID::new(function.id, usize::MAX);
    branch_destination_mut(block_mut(function, "when_true")).target = unknown;
    program.assert_structural_invariants();
}

// Entry, reachability, and typed-edge contracts define the graph interface seen
// by dominance and by the eventual LLVM phi construction.

#[test]
#[should_panic(expected = "a sealed entry block has no block parameters")]
fn entry_blocks_reject_parameters() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let value = MonomorphicLIRValueID::new(function.id, usize::MAX);
    block_mut(function, "entry")
        .parameters
        .push(MonomorphicLIRBlockParameter {
            value,
            type_: MonomorphicLIRType::Unit,
            source_span: None,
        });
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed entry block has no predecessors")]
fn entry_blocks_reject_predecessors() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let entry = function.entry_block_id;
    block_mut(function, "join").terminator.kind =
        MonomorphicLIRTerminatorKind::Branch(MonomorphicLIRBranchDestination {
            target: entry,
            incoming: Vec::new(),
        });
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed conditional branch has distinct true and false destinations")]
fn conditionals_reject_equal_successors() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let MonomorphicLIRTerminatorKind::ConditionalBranch {
        true_destination,
        false_destination,
        ..
    } = &mut block_mut(function, "entry").terminator.kind
    else {
        panic!("the diamond entry should be conditional")
    };
    false_destination.target = true_destination.target;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "every sealed block is reachable from the function entry")]
fn validation_rejects_unreachable_blocks() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let join = block(function, "join").id;
    let left = function.parameters[1].value;
    let MonomorphicLIRTerminatorKind::ConditionalBranch {
        false_destination, ..
    } = &mut block_mut(function, "entry").terminator.kind
    else {
        panic!("the diamond entry should be conditional")
    };
    *false_destination = MonomorphicLIRBranchDestination {
        target: join,
        incoming: vec![MonomorphicLIRIncomingOperand::Value(left)],
    };
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed branch supplies exactly one operand per target parameter")]
fn branches_require_exact_parameter_arity() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    branch_destination_mut(block_mut(function, "when_true"))
        .incoming
        .clear();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed branch argument has its target parameter's type")]
fn branch_arguments_must_match_parameter_types() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let condition = function.parameters[0].value;
    branch_destination_mut(block_mut(function, "when_true")).incoming[0] =
        MonomorphicLIRIncomingOperand::Value(condition);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed conditional branch condition has the Bool type")]
fn conditional_inputs_must_be_bool() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let integer = function.parameters[1].value;
    let MonomorphicLIRTerminatorKind::ConditionalBranch { condition, .. } =
        &mut block_mut(function, "entry").terminator.kind
    else {
        panic!("the diamond entry should be conditional")
    };
    *condition = integer;
    program.assert_structural_invariants();
}

// SSA inventory and dominance remain valid for forward and backward edges but
// reject ambiguous definitions or uses unavailable at their exact program point.

#[test]
#[should_panic(expected = "a sealed function defines each SSA value exactly once")]
fn duplicate_value_definitions_are_rejected_during_inventory() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let duplicate = function.parameters[0].value;
    block_mut(function, "join").parameters[0].value = duplicate;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "every sealed SSA operand resolves to one exact definition")]
fn undefined_operands_are_rejected() {
    let mut program = unit_call_program();
    let function = function_mut(&mut program, "caller", MonomorphicLIRType::Unit);
    let unknown = MonomorphicLIRValueID::new(function.id, usize::MAX);
    call_arguments_mut(function)[0] = unknown;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed SSA operand belongs to its containing function")]
fn operands_cannot_cross_function_owners() {
    let mut program = unit_call_program();
    let foreign = function(&program, "keep", MonomorphicLIRType::Unit).parameters[0].value;
    call_arguments_mut(function_mut(
        &mut program,
        "caller",
        MonomorphicLIRType::Unit,
    ))[0] = foreign;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed instruction result precedes every use in its block")]
fn instructions_reject_use_of_their_own_result() {
    let mut program = unit_call_program();
    let function = function_mut(&mut program, "caller", MonomorphicLIRType::Unit);
    let result = block(function, "entry").instructions[0].result;
    call_arguments_mut(function)[0] = result;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed block parameter is used only where its block dominates")]
fn target_block_parameters_are_unavailable_on_incoming_edges() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let joined = block(function, "join").parameters[0].value;
    branch_destination_mut(block_mut(function, "when_true")).incoming[0] =
        MonomorphicLIRIncomingOperand::Value(joined);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed cross-block value is defined in a block that dominates its use"
)]
fn sibling_values_do_not_dominate_a_join() {
    let mut program = diamond_program();
    let function = function_mut(&mut program, "select", MonomorphicLIRType::Int32);
    let sibling = MonomorphicLIRValueID::new(function.id, usize::MAX);
    block_mut(function, "when_true")
        .instructions
        .push(MonomorphicLIRInstruction {
            result: sibling,
            result_type: MonomorphicLIRType::Int32,
            source_span: None,
            kind: MonomorphicLIRInstructionKind::IntegerConstant(1),
        });
    block_mut(function, "join").terminator.kind = MonomorphicLIRTerminatorKind::Return(sibling);
    program.assert_structural_invariants();
}

// Operation contracts remain orthogonal to the CFG proof and continue to apply
// to the existing straight-line call and singleton-value subset.

#[test]
#[should_panic(expected = "a sealed direct call supplies exactly one operand per target parameter")]
fn direct_calls_require_exact_arity() {
    let mut program = unit_call_program();
    call_arguments_mut(function_mut(
        &mut program,
        "caller",
        MonomorphicLIRType::Unit,
    ))
    .clear();
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed direct-call operand has its target parameter's type")]
fn direct_call_operands_must_match_parameter_types() {
    let mut program = unit_call_program();
    function_mut(&mut program, "caller", MonomorphicLIRType::Unit).parameters[0].type_ =
        MonomorphicLIRType::Int32;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed direct-call result has its target function's result type")]
fn direct_call_results_must_match_target_results() {
    let mut program = unit_call_program();
    call_mut(function_mut(
        &mut program,
        "caller",
        MonomorphicLIRType::Unit,
    ))
    .result_type = MonomorphicLIRType::Int32;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed return operand has its function's declared result type")]
fn returns_must_match_function_results() {
    let mut program = unit_call_program();
    function_mut(&mut program, "caller", MonomorphicLIRType::Unit).return_type =
        MonomorphicLIRType::Int32;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Unit constant has the Unit result type")]
fn unit_constants_require_the_unit_type() {
    let mut program = unit_call_program();
    let instruction = call_mut(function_mut(
        &mut program,
        "caller",
        MonomorphicLIRType::Unit,
    ));
    instruction.kind = MonomorphicLIRInstructionKind::UnitConstant;
    instruction.result_type = MonomorphicLIRType::Int32;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Boolean constant has the Bool result type")]
fn boolean_constants_require_the_bool_type() {
    let mut program = monomorphize_source("func truth() -> Bool { return true }\n");
    function_mut(&mut program, "truth", MonomorphicLIRType::Bool).blocks[0].instructions[0]
        .result_type = MonomorphicLIRType::Int32;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed integer constant has an integer result type")]
fn integer_constants_require_an_integer_result_type() {
    let mut program = monomorphize_source("func zero() -> Int32 { return 0 }\n");
    function_mut(&mut program, "zero", MonomorphicLIRType::Int32).blocks[0].instructions[0]
        .result_type = MonomorphicLIRType::Bool;
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Int32 constant fits the signed Int32 range")]
fn int32_constants_reject_values_outside_the_language_defined_range() {
    let mut program = monomorphize_source("func zero() -> Int32 { return 0 }\n");
    function_mut(&mut program, "zero", MonomorphicLIRType::Int32).blocks[0].instructions[0].kind =
        MonomorphicLIRInstructionKind::IntegerConstant(i128::from(i32::MAX) + 1);
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed Int constant fits the selected target's Lace data layout")]
fn int_constants_reject_values_outside_the_selected_target_range() {
    let mut program = monomorphize_source(
        "func value<N: Int>() -> Int { return N }\n\
         func zero() -> Int { return value<0>() }\n",
    );
    let width = program
        .target_description()
        .lace_data_layout()
        .expect("the host test target has Lace data layout")
        .int()
        .bit_width();
    assert!(
        width < 128,
        "the fixture needs one representable i128 overflow probe",
    );
    function_mut(&mut program, "zero", MonomorphicLIRType::Int).blocks[0].instructions[0].kind =
        MonomorphicLIRInstructionKind::IntegerConstant(1_i128 << (width - 1));
    program.assert_structural_invariants();
}

#[test]
#[should_panic(expected = "a sealed direct-call authorization matches its target function effects")]
fn sealed_calls_reject_authorization_that_disagrees_with_the_target_effects() {
    let mut program = monomorphize_source(
        "unsafe func inspect(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Int32 { return unsafe inspect(value) }\n",
    );
    let call = call_mut(function_mut(
        &mut program,
        "caller",
        MonomorphicLIRType::Int32,
    ));
    let MonomorphicLIRInstructionKind::Call { authorization, .. } = &mut call.kind else {
        panic!("the fixture should retain one monomorphic call")
    };
    *authorization = crate::LIRCallAuthorization::Unmarked;

    program.assert_structural_invariants();
}

#[test]
#[should_panic(
    expected = "a sealed kernel call supplies exactly one operand per intrinsic parameter"
)]
fn executable_widening_still_requires_its_exact_unary_arity() {
    let mut program = unit_call_program();
    let instruction = call_mut(function_mut(
        &mut program,
        "caller",
        MonomorphicLIRType::Unit,
    ));
    instruction.kind = MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::KernelIntrinsic(
            MonomorphicLIRKernelIntrinsic::WidenInt32ToInt,
        ),
        arguments: Vec::new(),
        authorization: crate::LIRCallAuthorization::Unmarked,
    };
    program.assert_structural_invariants();
}

fn diamond_program() -> MonomorphicLIRProgram {
    monomorphize_lir(&generic_diamond_program(BlockPresentation::Reversed))
        .expect("the generic diamond should seal as monomorphic LIR")
}

fn backedge_program() -> MonomorphicLIRProgram {
    monomorphize_lir(&body_defined_backedge_program(BlockPresentation::Reversed))
        .expect("the generic backedge should seal as monomorphic LIR")
}

fn unit_call_program() -> MonomorphicLIRProgram {
    monomorphize_source(
        "func keep(value: Unit) -> Unit { return value }\n\
         func caller(value: Unit) -> Unit { return keep(value) }\n",
    )
}

fn monomorphize_source(source: &str) -> MonomorphicLIRProgram {
    monomorphize_lir(&lower_program(source)).expect("the test source should monomorphize")
}

fn function<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
    result: MonomorphicLIRType,
) -> &'program MonomorphicLIRFunction {
    program
        .functions
        .iter()
        .find(|function| function.display_name == name && function.return_type == result)
        .unwrap_or_else(|| panic!("{name} with result {result:?} should be present"))
}

fn function_mut<'program>(
    program: &'program mut MonomorphicLIRProgram,
    name: &str,
    result: MonomorphicLIRType,
) -> &'program mut MonomorphicLIRFunction {
    program
        .functions
        .iter_mut()
        .find(|function| function.display_name == name && function.return_type == result)
        .unwrap_or_else(|| panic!("{name} with result {result:?} should be present"))
}

fn block<'function>(
    function: &'function MonomorphicLIRFunction,
    name: &str,
) -> &'function MonomorphicLIRBlock {
    function
        .blocks
        .iter()
        .find(|block| block.display_name.as_deref() == Some(name))
        .unwrap_or_else(|| panic!("{name} should name one block"))
}

fn block_mut<'function>(
    function: &'function mut MonomorphicLIRFunction,
    name: &str,
) -> &'function mut MonomorphicLIRBlock {
    function
        .blocks
        .iter_mut()
        .find(|block| block.display_name.as_deref() == Some(name))
        .unwrap_or_else(|| panic!("{name} should name one block"))
}

fn branch_destination_mut(block: &mut MonomorphicLIRBlock) -> &mut MonomorphicLIRBranchDestination {
    let MonomorphicLIRTerminatorKind::Branch(destination) = &mut block.terminator.kind else {
        panic!("the selected block should end in an unconditional branch")
    };
    destination
}

fn call_mut(function: &mut MonomorphicLIRFunction) -> &mut MonomorphicLIRInstruction {
    let entry = function
        .blocks
        .iter_mut()
        .find(|block| block.id == function.entry_block_id)
        .expect("the function entry should resolve");
    let [call] = &mut entry.instructions[..] else {
        panic!("the caller fixture should contain one call")
    };
    call
}

fn call_arguments_mut(function: &mut MonomorphicLIRFunction) -> &mut Vec<MonomorphicLIRValueID> {
    let MonomorphicLIRInstructionKind::Call { arguments, .. } = &mut call_mut(function).kind else {
        panic!("the caller fixture instruction should be a call")
    };
    arguments
}
