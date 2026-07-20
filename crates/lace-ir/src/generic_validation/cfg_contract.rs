//! White-box contracts for generic-LIR control-flow graphs.
//!
//! Surface Lace lowering deliberately remains a single return block until
//! structured conditional lowering is checked. These contracts therefore use
//! the crate-private CFG builder to exercise complete and malformed graphs at
//! the same publication validator that production lowering crosses. Keeping
//! the constructed-graph matrix separate leaves the validation algorithm's
//! source file focused on its proof phases.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

use super::*;
use crate::generic_cfg_builder::{GenericLIRCFGConstructionError, GenericLIRFunctionBuilder};

// The draft builder owns local construction-state failures. It reports them
// before a function reaches whole-graph validation, including incomplete
// termination, unknown blocks, and attempts to append content out of order.
//
#[test]
fn builder_rejects_missing_and_second_terminators_before_publication() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut missing = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = missing.create_block(Some("entry".to_owned()), source.source_span());
    missing
        .select_entry_block(entry)
        .expect("a freshly allocated block can become the entry");
    assert_eq!(
        missing.seal_function().unwrap_err(),
        GenericLIRCFGConstructionError::UnterminatedBlock(entry)
    );

    let mut duplicate = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = duplicate.create_block(Some("entry".to_owned()), source.source_span());
    duplicate
        .select_entry_block(entry)
        .expect("a freshly allocated block can become the entry");
    let returned = source.parameters()[1].value();
    duplicate
        .terminate_block(entry, None, GenericLIRTerminatorKind::Return(returned))
        .expect("an unterminated block accepts its first terminator");
    assert_eq!(
        duplicate
            .terminate_block(entry, None, GenericLIRTerminatorKind::Return(returned))
            .unwrap_err(),
        GenericLIRCFGConstructionError::BlockAlreadyTerminated(entry)
    );
}

#[test]
fn builder_reports_unknown_blocks_and_closed_block_appends() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let unknown = GenericLIRBlockID::new(source.id(), 99);
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    assert_eq!(
        builder.select_entry_block(unknown).unwrap_err(),
        GenericLIRCFGConstructionError::UnknownBlock(unknown)
    );

    let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
    builder
        .select_entry_block(entry)
        .expect("a known block can become the entry");
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Return(source.parameters()[1].value()),
        )
        .expect("an unterminated block accepts its first terminator");
    assert_eq!(
        builder
            .append_instruction(
                entry,
                source.return_type(),
                None,
                GenericLIRInstructionKind::IntegerConstant(0),
            )
            .unwrap_err(),
        GenericLIRCFGConstructionError::BlockAlreadyTerminated(entry)
    );
    assert_eq!(
        builder
            .append_block_parameter(entry, source.return_type(), None)
            .unwrap_err(),
        GenericLIRCFGConstructionError::BlockAlreadyTerminated(entry)
    );
}

#[test]
fn builder_reports_entry_selection_and_parameter_order_errors() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let missing_entry = GenericLIRFunctionBuilder::replacing_body(source);
    assert_eq!(
        missing_entry.seal_function().unwrap_err(),
        GenericLIRCFGConstructionError::MissingEntryBlock
    );

    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let other = builder.create_block(Some("other".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    assert_eq!(
        builder.select_entry_block(other).unwrap_err(),
        GenericLIRCFGConstructionError::EntryBlockAlreadySelected
    );
    assert_eq!(
        builder
            .append_function_parameter(
                source.parameters()[0].declaration(),
                source.parameters()[0].type_(),
            )
            .unwrap_err(),
        GenericLIRCFGConstructionError::FunctionParameterAfterBlockAllocation
    );
    builder
        .append_instruction(
            other,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(0),
        )
        .unwrap();
    assert_eq!(
        builder
            .append_block_parameter(other, source.return_type(), None)
            .unwrap_err(),
        GenericLIRCFGConstructionError::BlockParameterAfterInstruction(other)
    );
}

// Valid graphs exercise the same mechanisms in increasing structural depth: a
// forward edge proves identity does not mean presentation position, a diamond
// proves typed merging, and a non-entry backedge proves edge-site availability.
//
#[test]
fn forward_edge_and_permuted_presentation_preserve_block_identity() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
    let exit = builder.create_block(Some("exit".to_owned()), source.source_span());
    builder
        .select_entry_block(entry)
        .expect("the allocated entry belongs to this builder");
    let result = builder
        .append_block_parameter(exit, source.return_type(), None)
        .expect("the exit block accepts its parameter before instructions");
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                exit,
                vec![source.parameters()[1].value()],
            )),
        )
        .expect("the forward edge terminates the entry block");
    builder
        .terminate_block(exit, None, GenericLIRTerminatorKind::Return(result))
        .expect("the exit block returns its incoming value");
    let mut function = builder.seal_function().expect("both blocks are terminated");

    let allocated_ids = function
        .blocks()
        .iter()
        .map(GenericLIRBlock::id)
        .collect::<Vec<_>>();
    function.blocks.reverse();
    assert_eq!(function.entry_block_id(), entry);
    assert_eq!(
        function
            .find_block(entry)
            .and_then(GenericLIRBlock::display_name),
        Some("entry")
    );
    assert_eq!(
        function
            .find_block(exit)
            .and_then(GenericLIRBlock::display_name),
        Some("exit")
    );
    assert_eq!(
        function
            .blocks()
            .iter()
            .rev()
            .map(GenericLIRBlock::id)
            .collect::<Vec<_>>(),
        allocated_ids
    );
    assert_function_is_well_formed(&program, &function);
}

#[test]
fn diamond_uses_a_typed_join_parameter() {
    let mut program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let when_true = builder.create_block(Some("when_true".to_owned()), None);
    let when_false = builder.create_block(Some("when_false".to_owned()), None);
    let join = builder.create_block(Some("join".to_owned()), None);
    builder
        .select_entry_block(entry)
        .expect("the allocated entry belongs to this builder");
    let joined = builder
        .append_block_parameter(join, source.return_type(), None)
        .expect("the join parameter precedes the join body");
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: source.parameters()[0].value(),
                true_destination: GenericLIRBranchDestination::new(when_true, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(when_false, Vec::new()),
            },
        )
        .expect("the conditional terminates the entry");
    builder
        .terminate_block(
            when_true,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                join,
                vec![source.parameters()[1].value()],
            )),
        )
        .expect("the true arm reaches the join");
    builder
        .terminate_block(
            when_false,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                join,
                vec![source.parameters()[2].value()],
            )),
        )
        .expect("the false arm reaches the join");
    builder
        .terminate_block(join, None, GenericLIRTerminatorKind::Return(joined))
        .expect("the join returns its incoming value");

    let function = builder
        .seal_function()
        .expect("every diamond block is terminated");
    assert_function_is_well_formed(&program, &function);
    program.replace_test_function(function);
    assert_eq!(
        crate::dump_lir_program(&program),
        concat!(
            "module\n",
            "  function choose(condition: Bool, left: Int32, right: Int32) -> Int32\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      branch_if %0 then block<1>() else block<2>()\n",
            "    block block<1>() [display: when_true]\n",
            "      branch block<3>(%1)\n",
            "    block block<2>() [display: when_false]\n",
            "      branch block<3>(%2)\n",
            "    block block<3>(%3: Int32) [display: join]\n",
            "      return %3\n",
        )
    );
}

#[test]
fn reachable_non_entry_backedge_accepts_a_loop_carried_value() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let header = builder.create_block(Some("header".to_owned()), None);
    let body = builder.create_block(Some("body".to_owned()), None);
    let exit = builder.create_block(Some("exit".to_owned()), None);
    builder
        .select_entry_block(entry)
        .expect("the allocated entry belongs to this builder");
    let carried = builder
        .append_block_parameter(header, source.return_type(), None)
        .expect("the header accepts a loop-carried parameter");
    let result = builder
        .append_block_parameter(exit, source.return_type(), None)
        .expect("the exit accepts the final carried value");
    let next_carried = builder
        .append_instruction(
            body,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(1),
        )
        .expect("the loop body defines the value carried by its backedge");
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                header,
                vec![source.parameters()[1].value()],
            )),
        )
        .expect("the preheader reaches the loop header");
    builder
        .terminate_block(
            header,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: source.parameters()[0].value(),
                true_destination: GenericLIRBranchDestination::new(body, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(exit, vec![carried]),
            },
        )
        .expect("the header selects the body or exit");
    builder
        .terminate_block(
            body,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                header,
                vec![next_carried],
            )),
        )
        .expect("the body carries a value along the backedge");
    builder
        .terminate_block(exit, None, GenericLIRTerminatorKind::Return(result))
        .expect("the exit returns its incoming value");

    let function = builder
        .seal_function()
        .expect("every loop block is terminated");
    assert_function_is_well_formed(&program, &function);
}

// Owner-qualified identities turn foreign and unresolved graph references into
// distinct invariant failures. These cases fail before reachability or
// dominance can accidentally interpret an ambiguous block ledger.
//
#[test]
#[should_panic(expected = "a generic LIR entry block belongs to its enclosing function")]
fn entry_rejects_a_foreign_block_identity() {
    let program = lower(
        "func choose(condition: Bool, left: Int32, right: Int32) -> Int32 { return left }\n\
         func other(value: Int32) -> Int32 { return value }\n",
    );
    let mut choose = function_named(&program, "choose").clone();
    choose.entry_block_id = function_named(&program, "other").entry_block_id();
    assert_function_is_well_formed(&program, &choose);
}

#[test]
#[should_panic(expected = "a generic LIR block belongs to its enclosing function")]
fn block_definition_rejects_a_foreign_identity() {
    let program = lower(
        "func choose(condition: Bool, left: Int32, right: Int32) -> Int32 { return left }\n\
         func other(value: Int32) -> Int32 { return value }\n",
    );
    let mut choose = function_named(&program, "choose").clone();
    choose.blocks[0].id = function_named(&program, "other").entry_block_id();
    assert_function_is_well_formed(&program, &choose);
}

#[test]
#[should_panic(expected = "a generic LIR entry block resolves in its enclosing function")]
fn entry_rejects_an_unknown_owned_block_identity() {
    let program = lower(choose_fixture());
    let mut choose = function_named(&program, "choose").clone();
    choose.entry_block_id = GenericLIRBlockID::new(choose.id(), 99);
    assert_function_is_well_formed(&program, &choose);
}

#[test]
#[should_panic(expected = "a generic LIR branch target belongs to its enclosing function")]
fn branch_rejects_a_foreign_target() {
    let program = lower(
        "func choose(condition: Bool, left: Int32, right: Int32) -> Int32 { return left }\n\
         func other(value: Int32) -> Int32 { return value }\n",
    );
    let source = function_named(&program, "choose");
    let foreign = function_named(&program, "other").entry_block_id();
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(foreign, Vec::new())),
        )
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a generic LIR branch target resolves in its enclosing function")]
fn branch_rejects_an_unknown_owned_target() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let unknown = GenericLIRBlockID::new(source.id(), 99);
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(unknown, Vec::new())),
        )
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

// Entry, reachability, and edge-interface rules establish one closed CFG before
// the validator attempts a dominator proof. Each malformed graph isolates one
// contract so the expected assertion identifies the responsible phase.
//
#[test]
#[should_panic(expected = "every generic LIR block is reachable from the function entry")]
fn validation_rejects_an_unreachable_block() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let unreachable = builder.create_block(Some("unreachable".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    for block in [entry, unreachable] {
        builder
            .terminate_block(
                block,
                None,
                GenericLIRTerminatorKind::Return(source.parameters()[1].value()),
            )
            .unwrap();
    }
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a generic LIR entry block has no block parameters")]
fn validation_rejects_entry_block_parameters() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let value = builder
        .append_block_parameter(entry, source.return_type(), None)
        .unwrap();
    builder
        .terminate_block(entry, None, GenericLIRTerminatorKind::Return(value))
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a generic LIR entry block has no predecessors")]
fn validation_rejects_an_entry_predecessor() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let body = builder.create_block(Some("body".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(body, Vec::new())),
        )
        .unwrap();
    builder
        .terminate_block(
            body,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(entry, Vec::new())),
        )
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a conditional branch has distinct true and false destinations")]
fn validation_rejects_the_same_conditional_destination() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let exit = builder.create_block(Some("exit".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let destination = GenericLIRBranchDestination::new(exit, Vec::new());
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: source.parameters()[0].value(),
                true_destination: destination.clone(),
                false_destination: destination,
            },
        )
        .unwrap();
    builder
        .terminate_block(
            exit,
            None,
            GenericLIRTerminatorKind::Return(source.parameters()[1].value()),
        )
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(
    expected = "a generic LIR branch supplies exactly one argument per target parameter"
)]
fn validation_rejects_branch_arity_mismatch() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let function = forward_function(source, Vec::new());
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a generic LIR branch argument has its target parameter's type")]
fn validation_rejects_branch_type_mismatch() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let function = forward_function(source, vec![source.parameters()[0].value()]);
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a conditional branch condition has the canonical Bool type")]
fn validation_rejects_a_non_boolean_condition() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let when_true = builder.create_block(Some("true".to_owned()), None);
    let when_false = builder.create_block(Some("false".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: source.parameters()[1].value(),
                true_destination: GenericLIRBranchDestination::new(when_true, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(when_false, Vec::new()),
            },
        )
        .unwrap();
    for block in [when_true, when_false] {
        builder
            .terminate_block(
                block,
                None,
                GenericLIRTerminatorKind::Return(source.parameters()[1].value()),
            )
            .unwrap();
    }
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

// Definition inventory precedes use checking so duplicate identities cannot be
// overwritten. Once identities are unambiguous, instruction order and block
// dominance decide availability without consulting block presentation order.
//
#[test]
#[should_panic(expected = "a function presents each generic LIR block exactly once")]
fn validation_rejects_duplicate_block_definitions() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut function = forward_function(source, vec![source.parameters()[1].value()]);
    function.blocks[1].id = function.blocks[0].id;
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "a function defines each runtime value exactly once")]
fn validation_rejects_duplicate_value_definitions() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let first = builder
        .append_instruction(
            entry,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(1),
        )
        .unwrap();
    builder
        .append_instruction(
            entry,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(2),
        )
        .unwrap();
    builder
        .terminate_block(entry, None, GenericLIRTerminatorKind::Return(first))
        .unwrap();
    let mut function = builder.seal_function().unwrap();
    function.blocks[0].instructions[1].result = first;
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(expected = "an instruction result precedes every use in its block")]
fn validation_rejects_same_block_use_before_definition() {
    let program = lower(
        "func keep(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Int32 { return keep(value) }\n",
    );
    let source = function_named(&program, "caller");
    let GenericLIRInstructionKind::Call { callable, .. } =
        source.blocks()[0].instructions()[0].kind()
    else {
        panic!("caller should retain its direct call")
    };
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let future = GenericLIRValueID::new(source.id(), source.parameters().len() + 1);
    let call = builder
        .append_instruction(
            entry,
            source.return_type(),
            None,
            GenericLIRInstructionKind::Call {
                callable: *callable,
                arguments: vec![future],
            },
        )
        .unwrap();
    let actual_future = builder
        .append_instruction(
            entry,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(1),
        )
        .unwrap();
    assert_eq!(actual_future, future);
    builder
        .terminate_block(entry, None, GenericLIRTerminatorKind::Return(call))
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

#[test]
#[should_panic(
    expected = "a cross-block runtime value is defined in a block that dominates its use"
)]
fn validation_rejects_a_sibling_block_value_at_the_join() {
    let program = lower(choose_fixture());
    let source = function_named(&program, "choose");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let when_true = builder.create_block(Some("true".to_owned()), None);
    let when_false = builder.create_block(Some("false".to_owned()), None);
    let join = builder.create_block(Some("join".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let sibling_value = builder
        .append_instruction(
            when_true,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(1),
        )
        .unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: source.parameters()[0].value(),
                true_destination: GenericLIRBranchDestination::new(when_true, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(when_false, Vec::new()),
            },
        )
        .unwrap();
    for block in [when_true, when_false] {
        builder
            .terminate_block(
                block,
                None,
                GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                    join,
                    Vec::new(),
                )),
            )
            .unwrap();
    }
    builder
        .terminate_block(join, None, GenericLIRTerminatorKind::Return(sibling_value))
        .unwrap();
    let function = builder.seal_function().unwrap();
    assert_function_is_well_formed(&program, &function);
}

// These helpers rebuild one semantically checked signature with synthetic CFG
// bodies. The real program supplies canonical Bool/Int32 types and declaration
// identities, while the builder varies only the representation under test.
//
fn forward_function(
    source: &GenericLIRFunction,
    arguments: Vec<GenericLIRValueID>,
) -> GenericLIRFunction {
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), None);
    let exit = builder.create_block(Some("exit".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let result = builder
        .append_block_parameter(exit, source.return_type(), None)
        .unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(exit, arguments)),
        )
        .unwrap();
    builder
        .terminate_block(exit, None, GenericLIRTerminatorKind::Return(result))
        .unwrap();
    builder.seal_function().unwrap()
}

fn choose_fixture() -> &'static str {
    "func choose(condition: Bool, left: Int32, right: Int32) -> Int32 { return left }\n"
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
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
        .unwrap_or_else(|| panic!("{name} should lower to a function"))
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("the generic-CFG fixture should pass semantic analysis");
    crate::lower_checked_program(&checked)
        .expect("the checked generic-CFG fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("generic-cfg-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
