//! Shared representation fixtures for post-generic CFG phases.
//!
//! Surface lowering does not yet produce every structured graph, and ordinary
//! source cannot name prelude-only kernel declarations. Specialization,
//! sealing, and backend phases must nevertheless consume both representations.
//! These helpers start from semantically checked source so declarations, types,
//! substitutions, and ordinary call edges remain production facts; they
//! replace only one function body through the crate-private CFG builder. Each
//! consumer therefore observes the same sealed generic representation rather
//! than maintaining a phase-specific imitation of it.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

use crate::generic_cfg_builder::GenericLIRFunctionBuilder;
#[cfg(test)]
use crate::GenericLIRBlock;
use crate::{
    GenericLIRBranchDestination, GenericLIRCallableReference, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRTerminatorKind,
};

/// Controls presentation without changing any allocated block identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BlockPresentation {
    AllocationOrder,
    Reversed,
}

/// Builds a generic diamond whose `T`-typed join is requested at three types.
///
/// The concrete callers keep Bool, Int32, and Unit instances reachable through
/// ordinary specialization planning. Reversing the block vector after sealing
/// exposes any later phase that accidentally interprets presentation as
/// identity.
pub(crate) fn generic_diamond_program(presentation: BlockPresentation) -> GenericLIRProgram {
    let mut program = lower_program(
        "func select<T>(condition: Bool, left: T, right: T) -> T { return left }\n\
         func select_bool(condition: Bool, left: Bool, right: Bool) -> Bool {\n\
             return select<Bool>(condition, left, right)\n\
         }\n\
         func select_i32(condition: Bool, left: Int32, right: Int32) -> Int32 {\n\
             return select<Int32>(condition, left, right)\n\
         }\n\
         func select_unit(condition: Bool, left: Unit, right: Unit) -> Unit {\n\
             return select<Unit>(condition, left, right)\n\
         }\n",
    );
    let source = function_named(&program, "select");
    let [condition, left, right] = source.parameters() else {
        panic!("the generic select fixture has condition, left, and right parameters")
    };
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
    let when_true = builder.create_block(Some("when_true".to_owned()), None);
    let when_false = builder.create_block(Some("when_false".to_owned()), None);
    let join = builder.create_block(Some("join".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let joined = builder
        .append_block_parameter(join, source.return_type(), None)
        .unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: condition.value(),
                true_destination: GenericLIRBranchDestination::new(when_true, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(when_false, Vec::new()),
            },
        )
        .unwrap();
    builder
        .terminate_block(
            when_true,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                join,
                vec![left.value()],
            )),
        )
        .unwrap();
    builder
        .terminate_block(
            when_false,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                join,
                vec![right.value()],
            )),
        )
        .unwrap();
    builder
        .terminate_block(join, None, GenericLIRTerminatorKind::Return(joined))
        .unwrap();
    let mut replacement = builder.seal_function().unwrap();
    apply_presentation(&mut replacement, presentation);
    program.replace_test_function(replacement);
    program
}

/// Builds a loop-shaped graph whose backedge carries a body-defined value.
///
/// The definition deliberately does not dominate the loop header. It is legal
/// because a branch argument is consumed at the predecessor terminator, which
/// the body-local definition does dominate.
pub(crate) fn body_defined_backedge_program(presentation: BlockPresentation) -> GenericLIRProgram {
    let mut program = lower_program(
        "func loop_shape(condition: Bool, initial: Int32) -> Int32 { return initial }\n",
    );
    let source = function_named(&program, "loop_shape");
    let [condition, initial] = source.parameters() else {
        panic!("the loop fixture has condition and initial-value parameters")
    };
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
    let header = builder.create_block(Some("header".to_owned()), None);
    let body = builder.create_block(Some("body".to_owned()), None);
    let exit = builder.create_block(Some("exit".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let carried = builder
        .append_block_parameter(header, source.return_type(), None)
        .unwrap();
    let returned = builder
        .append_block_parameter(exit, source.return_type(), None)
        .unwrap();
    let next = builder
        .append_instruction(
            body,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(1),
        )
        .unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                header,
                vec![initial.value()],
            )),
        )
        .unwrap();
    builder
        .terminate_block(
            header,
            None,
            GenericLIRTerminatorKind::ConditionalBranch {
                condition: condition.value(),
                true_destination: GenericLIRBranchDestination::new(body, Vec::new()),
                false_destination: GenericLIRBranchDestination::new(exit, vec![carried]),
            },
        )
        .unwrap();
    builder
        .terminate_block(
            body,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(header, vec![next])),
        )
        .unwrap();
    builder
        .terminate_block(exit, None, GenericLIRTerminatorKind::Return(returned))
        .unwrap();
    let mut replacement = builder.seal_function().unwrap();
    apply_presentation(&mut replacement, presentation);
    program.replace_test_function(replacement);
    program
}

/// Builds a reversed two-block graph with an ordinary dominated value use.
///
/// The entry block defines an Int32 constant, then its successor returns that
/// value directly. Presenting the successor first exposes a downstream phase
/// that emits bodies in presentation order instead of a dominance-compatible
/// traversal.
pub(crate) fn forward_dominated_use_program() -> GenericLIRProgram {
    let mut program = lower_program("func forward_dominated_use() -> Int32 { return 0 }\n");
    let source = function_named(&program, "forward_dominated_use");
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
    let successor = builder.create_block(Some("successor".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let entry_value = builder
        .append_instruction(
            entry,
            source.return_type(),
            None,
            GenericLIRInstructionKind::IntegerConstant(37),
        )
        .unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                successor,
                Vec::new(),
            )),
        )
        .unwrap();
    builder
        .terminate_block(
            successor,
            None,
            GenericLIRTerminatorKind::Return(entry_value),
        )
        .unwrap();
    let mut replacement = builder.seal_function().unwrap();
    apply_presentation(&mut replacement, BlockPresentation::Reversed);
    program.replace_test_function(replacement);
    program
}

/// Builds one checked binary `Int32` call whose result crosses a block parameter.
///
/// The third function parameter supplies an honest Unit value for validation
/// mutation tests. The production call uses only `left` and `right`. Carrying
/// the result through `successor` also exercises the backend rule that a
/// checked operation's generated continuation, rather than the LIR block's
/// physical entry, is the predecessor of the resulting LLVM phi edge.
pub(crate) fn checked_int32_kernel_program(
    intrinsic: GenericLIRKernelIntrinsic,
) -> GenericLIRProgram {
    let mut program = lower_program(
        "func checked(left: Int32, right: Int32, wrong: Unit) -> Int32 { return 0 }\n",
    );
    let source = function_named(&program, "checked");
    let [left, right, _wrong] = source.parameters() else {
        panic!("the checked-arithmetic fixture has two Int32 values and one Unit value")
    };
    let mut builder = GenericLIRFunctionBuilder::replacing_body(source);
    let entry = builder.create_block(Some("entry".to_owned()), source.source_span());
    let successor = builder.create_block(Some("successor".to_owned()), None);
    builder.select_entry_block(entry).unwrap();
    let result = builder
        .append_instruction(
            entry,
            source.return_type(),
            None,
            GenericLIRInstructionKind::Call {
                callable: GenericLIRCallableReference::KernelIntrinsic(intrinsic),
                arguments: vec![left.value(), right.value()],
            },
        )
        .unwrap();
    let carried = builder
        .append_block_parameter(successor, source.return_type(), None)
        .unwrap();
    builder
        .terminate_block(
            entry,
            None,
            GenericLIRTerminatorKind::Branch(GenericLIRBranchDestination::new(
                successor,
                vec![result],
            )),
        )
        .unwrap();
    builder
        .terminate_block(successor, None, GenericLIRTerminatorKind::Return(carried))
        .unwrap();
    program.replace_test_function(builder.seal_function().unwrap());
    program
}

/// Finds a function by its source-facing declaration name.
pub(crate) fn function_named<'program>(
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

/// Finds diagnostic metadata without treating it as block identity.
#[cfg(test)]
pub(crate) fn block_named<'function>(
    function: &'function GenericLIRFunction,
    name: &str,
) -> &'function GenericLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some(name))
        .unwrap_or_else(|| panic!("{name} should name one fixture block"))
}

fn apply_presentation(function: &mut GenericLIRFunction, presentation: BlockPresentation) {
    if presentation == BlockPresentation::Reversed {
        function.blocks.reverse();
    }
}

/// Lowers semantically valid source for representation-level test setup.
pub(crate) fn lower_program(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("the shared generic-CFG fixture should pass semantic analysis");
    crate::lower_checked_program(&checked)
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("post-generic-cfg-contract.lace", text);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::GenericLIRTerminatorKind;

    #[test]
    fn diamond_fixture_preserves_allocated_indices_when_presentation_is_reversed() {
        let allocation_order = generic_diamond_program(BlockPresentation::AllocationOrder);
        let reversed = generic_diamond_program(BlockPresentation::Reversed);
        let allocation_order = function_named(&allocation_order, "select");
        let reversed = function_named(&reversed, "select");

        for name in ["entry", "when_true", "when_false", "join"] {
            assert_eq!(
                block_named(allocation_order, name).id().index(),
                block_named(reversed, name).id().index(),
                "presentation does not reallocate the {name} block"
            );
        }
        assert_eq!(
            allocation_order.entry_block_id().index(),
            reversed.entry_block_id().index()
        );
    }

    #[test]
    fn backedge_fixture_keeps_its_body_definition_at_the_edge_use_site() {
        let program = body_defined_backedge_program(BlockPresentation::Reversed);
        let function = function_named(&program, "loop_shape");
        let body = block_named(function, "body");
        let header = block_named(function, "header");
        let [next] = body.instructions() else {
            panic!("the loop body should define its next carried value")
        };
        let GenericLIRTerminatorKind::Branch(destination) = body.terminator().kind() else {
            panic!("the loop body should end in its backedge")
        };

        assert_eq!(destination.target(), header.id());
        assert_eq!(destination.arguments(), &[next.result()]);
    }

    #[test]
    fn forward_fixture_presents_a_dominated_use_before_its_definition() {
        let program = forward_dominated_use_program();
        let function = function_named(&program, "forward_dominated_use");
        let entry = block_named(function, "entry");
        let successor = block_named(function, "successor");
        let [entry_value] = entry.instructions() else {
            panic!("the entry block should define one ordinary value")
        };

        assert_eq!(function.blocks()[0].id(), successor.id());
        assert_eq!(function.blocks()[1].id(), entry.id());
        assert_eq!(function.entry_block_id(), entry.id());
        assert_eq!(
            successor.terminator().kind(),
            &GenericLIRTerminatorKind::Return(entry_value.result())
        );
    }
}
