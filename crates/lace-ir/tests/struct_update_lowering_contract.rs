//! Public contracts for functional stored-field update in Generic LIR.
//!
//! Source assignment still names a writable place, but Generic LIR represents
//! every local as its current SSA value. A field write therefore captures the
//! current aggregate path, evaluates its replacement against the unchanged
//! local environment, rebuilds containing aggregates from the leaf upward,
//! and publishes only the rebuilt root as the local's next version.
//! `UpdateField` is a value-producing operation; it never mutates its base or
//! introduces address-backed storage.

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRBlock,
    GenericLIRBranchDestination, GenericLIRDeclarationID, GenericLIRFunction,
    GenericLIRInstruction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRStructDefinition, GenericLIRTerminatorKind, GenericLIRValueID,
};
use lace_literate::TokenRange;
use lace_sema::{check_module, CheckedProgram};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn nested_update_captures_containers_before_one_rhs_call_and_rebuilds_bottom_up() {
    let lir = lower(
        "struct Inner { var value: Int32 }\n\
         struct Outer { var inner: Inner }\n\
         func replacement(value: Int32) -> Int32 { return value }\n\
         func replace(input: Outer, source: Int32) -> Outer {\n\
             var current = input\n\
             current.inner.value = replacement(source)\n\
             return current\n\
         }\n",
    );
    let outer = struct_named(&lir, "Outer");
    let inner = struct_named(&lir, "Inner");
    let replace = function_named(&lir, "replace");
    let [input, source] = replace.parameters() else {
        panic!("replace should retain its aggregate and replacement inputs");
    };
    let [capture_inner, call, update_value, update_inner] = replace.blocks()[0].instructions()
    else {
        panic!("nested replacement should capture, evaluate, and rebuild in four steps");
    };

    assert_projection(
        capture_inner,
        input.value(),
        outer.fields()[0].id(),
        inner.type_(),
    );
    let GenericLIRInstructionKind::Call { arguments, .. } = call.kind() else {
        panic!("the replacement expression should be evaluated exactly once");
    };
    assert_eq!(arguments, &[source.value()]);
    assert_update(
        update_value,
        capture_inner.result(),
        inner.fields()[0].id(),
        call.result(),
        inner.type_(),
    );
    assert_update(
        update_inner,
        input.value(),
        outer.fields()[0].id(),
        update_value.result(),
        outer.type_(),
    );
    assert_return(&replace.blocks()[0], update_inner.result());

    let dump = dump_lir_program(&lir);
    assert!(dump.contains("project Outer.inner from %0 : Inner"));
    assert!(dump.contains("update Inner.value in %2 with %3 : Inner"));
    assert!(dump.contains("update Outer.inner in %0 with %4 : Outer"));
}

#[test]
fn rhs_reads_the_pre_update_root_before_the_new_root_is_published() {
    let lir = lower(
        "struct Counter { var value: Int32 }\n\
         func identity(value: Int32) -> Int32 { return value }\n\
         func advance(input: Counter) -> Counter {\n\
             var current = input\n\
             current.value = identity(current.value)\n\
             return current\n\
         }\n",
    );
    let counter = struct_named(&lir, "Counter");
    let advance = function_named(&lir, "advance");
    let [input] = advance.parameters() else {
        panic!("advance should retain its aggregate input");
    };
    let [old_value, call, update] = advance.blocks()[0].instructions() else {
        panic!("the RHS should read and call before the aggregate is rebuilt");
    };

    assert_projection(
        old_value,
        input.value(),
        counter.fields()[0].id(),
        counter.fields()[0].declared_type(),
    );
    let GenericLIRInstructionKind::Call { arguments, .. } = call.kind() else {
        panic!("the assignment RHS should retain its selected identity call");
    };
    assert_eq!(arguments, &[old_value.result()]);
    assert_update(
        update,
        input.value(),
        counter.fields()[0].id(),
        call.result(),
        counter.type_(),
    );
    assert_return(&advance.blocks()[0], update.result());
}

#[test]
fn unit_replacement_remains_an_explicit_logical_operand_and_aggregate_result() {
    let lir = lower(
        "struct Marker { var value: Unit }\n\
         func replace(input: Marker) -> Marker {\n\
             var current = input\n\
             current.value = ()\n\
             return current\n\
         }\n",
    );
    let marker = struct_named(&lir, "Marker");
    let replace = function_named(&lir, "replace");
    let [input] = replace.parameters() else {
        panic!("replace should retain its aggregate input");
    };
    let [unit, update] = replace.blocks()[0].instructions() else {
        panic!("Unit replacement should remain explicit before physical lowering");
    };

    assert!(matches!(
        unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_update(
        update,
        input.value(),
        marker.fields()[0].id(),
        unit.result(),
        marker.type_(),
    );
    assert_return(&replace.blocks()[0], update.result());
}

#[test]
fn conditional_update_merges_complete_root_values_before_later_projection() {
    let lir = lower(
        "struct Counter { var value: Int32 }\n\
         func select(flag: Bool, input: Counter, replacement: Int32) -> Int32 {\n\
             var current = input\n\
             if flag { current.value = replacement }\n\
             return current.value\n\
         }\n",
    );
    let counter = struct_named(&lir, "Counter");
    let select = function_named(&lir, "select");
    let [flag, input, replacement] = select.parameters() else {
        panic!("select should retain its three inputs");
    };
    let arm = block_named(select, "conditional.0.arm.0");
    let join = block_named(select, "conditional.0.join");
    let [update] = arm.instructions() else {
        panic!("the selected arm should produce one rebuilt Counter");
    };
    assert_update(
        update,
        input.value(),
        counter.fields()[0].id(),
        replacement.value(),
        counter.type_(),
    );
    let [merged] = join.parameters() else {
        panic!("the changed and unchanged roots should merge as one Counter value");
    };
    assert_eq!(merged.type_(), counter.type_());
    let (condition, true_destination, false_destination) =
        conditional_destinations(&select.blocks()[0]);
    assert_eq!(condition, flag.value());
    assert_destination(true_destination, arm, &[]);
    assert_destination(false_destination, join, &[input.value()]);
    assert_destination(branch_destination(arm), join, &[update.result()]);

    let [projection] = join.instructions() else {
        panic!("the continuation should read the merged aggregate once");
    };
    assert_projection(
        projection,
        merged.value(),
        counter.fields()[0].id(),
        counter.fields()[0].declared_type(),
    );
    assert_return(join, projection.result());
}

#[test]
fn loop_field_update_carries_the_rebuilt_root_on_its_backedge() {
    let lir = lower(
        "struct Counter { var value: Int32 }\n\
         func replace_once(\n\
             condition: Bool, input: Counter, replacement: Int32\n\
         ) -> Int32 {\n\
             var current = input\n\
             var running = condition\n\
             while running {\n\
                 current.value = replacement\n\
                 running = false\n\
             }\n\
             return current.value\n\
         }\n",
    );
    let counter = struct_named(&lir, "Counter");
    let function = function_named(&lir, "replace_once");
    let [condition, input, replacement] = function.parameters() else {
        panic!("replace_once should retain its three inputs");
    };
    let entry = &function.blocks()[0];
    let header = block_named(function, "while.0.header");
    let body = block_named(function, "while.0.body");
    let exit = block_named(function, "while.0.exit");
    let [current, _running] = header.parameters() else {
        panic!("the aggregate root and running flag should be loop carriers");
    };
    assert_destination(
        branch_destination(entry),
        header,
        &[input.value(), condition.value()],
    );
    let [update, stopped] = body.instructions() else {
        panic!("the body should rebuild the root and stop the loop");
    };
    assert_update(
        update,
        current.value(),
        counter.fields()[0].id(),
        replacement.value(),
        counter.type_(),
    );
    assert!(matches!(
        stopped.kind(),
        GenericLIRInstructionKind::BooleanConstant(false)
    ));
    assert_destination(
        branch_destination(body),
        header,
        &[update.result(), stopped.result()],
    );

    let [projection] = exit.instructions() else {
        panic!("the loop exit should read the carried Counter");
    };
    assert_projection(
        projection,
        current.value(),
        counter.fields()[0].id(),
        counter.fields()[0].declared_type(),
    );
    assert_return(exit, projection.result());
}

#[test]
fn updating_one_local_does_not_change_an_independently_bound_copy() {
    let lir = lower(
        "struct Counter { var value: Int32 }\n\
         func choose_original_and_copy(original: Int32, copy: Int32) -> Int32 {\n\
             return copy\n\
         }\n\
         func observe(input: Counter, replacement: Int32) -> Int32 {\n\
             let original = input\n\
             var copied = original\n\
             copied.value = replacement\n\
             return choose_original_and_copy(original.value, copied.value)\n\
         }\n",
    );
    let counter = struct_named(&lir, "Counter");
    let observe = function_named(&lir, "observe");
    let [input, replacement] = observe.parameters() else {
        panic!("observe should retain its aggregate and replacement inputs");
    };
    let [update, original_value, copied_value, call] = observe.blocks()[0].instructions() else {
        panic!("copy observation should rebuild one local and read both versions");
    };
    assert_update(
        update,
        input.value(),
        counter.fields()[0].id(),
        replacement.value(),
        counter.type_(),
    );
    assert_projection(
        original_value,
        input.value(),
        counter.fields()[0].id(),
        counter.fields()[0].declared_type(),
    );
    assert_projection(
        copied_value,
        update.result(),
        counter.fields()[0].id(),
        counter.fields()[0].declared_type(),
    );
    let GenericLIRInstructionKind::Call { arguments, .. } = call.kind() else {
        panic!("the observer should consume both logically independent values");
    };
    assert_eq!(arguments, &[original_value.result(), copied_value.result()]);
    assert_return(&observe.blocks()[0], call.result());
}

#[test]
fn reachable_update_preserves_its_mutable_field_through_monomorphization() {
    let lir = lower(
        "struct Counter { var value: Int32 }\n\
         func replace(input: Counter, value: Int32) -> Counter {\n\
             var current = input\n\
             current.value = value\n\
             return current\n\
         }\n",
    );
    let monomorphic = monomorphize_lir(&lir)
        .expect("reachable stored-field update should enter sealed monomorphic LIR");
    let [definition] = monomorphic.struct_definitions() else {
        panic!("Counter should be the one reachable nominal definition")
    };
    let update = monomorphic.functions()[0].blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                lace_ir::MonomorphicLIRInstructionKind::UpdateField { .. }
            )
        })
        .expect("replace should retain one sealed update");
    let lace_ir::MonomorphicLIRInstructionKind::UpdateField { field, .. } = update.kind() else {
        unreachable!("the preceding search found update")
    };

    assert_eq!(*field, definition.fields()[0].id());
    assert!(definition.fields()[0].mutability().permits_replacement());
    assert_eq!(
        update.result_type(),
        lace_ir::MonomorphicLIRType::Struct(definition.id())
    );
}

fn assert_projection(
    instruction: &GenericLIRInstruction,
    expected_base: GenericLIRValueID,
    expected_field: lace_ir::GenericLIRFieldID,
    expected_type: lace_ir::GenericLIRType,
) {
    let GenericLIRInstructionKind::ProjectField { base, field } = instruction.kind() else {
        panic!("the instruction should project one exact stored field");
    };
    assert_eq!(*base, expected_base);
    assert_eq!(*field, expected_field);
    assert_eq!(instruction.result_type(), expected_type);
}

fn assert_update(
    instruction: &GenericLIRInstruction,
    expected_base: GenericLIRValueID,
    expected_field: lace_ir::GenericLIRFieldID,
    expected_value: GenericLIRValueID,
    expected_type: lace_ir::GenericLIRType,
) {
    let GenericLIRInstructionKind::UpdateField { base, field, value } = instruction.kind() else {
        panic!("the instruction should rebuild one exact stored field");
    };
    assert_eq!(*base, expected_base);
    assert_eq!(*field, expected_field);
    assert_eq!(*value, expected_value);
    assert_eq!(instruction.result_type(), expected_type);
}

fn branch_destination(block: &GenericLIRBlock) -> &GenericLIRBranchDestination {
    let GenericLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("the tested block should end in an unconditional branch");
    };
    destination
}

fn conditional_destinations(
    block: &GenericLIRBlock,
) -> (
    GenericLIRValueID,
    &GenericLIRBranchDestination,
    &GenericLIRBranchDestination,
) {
    let GenericLIRTerminatorKind::ConditionalBranch {
        condition,
        true_destination,
        false_destination,
    } = block.terminator().kind()
    else {
        panic!("the tested block should end in a conditional branch");
    };
    (*condition, true_destination, false_destination)
}

fn assert_destination(
    destination: &GenericLIRBranchDestination,
    expected_block: &GenericLIRBlock,
    expected_arguments: &[GenericLIRValueID],
) {
    assert_eq!(destination.target(), expected_block.id());
    assert_eq!(destination.arguments(), expected_arguments);
}

fn assert_return(block: &GenericLIRBlock, expected_value: GenericLIRValueID) {
    let GenericLIRTerminatorKind::Return(actual) = block.terminator().kind() else {
        panic!("the tested block should end by returning");
    };
    assert_eq!(*actual, expected_value);
}

fn block_named<'function>(
    function: &'function GenericLIRFunction,
    display_name: &str,
) -> &'function GenericLIRBlock {
    function
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some(display_name))
        .unwrap_or_else(|| panic!("expected a block displayed as `{display_name}`"))
}

fn struct_named<'program>(
    lir: &'program GenericLIRProgram,
    expected: &str,
) -> &'program GenericLIRStructDefinition {
    lir.struct_definitions()
        .iter()
        .find(|definition| declaration_name(lir, definition.declaration()) == expected)
        .unwrap_or_else(|| panic!("generic LIR should contain struct `{expected}`"))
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
        .expect("the stored-field update fixture should reach Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the stored-field update fixture should check")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("struct-update-lowering-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span: Span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
