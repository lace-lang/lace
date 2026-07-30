//! Public generic-LIR contracts for source conditional control flow.
//!
//! Semantic checking has already made every condition an explicit canonical
//! Bool conversion and summarized which alternatives can continue. Generic
//! lowering consumes those facts to build function-owned CFGs: it evaluates
//! each condition once, preserves branch-local work in its arm, and creates a
//! join only when checked flow has a normal continuation. Mutable outer locals
//! whose exact SSA versions differ across continuing predecessors become typed
//! join parameters; equal and branch-local versions contribute no edge traffic.
//!
//! These contracts deliberately inspect stable block/value identities and
//! typed edges rather than treating display names as control-flow identity.

use lace_ir::{
    dump_lir_program, GenericLIRBlock, GenericLIRBranchDestination, GenericLIRCallableReference,
    GenericLIREvidence, GenericLIRFunction, GenericLIRFunctionReference, GenericLIRInstruction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRSubstitutionEnvironmentKind,
    GenericLIRTerminatorKind, GenericLIRValueID,
};
use lace_literate::DocumentCodeBlock;
use lace_sema::{CheckedProgram, KernelSyntaxInput};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, StatementSyntax};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn all_return_generic_choose_has_two_arm_blocks_and_no_synthetic_join() {
    let program = lower(
        "func choose<T>(condition: Bool, left: T, right: T) -> T {\n\
             if condition { return left } else { return right }\n\
         }\n",
    );
    let choose = function_named(&program, "choose");
    let [condition, left, right] = choose.parameters() else {
        panic!("choose<T> should retain its condition and two alternatives");
    };
    let [entry, when_true, when_false] = choose.blocks() else {
        panic!("an all-return if/else should need only entry and two arm blocks");
    };

    assert_eq!(choose.entry_block_id(), entry.id());
    assert_eq!(
        [
            entry.id().index(),
            when_true.id().index(),
            when_false.id().index()
        ],
        [0, 1, 2],
        "source-control allocation should be deterministic"
    );
    assert!(entry.instructions().is_empty());
    let GenericLIRTerminatorKind::ConditionalBranch {
        condition: lowered_condition,
        true_destination,
        false_destination,
    } = entry.terminator().kind()
    else {
        panic!("the entry block should select one exact conditional arm");
    };
    assert_eq!(*lowered_condition, condition.value());
    assert_destination(true_destination, when_true, &[]);
    assert_destination(false_destination, when_false, &[]);
    assert_return(when_true, left.value());
    assert_return(when_false, right.value());

    let dump = dump_lir_program(&program);
    assert!(
        dump.contains("branch_if %0 then block<1>() else block<2>()"),
        "the generic dump should expose both exact arm targets:\n{dump}"
    );
    assert!(
        !dump.contains("block block<3>"),
        "an all-return conditional must not invent an unreachable join:\n{dump}"
    );
}

#[test]
fn continuing_and_absent_else_conditionals_preserve_outer_values_without_join_parameters() {
    let program = lower(
        "func continuing(condition: Bool, value: Int32) -> Int32 {\n\
             let outer = value\n\
             if condition { () } else { () }\n\
             return outer\n\
         }\n\
         func without_else(condition: Bool, value: Int32) -> Int32 {\n\
             let outer = value\n\
             if condition { () }\n\
             return outer\n\
         }\n",
    );

    let continuing = function_named(&program, "continuing");
    let [condition, outer] = continuing.parameters() else {
        panic!("continuing should retain its condition and outer value");
    };
    let [entry, when_true, when_false, join] = continuing.blocks() else {
        panic!("two continuing alternatives should form one four-block diamond");
    };
    let (lowered_condition, true_destination, false_destination) = conditional_destinations(entry);
    assert_eq!(lowered_condition, condition.value());
    assert_destination(true_destination, when_true, &[]);
    assert_destination(false_destination, when_false, &[]);
    assert_single_unit_then_branch(when_true, join);
    assert_single_unit_then_branch(when_false, join);
    assert!(
        join.parameters().is_empty(),
        "a dominating immutable value needs no merge parameter"
    );
    assert!(join.instructions().is_empty());
    assert_return(join, outer.value());

    let without_else = function_named(&program, "without_else");
    let [condition, outer] = without_else.parameters() else {
        panic!("without_else should retain its condition and outer value");
    };
    let [entry, when_true, join] = without_else.blocks() else {
        panic!("an absent else should use its join as the direct false continuation");
    };
    let (lowered_condition, true_destination, false_destination) = conditional_destinations(entry);
    assert_eq!(lowered_condition, condition.value());
    assert_destination(true_destination, when_true, &[]);
    assert_destination(false_destination, join, &[]);
    assert_single_unit_then_branch(when_true, join);
    assert!(join.parameters().is_empty());
    assert_return(join, outer.value());
}

#[test]
fn a_missing_else_merges_the_written_update_with_the_implicit_old_value_path() {
    let program = lower(
        "func select(condition: Bool, initial: Int32, replacement: Int32) -> Int32 {\n\
             var current = initial\n\
             if condition { current = replacement }\n\
             return current\n\
         }\n",
    );
    let select = function_named(&program, "select");
    let [condition, initial, replacement] = select.parameters() else {
        panic!("select should retain its three source parameters");
    };
    let [entry, when_true, join] = select.blocks() else {
        panic!("a one-arm update should form one arm and one continuation");
    };
    let (lowered_condition, true_destination, false_destination) = conditional_destinations(entry);
    assert_eq!(lowered_condition, condition.value());
    assert_destination(true_destination, when_true, &[]);
    assert_destination(false_destination, join, &[initial.value()]);

    let [merged] = join.parameters() else {
        panic!("the changed current value should become one join parameter");
    };
    let GenericLIRTerminatorKind::Branch(true_join) = when_true.terminator().kind() else {
        panic!("the continuing written arm should branch to the join");
    };
    assert_destination(true_join, join, &[replacement.value()]);
    assert_eq!(merged.type_(), select.return_type());
    assert_return(join, merged.value());
}

#[test]
fn merge_parameters_follow_local_identity_and_ignore_equal_or_branch_local_versions() {
    let program = lower(
        "func merge_many(\n\
             condition: Bool,\n\
             initial_first: Int32, true_first: Int32, false_first: Int32,\n\
             initial_second: Int32, true_second: Int32, false_second: Int32,\n\
             shared: Int32\n\
         ) -> Int32 {\n\
             var first = initial_first\n\
             var second = initial_second\n\
             var equal = initial_first\n\
             if condition {\n\
                 var branch_only = false_first\n\
                 branch_only = true_first\n\
                 first = initial_first\n\
                 first = true_first\n\
                 second = true_second\n\
                 equal = shared\n\
             } else {\n\
                 first = false_first\n\
                 second = false_second\n\
                 equal = shared\n\
             }\n\
             let _ = first\n\
             let _ = equal\n\
             return second\n\
         }\n",
    );
    let function = function_named(&program, "merge_many");
    let [_, _, true_first, false_first, _, true_second, false_second, _] = function.parameters()
    else {
        panic!("merge_many should retain its source parameter order");
    };
    let when_true = block_named(function, "conditional.0.arm.0");
    let when_false = block_named(function, "conditional.0.else");
    let join = block_named(function, "conditional.0.join");
    let [merged_first, merged_second] = join.parameters() else {
        panic!("only the two differing outer locals should become join parameters");
    };

    assert_eq!(merged_first.type_(), function.return_type());
    assert_eq!(merged_second.type_(), function.return_type());
    assert_destination(
        branch_destination(when_true),
        join,
        &[true_first.value(), true_second.value()],
    );
    assert_destination(
        branch_destination(when_false),
        join,
        &[false_first.value(), false_second.value()],
    );
    assert!(
        join.instructions().is_empty(),
        "discarding equal and first versions should reuse SSA values"
    );
    assert_return(join, merged_second.value());
}

#[test]
fn terminating_and_equal_predecessors_need_no_redundant_merge_parameters() {
    let program = lower(
        "func sole_continuation(condition: Bool, initial: Int32, returned: Int32, continuing: Int32) -> Int32 {\n\
             var current = initial\n\
             if condition {\n\
                 current = returned\n\
                 return current\n\
             }\n\
             else { current = continuing }\n\
             return current\n\
         }\n\
         func equal_versions(condition: Bool, initial: Int32, shared: Int32) -> Int32 {\n\
             var current = initial\n\
             if condition { current = shared } else { current = shared }\n\
             return current\n\
         }\n",
    );

    let sole = function_named(&program, "sole_continuation");
    let [_, _, returned, continuing] = sole.parameters() else {
        panic!("sole_continuation should retain its source parameters");
    };
    let true_arm = block_named(sole, "conditional.0.arm.0");
    let false_arm = block_named(sole, "conditional.0.else");
    let join = block_named(sole, "conditional.0.join");
    assert_return(true_arm, returned.value());
    assert!(join.parameters().is_empty());
    assert_destination(branch_destination(false_arm), join, &[]);
    assert_return(join, continuing.value());

    let equal = function_named(&program, "equal_versions");
    let [_, _, shared] = equal.parameters() else {
        panic!("equal_versions should retain its source parameters");
    };
    let true_arm = block_named(equal, "conditional.0.arm.0");
    let false_arm = block_named(equal, "conditional.0.else");
    let join = block_named(equal, "conditional.0.join");
    assert!(join.parameters().is_empty());
    assert_destination(branch_destination(true_arm), join, &[]);
    assert_destination(branch_destination(false_arm), join, &[]);
    assert_return(join, shared.value());
}

#[test]
fn nested_generic_updates_feed_inner_and_outer_join_versions() {
    let program = lower(
        "func nested<T>(\n\
             outer: Bool, inner: Bool, initial: T, first: T, second: T, fallback: T\n\
         ) -> T {\n\
             var current = initial\n\
             if outer {\n\
                 if inner { current = first } else { current = second }\n\
             } else { current = fallback }\n\
             return current\n\
         }\n",
    );
    let nested = function_named(&program, "nested");
    let [_, _, _, first, second, fallback] = nested.parameters() else {
        panic!("nested<T> should retain its source parameters");
    };
    let inner_true = block_named(nested, "conditional.1.arm.0");
    let inner_false = block_named(nested, "conditional.1.else");
    let inner_join = block_named(nested, "conditional.1.join");
    let outer_false = block_named(nested, "conditional.0.else");
    let outer_join = block_named(nested, "conditional.0.join");
    let [inner_version] = inner_join.parameters() else {
        panic!("the nested alternatives should merge current once");
    };
    let [outer_version] = outer_join.parameters() else {
        panic!("the outer alternatives should merge current once");
    };

    assert_eq!(inner_version.type_(), nested.return_type());
    assert_eq!(outer_version.type_(), nested.return_type());
    assert_destination(branch_destination(inner_true), inner_join, &[first.value()]);
    assert_destination(
        branch_destination(inner_false),
        inner_join,
        &[second.value()],
    );
    assert_destination(
        branch_destination(inner_join),
        outer_join,
        &[inner_version.value()],
    );
    assert_destination(
        branch_destination(outer_false),
        outer_join,
        &[fallback.value()],
    );
    assert_return(outer_join, outer_version.value());
}

#[test]
fn both_arms_retain_calls_and_the_same_selected_abstract_evidence() {
    let program = lower(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func touch<T: Marker>(value: T) -> Unit { let _ = value }\n\
         func branch_calls<T: Marker>(condition: Bool, left: T, right: T) -> T {\n\
             if condition { touch<T>(left) } else { touch<T>(right) }\n\
             return left\n\
         }\n\
         func main() -> Int32 { return branch_calls<Int32>(true, 17, 29) }\n",
    );
    let branch_calls = function_named(&program, "branch_calls");
    let touch = function_named(&program, "touch");
    let [condition, left, right] = branch_calls.parameters() else {
        panic!("branch_calls<T> should retain three runtime parameters");
    };
    let [entry, when_true, when_false, join] = branch_calls.blocks() else {
        panic!("the two continuing call arms should form one diamond");
    };
    let (lowered_condition, _, _) = conditional_destinations(entry);
    assert_eq!(lowered_condition, condition.value());

    let (true_target, true_arguments) = only_function_call(when_true);
    let (false_target, false_arguments) = only_function_call(when_false);
    assert_eq!(true_target.template(), touch.id());
    assert_eq!(false_target.template(), touch.id());
    assert_eq!(true_arguments, &[left.value()]);
    assert_eq!(false_arguments, &[right.value()]);
    assert_eq!(
        true_target.environment(),
        false_target.environment(),
        "equal arm calls should reuse one selected substitution/evidence frame"
    );
    let environment = program
        .environment(true_target.environment())
        .expect("the selected arm-call environment should be program-owned");
    let GenericLIRSubstitutionEnvironmentKind::Frame { evidence, .. } = environment.kind() else {
        panic!("touch<T> should retain an applied generic frame");
    };
    let [GenericLIREvidence::Abstract(_)] = evidence.as_slice() else {
        panic!("each arm should forward branch_calls<T>'s abstract Marker evidence");
    };
    assert_branch(when_true, join);
    assert_branch(when_false, join);
    assert!(join.parameters().is_empty());
    assert_return(join, left.value());

    let dump = dump_lir_program(&program);
    assert_eq!(
        dump.matches("call touch(").count(),
        2,
        "both source alternatives must remain executable in generic LIR:\n{dump}"
    );
    assert_eq!(
        dump.matches("evidence: abstract branch_calls.requirement#0")
            .count(),
        2,
        "each retained arm call must carry the selected evidence:\n{dump}"
    );
}

#[test]
fn else_if_false_paths_evaluate_each_condition_in_its_own_block() {
    let program = lower(
        "func classify(first: Bool, second: Bool) -> Int32 {\n\
             if first { return 1 }\n\
             else if second { return 2 }\n\
             else { return 3 }\n\
         }\n",
    );
    let classify = function_named(&program, "classify");
    let [first, second] = classify.parameters() else {
        panic!("classify should retain its two ordered conditions");
    };
    let [entry, first_body, second_condition, second_body, final_else] = classify.blocks() else {
        panic!("an all-return else-if chain should interleave two conditions and three bodies");
    };
    assert_eq!(
        [
            entry.id().index(),
            first_body.id().index(),
            second_condition.id().index(),
            second_body.id().index(),
            final_else.id().index(),
        ],
        [0, 1, 2, 3, 4]
    );

    let (lowered_first, first_true, first_false) = conditional_destinations(entry);
    assert_eq!(lowered_first, first.value());
    assert_destination(first_true, first_body, &[]);
    assert_destination(first_false, second_condition, &[]);

    let (lowered_second, second_true, second_false) = conditional_destinations(second_condition);
    assert_eq!(lowered_second, second.value());
    assert_destination(second_true, second_body, &[]);
    assert_destination(second_false, final_else, &[]);
    for body in [first_body, second_body, final_else] {
        assert_single_integer_return(body);
    }
}

#[test]
fn a_nested_conditional_can_read_an_enclosing_arm_local_on_its_own_paths() {
    let program = lower(
        "func nested(outer: Bool, inner: Bool, value: Int32) -> Int32 {\n\
             if outer {\n\
                 let arm_local = value\n\
                 if inner { return arm_local } else { return value }\n\
             } else { return value }\n\
         }\n",
    );
    let nested = function_named(&program, "nested");
    let [outer, inner, value] = nested.parameters() else {
        panic!("nested should retain its two conditions and returned value");
    };
    let [entry, outer_true, outer_false, inner_true, inner_false] = nested.blocks() else {
        panic!("outer blocks should be allocated before the nested arm skeleton");
    };
    assert_eq!(
        [
            entry.id().index(),
            outer_true.id().index(),
            outer_false.id().index(),
            inner_true.id().index(),
            inner_false.id().index(),
        ],
        [0, 1, 2, 3, 4]
    );

    let (lowered_outer, outer_true_edge, outer_false_edge) = conditional_destinations(entry);
    assert_eq!(lowered_outer, outer.value());
    assert_destination(outer_true_edge, outer_true, &[]);
    assert_destination(outer_false_edge, outer_false, &[]);

    let (lowered_inner, inner_true_edge, inner_false_edge) = conditional_destinations(outer_true);
    assert_eq!(lowered_inner, inner.value());
    assert_destination(inner_true_edge, inner_true, &[]);
    assert_destination(inner_false_edge, inner_false, &[]);
    assert_return(inner_true, value.value());
    assert_return(inner_false, value.value());
    assert_return(outer_false, value.value());
}

#[test]
fn a_scrap_conditional_preserves_definition_blocks_and_branch_only_dependencies() {
    let (program, then_span, else_span) = lower_scrap_conditional(
        "func later(value: Int32) -> Int32 { return value }\n\
         func choose(condition: Bool) -> Int32 {\n\
             <<decision>>\n\
         }\n\
         <<decision>>=\n\
         if condition { return later(17) } else { return 29 }\n",
    );
    let choose = function_named(&program, "choose");
    let later = function_named(&program, "later");
    let [_, when_true, when_false] = choose.blocks() else {
        panic!("the resolved all-return scrap conditional should have two arm blocks");
    };
    assert_eq!(when_true.source_span(), Some(then_span));
    assert_eq!(when_false.source_span(), Some(else_span));

    let [argument, call] = when_true.instructions() else {
        panic!("the true scrap arm should retain its literal and branch-only call");
    };
    assert!(matches!(
        argument.kind(),
        GenericLIRInstructionKind::IntegerConstant(17)
    ));
    let (target, arguments) = function_call(call);
    assert_eq!(target.template(), later.id());
    assert_eq!(arguments, &[argument.result()]);
    assert_return(when_true, call.result());

    let [returned] = when_false.instructions() else {
        panic!("the false scrap arm should retain its integer result");
    };
    assert!(matches!(
        returned.kind(),
        GenericLIRInstructionKind::IntegerConstant(29)
    ));
    assert_return(when_false, returned.result());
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
        panic!("the condition block should end in a conditional branch");
    };
    (*condition, true_destination, false_destination)
}

fn assert_destination(
    destination: &GenericLIRBranchDestination,
    expected_block: &GenericLIRBlock,
    expected_arguments: &[GenericLIRValueID],
) {
    assert_eq!(destination.target(), expected_block.id());
    assert_eq!(existing_edge_values(destination), expected_arguments);
}

fn existing_edge_values(destination: &GenericLIRBranchDestination) -> Vec<GenericLIRValueID> {
    destination
        .incoming()
        .iter()
        .map(|incoming| {
            let lace_ir::GenericLIRIncomingOperand::Value(value) = incoming else {
                panic!("an ordinary conditional edge carries only predecessor values")
            };
            *value
        })
        .collect()
}

fn assert_single_unit_then_branch(block: &GenericLIRBlock, expected_join: &GenericLIRBlock) {
    let [unit] = block.instructions() else {
        panic!("the continuing source arm should evaluate its one Unit expression");
    };
    assert!(matches!(
        unit.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_branch(block, expected_join);
}

fn assert_branch(block: &GenericLIRBlock, expected_join: &GenericLIRBlock) {
    let GenericLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("a continuing arm should branch to the join");
    };
    assert_destination(destination, expected_join, &[]);
}

fn branch_destination(block: &GenericLIRBlock) -> &GenericLIRBranchDestination {
    let GenericLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("the tested continuing block should end in an unconditional branch");
    };
    destination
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

fn only_function_call(
    block: &GenericLIRBlock,
) -> (GenericLIRFunctionReference, &[GenericLIRValueID]) {
    let [instruction] = block.instructions() else {
        panic!("the conditional arm should retain exactly one call");
    };
    function_call(instruction)
}

fn function_call(
    instruction: &GenericLIRInstruction,
) -> (GenericLIRFunctionReference, &[GenericLIRValueID]) {
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(target),
        arguments,
        ..
    } = instruction.kind()
    else {
        panic!("the source call should retain its exact function reference");
    };
    (*target, arguments)
}

fn assert_return(block: &GenericLIRBlock, expected_value: GenericLIRValueID) {
    let GenericLIRTerminatorKind::Return(actual) = block.terminator().kind() else {
        panic!("the tested block should end by returning");
    };
    assert_eq!(*actual, expected_value);
}

fn assert_single_integer_return(block: &GenericLIRBlock) {
    let [constant] = block.instructions() else {
        panic!("each tested arm should retain one integer constant");
    };
    assert!(matches!(
        constant.kind(),
        GenericLIRInstructionKind::IntegerConstant(_)
    ));
    assert_return(block, constant.result());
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
                .expect("function declarations belong to their generic LIR program");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("expected one lowered function named '{expected_name}'"))
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the source conditional contract should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free conditional fixture should lower to generic LIR")
}

fn lower_scrap_conditional(source: &str) -> (GenericLIRProgram, Span, Span) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("conditional-scrap-lowering-contract.lace", source);
    let source_file = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source_file
        .span(BytePosition::new(0), source_file.text().end_position())
        .expect("the complete fixture should form one source span");
    let lexed = lace_lex::lex_code_block(source_file, whole_file_span).expect("fixture should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain a module chunk");
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the fixture scrap should resolve");
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the module chunk should parse");
    let reference = module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            DeclarationSyntax::Function(function) if function.name().text() == "choose" => {
                let [StatementSyntax::ScrapReference(reference)] = function.body().statements()
                else {
                    panic!("choose should contain one statement scrap reference");
                };
                Some(reference)
            }
            _ => None,
        })
        .expect("the fixture should contain choose");
    let parsed_reference = lace_syntax::parse_resolved_statement_scrap_reference(
        std::slice::from_ref(&lexed),
        &graph,
        0,
        reference,
    )
    .expect("the statement scrap definition should parse");
    let [definition] = parsed_reference.definition_bodies() else {
        panic!("the statement scrap should retain one definition body");
    };
    let [StatementSyntax::If(conditional)] = definition.body().statements() else {
        panic!("the scrap definition should contain one conditional");
    };
    let then_span = conditional.then_block().span();
    let else_span = conditional
        .else_clause()
        .expect("the scrap conditional should retain its final else")
        .body()
        .span();
    let checked: CheckedProgram = lace_sema::check_module_with_scraps(
        KernelSyntaxInput::new(kernel.module()),
        0,
        &module,
        &[],
        std::slice::from_ref(&parsed_reference),
    )
    .expect("the resolved scrap conditional should pass semantic analysis");

    (
        lace_ir::lower_checked_program(&checked)
            .expect("the struct-free nested conditional fixture should lower to generic LIR"),
        then_span,
        else_span,
    )
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse("conditional-lowering-contract.lace", source)
}
