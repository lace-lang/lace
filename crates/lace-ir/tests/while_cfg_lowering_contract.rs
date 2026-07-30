//! Public generic-LIR contracts for source `while` control flow.
//!
//! Checked loops lower to a distinct preheader, parameterized header, body, and
//! false exit. Header parameters carry only preheader-visible locals assigned
//! anywhere in the complete body, including nested conditionals, loops, and
//! literate scraps. These tests inspect exact typed identities and edges rather
//! than treating diagnostic block names as graph identity.

use lace_ir::{
    dump_lir_program, GenericLIRBlock, GenericLIRBranchDestination, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRTerminatorKind, GenericLIRValueID,
};
use lace_literate::DocumentCodeBlock;
use lace_sema::{CheckedProgram, KernelSyntaxInput};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{DeclarationSyntax, StatementSyntax};

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn a_loop_without_assigned_outer_locals_has_argument_free_control_edges() {
    let program = lower("func wait(condition: Bool) -> Unit { while condition {} }\n");
    let wait = function_named(&program, "wait");
    let [condition] = wait.parameters() else {
        panic!("wait should retain its Bool parameter");
    };
    let [entry, header, body, exit] = wait.blocks() else {
        panic!("one while should allocate preheader, header, body, and exit");
    };

    assert_eq!(wait.entry_block_id(), entry.id());
    assert_eq!(
        [
            entry.id().index(),
            header.id().index(),
            body.id().index(),
            exit.id().index()
        ],
        [0, 1, 2, 3]
    );
    assert_eq!(entry.display_name(), Some("entry"));
    assert_eq!(header.display_name(), Some("while.0.header"));
    assert_eq!(body.display_name(), Some("while.0.body"));
    assert_eq!(exit.display_name(), Some("while.0.exit"));
    assert!(header.parameters().is_empty());
    assert_destination(branch_destination(entry), header, &[]);
    let (lowered_condition, when_true, when_false) = conditional_destinations(header);
    assert_eq!(lowered_condition, condition.value());
    assert_destination(when_true, body, &[]);
    assert_destination(when_false, exit, &[]);
    assert_destination(branch_destination(body), header, &[]);
    assert!(matches!(
        exit.terminator().kind(),
        GenericLIRTerminatorKind::Return(_)
    ));
}

#[test]
fn ordered_header_parameters_carry_old_and_final_versions_through_the_loop() {
    let program = lower(REPLACE_ONCE_SOURCE);
    let function = function_named(&program, "replace_once");
    let [condition, old, replacement] = function.parameters() else {
        panic!("replace_once should retain its three source parameters");
    };
    let [entry, header, body, exit] = function.blocks() else {
        panic!("replace_once should lower to the canonical four-block loop");
    };
    let [current, running] = header.parameters() else {
        panic!("the two assigned outer locals should be loop carriers");
    };

    assert_eq!(current.type_(), old.type_());
    assert_eq!(running.type_(), condition.type_());
    assert_destination(
        branch_destination(entry),
        header,
        &[old.value(), condition.value()],
    );
    let (lowered_condition, when_true, when_false) = conditional_destinations(header);
    assert_eq!(lowered_condition, running.value());
    assert_destination(when_true, body, &[]);
    assert_destination(when_false, exit, &[]);
    let [false_value] = body.instructions() else {
        panic!("the body should materialize only its false replacement");
    };
    assert!(matches!(
        false_value.kind(),
        GenericLIRInstructionKind::BooleanConstant(false)
    ));
    assert_destination(
        branch_destination(body),
        header,
        &[replacement.value(), false_value.result()],
    );
    assert_return(exit, current.value());

    assert_eq!(
        dump_lir_program(&program),
        concat!(
            "module\n",
            "  function replace_once(condition: Bool, old: Int32, replacement: Int32) -> Int32\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      branch block<1>(%1, %0)\n",
            "    block block<1>(%3: Int32, %4: Bool) [display: while.0.header]\n",
            "      branch_if %4 then block<2>() else block<3>()\n",
            "    block block<2>() [display: while.0.body]\n",
            "      %5 = boolean false : Bool\n",
            "      branch block<1>(%2, %5)\n",
            "    block block<3>() [display: while.0.exit]\n",
            "      return %3\n",
        )
    );
}

#[test]
fn conditional_assignments_inside_a_statement_scrap_feed_the_backedge() {
    let program = lower_scrap_loop(
        "func update(condition: Bool, replace: Bool, old: Int32, replacement: Int32) -> Int32 {\n\
             var current = old\n\
             var running = condition\n\
             while running { <<updates>> }\n\
             return current\n\
         }\n\
         <<updates>>=\n\
             if replace { current = replacement }\n\
             running = false\n",
    );
    let function = function_named(&program, "update");
    let [header_current, _] = block_named(function, "while.0.header").parameters() else {
        panic!("current and running should both be outer loop carriers");
    };
    let conditional_join = block_named(function, "conditional.0.join");
    let [joined_current] = conditional_join.parameters() else {
        panic!("the optional update should merge old and replacement versions");
    };
    let [false_value] = conditional_join.instructions() else {
        panic!("the scrap should set running false after its conditional");
    };
    let backedge = branch_destination(conditional_join);

    assert_eq!(
        backedge.target(),
        block_named(function, "while.0.header").id()
    );
    assert_eq!(
        existing_edge_values(backedge),
        &[joined_current.value(), false_value.result()]
    );
    assert_ne!(joined_current.value(), header_current.value());
}

#[test]
fn nested_loop_updates_participate_in_each_enclosing_header_without_leaking_locals() {
    let program = lower(
        "func nested(outer_condition: Bool, inner_condition: Bool, initial: Int32, replacement: Int32) -> Int32 {\n\
             var current = initial\n\
             var outer_running = outer_condition\n\
             while outer_running {\n\
                 var inner_running = inner_condition\n\
                 while inner_running {\n\
                     current = replacement\n\
                     inner_running = false\n\
                 }\n\
                 outer_running = false\n\
             }\n\
             return current\n\
         }\n",
    );
    let function = function_named(&program, "nested");
    let outer_header = block_named(function, "while.0.header");
    let inner_header = block_named(function, "while.1.header");
    let inner_exit = block_named(function, "while.1.exit");
    let [outer_current, outer_running] = outer_header.parameters() else {
        panic!("only current and outer_running exist at the outer preheader");
    };
    let [inner_current, inner_running] = inner_header.parameters() else {
        panic!("the inner loop should carry current and its own running flag");
    };

    assert_eq!(outer_current.type_(), inner_current.type_());
    assert_eq!(outer_running.type_(), inner_running.type_());
    assert!(
        inner_exit.parameters().is_empty(),
        "the false exit reuses dominating header versions"
    );
    let [outer_false] = inner_exit.instructions() else {
        panic!("the outer body should set its running flag after the inner loop");
    };
    assert_destination(
        branch_destination(inner_exit),
        outer_header,
        &[inner_current.value(), outer_false.result()],
    );
}

#[test]
fn a_terminating_body_has_no_backedge_but_keeps_the_false_exit() {
    let program = lower(
        "func terminating(condition: Bool, value: Int32) -> Int32 {\n\
             while condition { return value }\n\
             return value\n\
         }\n",
    );
    let function = function_named(&program, "terminating");
    let header = block_named(function, "while.0.header");
    let body = block_named(function, "while.0.body");
    let exit = block_named(function, "while.0.exit");
    let (_, when_true, when_false) = conditional_destinations(header);

    assert_destination(when_true, body, &[]);
    assert_destination(when_false, exit, &[]);
    assert!(matches!(
        body.terminator().kind(),
        GenericLIRTerminatorKind::Return(_)
    ));
    assert!(matches!(
        exit.terminator().kind(),
        GenericLIRTerminatorKind::Return(_)
    ));
}

const REPLACE_ONCE_SOURCE: &str =
    "func replace_once(condition: Bool, old: Int32, replacement: Int32) -> Int32 {\n\
         var current = old\n\
         var running = condition\n\
         while running {\n\
             running = false\n\
             current = replacement\n\
         }\n\
         return current\n\
     }\n";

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
        panic!("the tested header should end in a conditional branch");
    };
    (*condition, true_destination, false_destination)
}

fn branch_destination(block: &GenericLIRBlock) -> &GenericLIRBranchDestination {
    let GenericLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("the tested block should end in an unconditional branch");
    };
    destination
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
                panic!("an ordinary loop edge carries only predecessor values")
            };
            *value
        })
        .collect()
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
        .unwrap_or_else(|| panic!("expected one lowered function named `{expected_name}`"))
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the source while contract should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free loop fixture should lower to generic LIR")
}

fn lower_scrap_loop(source: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("while-scrap-lowering-contract.lace", source);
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
            DeclarationSyntax::Function(function) if function.name().text() == "update" => {
                function.body().statements().iter().find_map(|statement| {
                    let StatementSyntax::While(loop_statement) = statement else {
                        return None;
                    };
                    let [StatementSyntax::ScrapReference(reference)] =
                        loop_statement.body().statements()
                    else {
                        panic!("the loop should contain one statement scrap reference");
                    };
                    Some(reference)
                })
            }
            _ => None,
        })
        .expect("the fixture should contain the loop scrap reference");
    let parsed_reference = lace_syntax::parse_resolved_statement_scrap_reference(
        std::slice::from_ref(&lexed),
        &graph,
        0,
        reference,
    )
    .expect("the statement scrap definition should parse");
    let checked: CheckedProgram = lace_sema::check_module_with_scraps(
        KernelSyntaxInput::new(kernel.module()),
        0,
        &module,
        &[],
        std::slice::from_ref(&parsed_reference),
    )
    .expect("the resolved scrap loop should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free scrap fixture should lower to generic LIR")
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse("while-lowering-contract.lace", source)
}
