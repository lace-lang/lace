//! Source-driven contracts for conditional CFGs at the monomorphic boundary.
//!
//! Semantic checking fixes condition types, lexical scope, and structural flow;
//! generic lowering chooses a CFG; specialization and sealing must then copy
//! that graph without flattening branches or inventing value merges. These
//! tests deliberately inspect only public monomorphic LIR. They therefore
//! protect the complete checked-source-to-runtime-IR path rather than the
//! private generic CFG builder used to construct it.
//!
//! Locals need special attention at a join. A value shared by all continuing
//! paths already dominates the continuation, while differing mutable versions
//! require a typed block parameter and ordered edge arguments. This remains a
//! typed LIR fact even for `Unit`; physical erasure belongs only to codegen.

use lace_ir::{
    dump_monomorphic_lir, lower_checked_program, monomorphize_lir, MonomorphicLIRBlock,
    MonomorphicLIRBranchDestination, MonomorphicLIRFunction, MonomorphicLIRProgram,
    MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn generic_choose_preserves_its_all_return_graph_without_a_synthetic_join() {
    const SOURCE: &str = "func choose<T>(condition: Bool, left: T, right: T) -> T {\n\
             if condition { return left } else { return right }\n\
         }\n\
         func use_choose(condition: Bool, left: Int32, right: Int32) -> Int32 {\n\
             return choose<Int32>(condition, left, right)\n\
         }\n";
    let first = monomorphize(SOURCE);
    let second = monomorphize(SOURCE);
    let choose = function_named(&first, "choose");
    let [condition, left, right] = choose.parameters() else {
        panic!("choose<Int32> should retain its three runtime parameters")
    };

    assert_eq!(condition.type_(), MonomorphicLIRType::Bool);
    assert_eq!(left.type_(), MonomorphicLIRType::Int32);
    assert_eq!(right.type_(), MonomorphicLIRType::Int32);
    assert_eq!(choose.return_type(), MonomorphicLIRType::Int32);
    assert_eq!(
        choose.blocks().len(),
        3,
        "the entry and two returning arms need no continuation block"
    );

    let entry = choose
        .find_block(choose.entry_block_id())
        .expect("the sealed entry block should resolve by exact identity");
    assert!(entry.instructions().is_empty());
    let MonomorphicLIRTerminatorKind::ConditionalBranch {
        condition: actual_condition,
        true_destination,
        false_destination,
    } = entry.terminator().kind()
    else {
        panic!("choose<Int32> should branch on its checked condition")
    };
    assert_eq!(*actual_condition, condition.value());
    assert!(true_destination.arguments().is_empty());
    assert!(false_destination.arguments().is_empty());
    assert_ne!(true_destination.target(), false_destination.target());

    assert_returns(
        choose
            .find_block(true_destination.target())
            .expect("the true arm should resolve"),
        left.value(),
    );
    assert_returns(
        choose
            .find_block(false_destination.target())
            .expect("the false arm should resolve"),
        right.value(),
    );
    assert_eq!(
        choose
            .blocks()
            .iter()
            .filter(|block| matches!(
                block.terminator().kind(),
                MonomorphicLIRTerminatorKind::Return(_)
            ))
            .count(),
        2,
    );

    let first_dump = dump_monomorphic_lir(&first);
    assert_eq!(first_dump, dump_monomorphic_lir(&second));
    assert!(first_dump.contains("branch_if"), "{first_dump}");
}

#[test]
fn continuing_arms_join_without_parameters_and_reuse_an_outer_local_value() {
    let program = monomorphize(
        "func preserve(condition: Bool, value: Int32) -> Int32 {\n\
             let outer = value\n\
             if condition {} else {}\n\
             return outer\n\
         }\n",
    );
    let preserve = function_named(&program, "preserve");
    let [condition, value] = preserve.parameters() else {
        panic!("preserve should retain its condition and value parameters")
    };
    let entry = preserve
        .find_block(preserve.entry_block_id())
        .expect("the preserve entry should resolve");
    let MonomorphicLIRTerminatorKind::ConditionalBranch {
        condition: actual_condition,
        true_destination,
        false_destination,
    } = entry.terminator().kind()
    else {
        panic!("preserve should lower its source conditional explicitly")
    };
    assert_eq!(*actual_condition, condition.value());

    let true_arm = preserve
        .find_block(true_destination.target())
        .expect("the true arm should resolve");
    let false_arm = preserve
        .find_block(false_destination.target())
        .expect("the false arm should resolve");
    let true_join = branch_target_without_arguments(true_arm);
    let false_join = branch_target_without_arguments(false_arm);
    assert_eq!(true_join, false_join);

    let join = preserve
        .find_block(true_join)
        .expect("the common continuation should resolve");
    assert!(
        join.parameters().is_empty(),
        "a pre-branch immutable SSA value already dominates this join"
    );
    assert_returns(join, value.value());
    assert_eq!(preserve.blocks().len(), 4);
}

#[test]
fn a_missing_else_sends_its_false_edge_directly_to_the_continuation() {
    let program = monomorphize(
        "func preserve_when_false(condition: Bool, value: Int32) -> Int32 {\n\
             if condition {}\n\
             return value\n\
         }\n",
    );
    let function = function_named(&program, "preserve_when_false");
    let [condition, value] = function.parameters() else {
        panic!("the no-else fixture should retain both runtime parameters")
    };
    let entry = function
        .find_block(function.entry_block_id())
        .expect("the no-else entry should resolve");
    let MonomorphicLIRTerminatorKind::ConditionalBranch {
        condition: actual_condition,
        true_destination,
        false_destination,
    } = entry.terminator().kind()
    else {
        panic!("the no-else source conditional should remain an explicit branch")
    };
    assert_eq!(*actual_condition, condition.value());

    let true_arm = function
        .find_block(true_destination.target())
        .expect("the written true arm should resolve");
    let join = function
        .find_block(false_destination.target())
        .expect("the all-false continuation should resolve");
    assert_eq!(
        branch_target_without_arguments(true_arm),
        join.id(),
        "the written arm and omitted-else path should converge"
    );
    assert!(join.parameters().is_empty());
    assert_returns(join, value.value());
    assert_eq!(function.blocks().len(), 3);
}

#[test]
fn generic_assignment_joins_remain_typed_for_int32_and_unit_specializations() {
    let program = monomorphize(
        "func merge<T>(condition: Bool, old: T, replacement: T) -> T {\n\
             var value = old\n\
             if condition { value = replacement }\n\
             return value\n\
         }\n\
         func merge_i32(condition: Bool, old: Int32, replacement: Int32) -> Int32 {\n\
             return merge<Int32>(condition, old, replacement)\n\
         }\n\
         func merge_unit(condition: Bool, old: Unit, replacement: Unit) -> Unit {\n\
             return merge<Unit>(condition, old, replacement)\n\
         }\n",
    );

    for type_ in [MonomorphicLIRType::Int32, MonomorphicLIRType::Unit] {
        let merge = function_named_with_return_type(&program, "merge", type_);
        let [condition, old, replacement] = merge.parameters() else {
            panic!("merge<{type_:?}> should retain its three typed LIR parameters")
        };
        assert_eq!(old.type_(), type_);
        assert_eq!(replacement.type_(), type_);

        let entry = merge
            .find_block(merge.entry_block_id())
            .expect("the merge specialization entry should resolve");
        let MonomorphicLIRTerminatorKind::ConditionalBranch {
            condition: actual_condition,
            true_destination,
            false_destination,
        } = entry.terminator().kind()
        else {
            panic!("merge<{type_:?}> should retain its source conditional")
        };
        assert_eq!(*actual_condition, condition.value());
        assert!(true_destination.arguments().is_empty());
        let join = merge
            .find_block(false_destination.target())
            .expect("the no-else false edge should target the merge join");
        assert_destination(false_destination, join, &[old.value()]);

        let true_arm = merge
            .find_block(true_destination.target())
            .expect("the written arm should resolve");
        assert_destination(branch_destination(true_arm), join, &[replacement.value()]);
        let [merged] = join.parameters() else {
            panic!("merge<{type_:?}> should retain one typed join parameter")
        };
        assert_eq!(merged.type_(), type_);
        assert_returns(join, merged.value());
    }
}

fn branch_target_without_arguments(block: &MonomorphicLIRBlock) -> lace_ir::MonomorphicLIRBlockID {
    let MonomorphicLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("a continuing conditional arm should branch to its continuation")
    };
    assert!(destination.arguments().is_empty());
    destination.target()
}

fn branch_destination(block: &MonomorphicLIRBlock) -> &MonomorphicLIRBranchDestination {
    let MonomorphicLIRTerminatorKind::Branch(destination) = block.terminator().kind() else {
        panic!("the tested continuing arm should branch to its join")
    };
    destination
}

fn assert_destination(
    destination: &MonomorphicLIRBranchDestination,
    target: &MonomorphicLIRBlock,
    arguments: &[lace_ir::MonomorphicLIRValueID],
) {
    assert_eq!(destination.target(), target.id());
    assert_eq!(destination.arguments(), arguments);
}

fn assert_returns(block: &MonomorphicLIRBlock, expected: lace_ir::MonomorphicLIRValueID) {
    let MonomorphicLIRTerminatorKind::Return(actual) = block.terminator().kind() else {
        panic!("the selected block should return")
    };
    assert_eq!(*actual, expected);
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic `{name}`, found {matching:#?}")
    };
    function
}

fn function_named_with_return_type<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
    return_type: MonomorphicLIRType,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name && function.return_type() == return_type)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic `{name}` returning {return_type:?}, found {matching:#?}")
    };
    function
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    let syntax = parse_module(source);
    let checked = lace_sema::check_module(&syntax)
        .expect("the conditional monomorphization source should pass semantic analysis");
    let generic = lower_checked_program(&checked)
        .expect("the struct-free conditional fixture should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "conditional CFGs should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("conditional-monomorphization-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
