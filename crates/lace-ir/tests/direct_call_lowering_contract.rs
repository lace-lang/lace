//! Public contracts for stable LIR function identity and ordinary direct calls.
//!
//! Checked HIR identifies declarations independently of source order and
//! overload spelling. Lowering preserves that decision in a program-owned
//! function inventory: modules retain ordered function IDs, functions carry
//! distinct display and linkage names, and call instructions refer to callees
//! and runtime operands by stable LIR identities.

use std::collections::HashSet;

use lace_ir::{LIRFunction, LIRFunctionID, LIRInstruction, LIRProgram, LIRTerminator, LIRType};
use lace_literate::TokenRange;
use lace_sema::ModuleSyntaxInput;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn parameter_passthrough_uses_one_function_local_value() {
    let program = lower("func keep(value: Int32) -> Int32 { return value }\n");
    let [module] = program.modules() else {
        panic!("one source chunk should lower to one LIR module")
    };
    let [function] = program.functions() else {
        panic!("keep should lower to one program-owned function")
    };
    let [parameter] = function.parameters() else {
        panic!("keep should retain its one positional parameter")
    };
    let [block] = function.blocks() else {
        panic!("keep should lower to one entry block")
    };
    let LIRTerminator::Return(returned) = block.terminator();

    assert_eq!(function.display_name(), "keep");
    assert!(!function.linkage_name().is_empty());
    assert_eq!(module.function_ids(), &[function.id()]);
    assert_eq!(function_with_id(&program, function.id()), function);
    assert!(block.instructions().is_empty());
    assert_eq!(returned.value(), parameter.value());
    assert_eq!(parameter.parameter_type(), LIRType::Int32);
}

#[test]
fn a_forward_call_targets_the_preindexed_later_function() {
    let program = lower(
        "func caller(value: Int32) -> Int32 { return later(value) }\n\
         func later(value: Int32) -> Int32 { return value }\n",
    );
    let caller = function_named(&program, "caller", 1);
    let later = function_named(&program, "later", 1);
    let [caller_parameter] = caller.parameters() else {
        panic!("caller should retain its one parameter")
    };
    let [block] = caller.blocks() else {
        panic!("caller should lower to one entry block")
    };
    let [LIRInstruction::Call(call)] = block.instructions() else {
        panic!("caller should contain one direct call")
    };
    let LIRTerminator::Return(returned) = block.terminator();

    assert_eq!(
        program.modules()[0].function_ids(),
        &[caller.id(), later.id()],
        "module membership should preserve source order while bodies resolve by ID"
    );
    assert_eq!(call.callee(), later.id());
    assert_eq!(call.arguments(), &[caller_parameter.value()]);
    assert_eq!(call.value_type(), LIRType::Int32);
    assert_eq!(returned.value(), call.result());
    assert_eq!(function_with_id(&program, call.callee()), later);
}

#[test]
fn a_call_can_target_a_function_in_a_later_module_chunk() {
    let program = lower_modules(&[
        "func caller(value: Int32) -> Int32 { return later(value) }\n",
        "func later(value: Int32) -> Int32 { return value }\n",
    ]);
    let caller = function_named(&program, "caller", 1);
    let later = function_named(&program, "later", 1);
    let [caller_module, later_module] = program.modules() else {
        panic!("the two source chunks should remain distinct LIR modules")
    };
    let [block] = caller.blocks() else {
        panic!("caller should lower to one entry block")
    };
    let [LIRInstruction::Call(call)] = block.instructions() else {
        panic!("caller should contain one cross-module call")
    };

    assert_eq!(caller_module.function_ids(), &[caller.id()]);
    assert_eq!(later_module.function_ids(), &[later.id()]);
    assert_eq!(call.callee(), later.id());
}

#[test]
fn mutually_recursive_calls_cross_reference_stable_function_ids() {
    let program = lower(
        "func first(value: Int32) -> Int32 { return second(value) }\n\
         func second(value: Int32) -> Int32 { return first(value) }\n",
    );
    let first = function_named(&program, "first", 1);
    let second = function_named(&program, "second", 1);

    let [first_parameter] = first.parameters() else {
        panic!("first should retain its parameter value")
    };
    let [first_block] = first.blocks() else {
        panic!("first should lower to one entry block")
    };
    let [LIRInstruction::Call(first_call)] = first_block.instructions() else {
        panic!("first should contain one call to second")
    };
    let LIRTerminator::Return(first_return) = first_block.terminator();

    let [second_parameter] = second.parameters() else {
        panic!("second should retain its parameter value")
    };
    let [second_block] = second.blocks() else {
        panic!("second should lower to one entry block")
    };
    let [LIRInstruction::Call(second_call)] = second_block.instructions() else {
        panic!("second should contain one call to first")
    };
    let LIRTerminator::Return(second_return) = second_block.terminator();

    assert_ne!(first.id(), second.id());
    assert_eq!(first_call.callee(), second.id());
    assert_eq!(first_call.arguments(), &[first_parameter.value()]);
    assert_eq!(first_return.value(), first_call.result());
    assert_eq!(second_call.callee(), first.id());
    assert_eq!(second_call.arguments(), &[second_parameter.value()]);
    assert_eq!(second_return.value(), second_call.result());
}

#[test]
fn nested_calls_thread_results_through_runtime_arguments() {
    let program = lower(
        "func sink(value: Int32) -> Int32 { return value }\n\
         func nested(value: Int32) -> Int32 { return sink(sink(value)) }\n",
    );
    let sink = function_named(&program, "sink", 1);
    let nested = function_named(&program, "nested", 1);
    let [parameter] = nested.parameters() else {
        panic!("nested should retain its parameter value")
    };
    let [block] = nested.blocks() else {
        panic!("nested should lower to one entry block")
    };
    let [LIRInstruction::Call(inner), LIRInstruction::Call(outer)] = block.instructions() else {
        panic!("nested should lower its inner call before its outer call")
    };
    let LIRTerminator::Return(returned) = block.terminator();

    assert_eq!(inner.callee(), sink.id());
    assert_eq!(inner.arguments(), &[parameter.value()]);
    assert_eq!(inner.value_type(), LIRType::Int32);
    assert_eq!(outer.callee(), sink.id());
    assert_eq!(outer.arguments(), &[inner.result()]);
    assert_eq!(outer.value_type(), LIRType::Int32);
    assert_eq!(returned.value(), outer.result());
    assert_ne!(parameter.value(), inner.result());
    assert_ne!(parameter.value(), outer.result());
    assert_ne!(inner.result(), outer.result());
    assert_eq!(inner.result().function(), nested.id());
    assert_eq!(outer.result().function(), nested.id());
}

#[test]
fn overloads_share_a_display_name_but_not_identity_or_linkage() {
    const SOURCE: &str = "func choose(value: Int32) -> Int32 { return value }\n\
                          func choose(left: Int32, right: Int32) -> Int32 { return right }\n\
                          func select_one(value: Int32) -> Int32 { return choose(value) }\n\
                          func select_two(left: Int32, right: Int32) -> Int32 { return choose(left, right) }\n";

    let program = lower(SOURCE);
    let unary = function_named(&program, "choose", 1);
    let binary = function_named(&program, "choose", 2);
    let select_one = function_named(&program, "select_one", 1);
    let select_two = function_named(&program, "select_two", 2);

    assert_eq!(unary.display_name(), binary.display_name());
    assert_ne!(unary.id(), binary.id());
    assert_ne!(unary.linkage_name(), binary.linkage_name());

    let [select_one_block] = select_one.blocks() else {
        panic!("select_one should lower to one entry block")
    };
    let [LIRInstruction::Call(unary_call)] = select_one_block.instructions() else {
        panic!("select_one should call the unary overload")
    };
    let [select_two_block] = select_two.blocks() else {
        panic!("select_two should lower to one entry block")
    };
    let [LIRInstruction::Call(binary_call)] = select_two_block.instructions() else {
        panic!("select_two should call the binary overload")
    };

    assert_eq!(unary_call.callee(), unary.id());
    assert_eq!(binary_call.callee(), binary.id());
    assert_eq!(
        binary_call.arguments(),
        &[
            select_two.parameters()[0].value(),
            select_two.parameters()[1].value()
        ]
    );
    assert_eq!(function_with_id(&program, unary_call.callee()), unary);
    assert_eq!(function_with_id(&program, binary_call.callee()), binary);

    let linkage_names = program
        .functions()
        .iter()
        .map(LIRFunction::linkage_name)
        .collect::<HashSet<_>>();
    assert_eq!(linkage_names.len(), program.functions().len());
    assert!(linkage_names.iter().all(|name| !name.is_empty()));

    let repeated = lower(SOURCE);
    assert!(repeated.function(unary.id()).is_none());
    assert_eq!(program.functions().len(), repeated.functions().len());
    for (function, repeated_function) in program.functions().iter().zip(repeated.functions()) {
        assert_eq!(function.linkage_name(), repeated_function.linkage_name());
    }
}

#[test]
fn only_a_unique_valid_entry_uses_the_exact_main_linkage() {
    let program = lower(
        "func main(value: Int32) -> Int32 { return value }\n\
         func main() -> Int32 { return 0 }\n",
    );
    let invalid_overload = function_named(&program, "main", 1);
    let valid_entry = function_named(&program, "main", 0);

    assert_ne!(invalid_overload.linkage_name(), "main");
    assert_eq!(valid_entry.linkage_name(), "main");

    let invalid_only = lower("func main(value: Int32) -> Int32 { return value }\n");
    assert_ne!(invalid_only.functions()[0].linkage_name(), "main");
}

fn function_named<'program>(
    program: &'program LIRProgram,
    display_name: &str,
    parameter_count: usize,
) -> &'program LIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            function.display_name() == display_name
                && function.parameters().len() == parameter_count
        })
        .unwrap_or_else(|| {
            panic!("expected `{display_name}` with {parameter_count} lowered parameters")
        })
}

fn function_with_id(program: &LIRProgram, id: LIRFunctionID) -> &LIRFunction {
    program
        .function(id)
        .expect("a function ID published by this program should resolve")
}

fn lower(text: &str) -> LIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module).expect("the direct-call fixture should check");

    lace_ir::lower_checked_program(&checked).expect("the checked direct calls should lower")
}

fn lower_modules(texts: &[&str]) -> LIRProgram {
    let modules = texts
        .iter()
        .map(|text| parse_module(text))
        .collect::<Vec<_>>();
    let inputs = modules
        .iter()
        .enumerate()
        .map(|(index, module)| ModuleSyntaxInput::new(index, module))
        .collect::<Vec<_>>();
    let checked = lace_sema::check_modules_with_scraps(&inputs, &[], &[])
        .expect("the multi-module direct-call fixture should check");

    lace_ir::lower_checked_program(&checked).expect("the checked direct calls should lower")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("direct-call-lowering-contract.lace", text);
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
