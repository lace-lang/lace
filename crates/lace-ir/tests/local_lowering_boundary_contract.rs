//! Public value-flow contracts for local bindings in generic LIR.
//!
//! HIR deliberately represents a local name as a readable place, but the
//! generic LIR needs no runtime storage merely because a place is mutable.
//! Lowering evaluates the binding initializer once and records it as the
//! local's current SSA value. These contracts observe that boundary through
//! public LIR identities: introduction and reads must never create a second
//! instruction, value, load, or store. Assignment evaluates its right-hand
//! side against the old map and then replaces exactly one local entry, so
//! successive reads observe successive SSA values without stack storage.

use lace_ir::{
    GenericLIRCallableReference, GenericLIRFunction, GenericLIRInstruction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRTerminatorKind, GenericLIRValueID,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn inferred_and_ascribed_locals_reuse_initializer_values_in_calls_and_returns() {
    let program = lower(
        "func relay(value: Int32) -> Int32 { return value }\n\
         func inferred(value: Int32) -> Int32 {\n\
             let local = relay(value)\n\
             return relay(local)\n\
         }\n\
         func ascribed(value: Int32) -> Int32 {\n\
             let local: Int32 = relay(value)\n\
             return local\n\
         }\n",
    );
    let relay = function_named(&program, "relay");

    let inferred = function_named(&program, "inferred");
    let [inferred_parameter] = inferred.parameters() else {
        panic!("inferred should retain its source parameter")
    };
    let inferred_block = only_block(inferred);
    let [initializer, consumer] = inferred_block.instructions() else {
        panic!("inferred should evaluate exactly its two written calls")
    };

    assert_direct_call(initializer, relay, &[inferred_parameter.value()]);
    assert_direct_call(consumer, relay, &[initializer.result()]);
    assert_return(inferred_block, consumer.result());

    let ascribed = function_named(&program, "ascribed");
    let [ascribed_parameter] = ascribed.parameters() else {
        panic!("ascribed should retain its source parameter")
    };
    let ascribed_block = only_block(ascribed);
    let [initializer] = ascribed_block.instructions() else {
        panic!("the ascribed binding should evaluate its initializer once")
    };

    assert_direct_call(initializer, relay, &[ascribed_parameter.value()]);
    assert_return(ascribed_block, initializer.result());
}

#[test]
fn a_generic_local_aliases_its_symbolically_typed_parameter() {
    let program = lower(
        "func identity<T>(value: T) -> T {\n\
             let local = value\n\
             return local\n\
         }\n",
    );
    let identity = function_named(&program, "identity");
    let [parameter] = identity.parameters() else {
        panic!("identity should retain its symbolically typed parameter")
    };
    let block = only_block(identity);

    assert!(
        block.instructions().is_empty(),
        "binding and reading an immutable local must not materialize runtime operations"
    );
    assert_eq!(parameter.type_(), identity.return_type());
    assert_return(block, parameter.value());
}

#[test]
fn a_generic_mutable_local_publishes_its_initializer_as_the_first_ssa_version() {
    let program = lower(
        "func identity<T>(value: T) -> T {\n\
             var local = value\n\
             return local\n\
         }\n",
    );
    let identity = function_named(&program, "identity");
    let [parameter] = identity.parameters() else {
        panic!("identity should retain its symbolically typed parameter")
    };
    let block = only_block(identity);

    assert!(
        block.instructions().is_empty(),
        "introducing and reading a var must not materialize allocation, load, or store operations"
    );
    assert_eq!(parameter.type_(), identity.return_type());
    assert_return(block, parameter.value());
}

#[test]
fn successive_assignments_read_and_replace_the_exact_previous_ssa_version() {
    let program = lower(
        "func next(value: Int32) -> Int32 { return value }\n\
         func advance(input: Int32) -> Int32 {\n\
             var current = input\n\
             current = next(current)\n\
             current = next(current)\n\
             return current\n\
         }\n",
    );
    let next = function_named(&program, "next");
    let advance = function_named(&program, "advance");
    let [input] = advance.parameters() else {
        panic!("advance should retain its source parameter");
    };
    let block = only_block(advance);
    let [first_version, second_version] = block.instructions() else {
        panic!("only the two written calls should materialize instructions");
    };

    assert_direct_call(first_version, next, &[input.value()]);
    assert_direct_call(second_version, next, &[first_version.result()]);
    assert_return(block, second_version.result());
}

#[test]
fn generic_and_unit_replacements_alias_the_replacement_parameters() {
    let program = lower(
        "func replace<T>(first: T, second: T) -> T {\n\
             var current = first\n\
             current = second\n\
             return current\n\
         }\n\
         func replace_unit(first: Unit, second: Unit) -> Unit {\n\
             var current = first\n\
             current = second\n\
             return current\n\
         }\n",
    );

    for name in ["replace", "replace_unit"] {
        let function = function_named(&program, name);
        let [_, replacement] = function.parameters() else {
            panic!("{name} should retain both source parameters");
        };
        let block = only_block(function);

        assert!(
            block.instructions().is_empty(),
            "local assignment itself must not become an allocation, load, store, or copy"
        );
        assert_return(block, replacement.value());
    }
}

#[test]
fn mutable_wildcards_publish_neither_values_nor_local_aliases() {
    let program = lower(
        "func retain(value: Int32) -> Int32 {\n\
             var _ = value\n\
             var _: Int32 = value\n\
             var current = value\n\
             return current\n\
         }\n",
    );
    let retain = function_named(&program, "retain");
    let [parameter] = retain.parameters() else {
        panic!("retain should preserve its source parameter")
    };
    let block = only_block(retain);

    assert!(
        block.instructions().is_empty(),
        "wildcard evaluation and the named first version should reuse the parameter value"
    );
    assert_return(block, parameter.value());
}

#[test]
fn a_unit_local_reuses_the_call_value_that_initialized_it() {
    let program = lower(
        "func make() -> Unit { return () }\n\
         func relay() -> Unit {\n\
             let local: Unit = make()\n\
             return local\n\
         }\n",
    );
    let make = function_named(&program, "make");
    let relay = function_named(&program, "relay");
    let relay_block = only_block(relay);
    let [initializer] = relay_block.instructions() else {
        panic!("the Unit initializer call should be evaluated exactly once")
    };

    assert_direct_call(initializer, make, &[]);
    assert_eq!(initializer.result_type(), relay.return_type());
    assert_return(relay_block, initializer.result());
}

fn assert_direct_call(
    instruction: &GenericLIRInstruction,
    expected_target: &GenericLIRFunction,
    expected_arguments: &[GenericLIRValueID],
) {
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(target),
        arguments,
    } = instruction.kind()
    else {
        panic!("the source call should lower to an exact Lace function reference")
    };

    assert_eq!(target.template(), expected_target.id());
    assert_eq!(arguments, expected_arguments);
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| {
            let declaration = program
                .declaration(function.declaration())
                .expect("function declarations belong to their generic LIR program");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one lowered function named `{expected_name}`, found {matching:#?}")
    };
    function
}

fn only_block(function: &GenericLIRFunction) -> &lace_ir::GenericLIRBlock {
    let [block] = function.blocks() else {
        panic!("the source function should lower to one entry block")
    };
    block
}

fn assert_return(block: &lace_ir::GenericLIRBlock, expected: GenericLIRValueID) {
    let GenericLIRTerminatorKind::Return(actual) = block.terminator().kind() else {
        panic!("the straight-line local fixture should end by returning")
    };
    assert_eq!(*actual, expected);
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = lace_sema::check_module(&parse_module(text))
        .expect("the local-lowering contract should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free local fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("local-lowering-boundary-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the immutable-local lowering contract should parse")
}
