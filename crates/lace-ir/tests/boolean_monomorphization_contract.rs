//! Public sealed-LIR contracts for Boolean values after specialization.
//!
//! Monomorphization closes the canonical Bool type exactly once per reachable
//! generic key and publishes Boolean constants without symbolic or semantic
//! state. The sealed result is therefore directly consumable by native
//! backends through the same typed SSA interface as Int32.

use lace_ir::{
    dump_monomorphic_lir, lower_checked_program, monomorphize_lir, MonomorphicLIRFunction,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn both_boolean_constants_survive_sealing_and_dump_deterministically() {
    let first = monomorphize(
        "func truth() -> Bool { return true }\n\
         func falsehood() -> Bool { return false }\n",
    );
    let second = monomorphize(
        "func truth() -> Bool { return true }\n\
         func falsehood() -> Bool { return false }\n",
    );

    assert_eq!(
        dump_monomorphic_lir(&first),
        concat!(
            "function truth [linkage: truth]() -> Bool\n",
            "  origin root\n",
            "  block block<0>() [entry] [display: entry]\n",
            "    %0 = boolean true : Bool\n",
            "    return %0\n",
            "function falsehood [linkage: falsehood]() -> Bool\n",
            "  origin root\n",
            "  block block<0>() [entry] [display: entry]\n",
            "    %0 = boolean false : Bool\n",
            "    return %0\n",
        )
    );
    assert_eq!(dump_monomorphic_lir(&first), dump_monomorphic_lir(&second));
    assert_boolean_function(function_named(&first, "truth"), true);
    assert_boolean_function(function_named(&first, "falsehood"), false);
}

#[test]
fn identity_bool_and_int32_have_distinct_closed_instances_and_linkage() {
    let program = monomorphize(
        "func identity<T>(value: T) -> T { return value }\n\
         func use_identity() -> Bool {\n\
             let _ = identity<Int32>(0)\n\
             return identity<Bool>(true)\n\
         }\n",
    );
    let identities = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == "identity")
        .collect::<Vec<_>>();
    let [_, _] = identities.as_slice() else {
        panic!("Bool and Int32 should produce exactly two sealed identity instances");
    };
    let bool_identity = identities
        .iter()
        .copied()
        .find(|function| function.return_type() == MonomorphicLIRType::Bool)
        .expect("one identity instance should return Bool");
    let int32_identity = identities
        .iter()
        .copied()
        .find(|function| function.return_type() == MonomorphicLIRType::Int32)
        .expect("one identity instance should return Int32");
    let [parameter] = bool_identity.parameters() else {
        panic!("identity<Bool> should retain its runtime parameter");
    };

    assert_ne!(bool_identity.linkage_name(), int32_identity.linkage_name());
    assert_eq!(parameter.type_(), MonomorphicLIRType::Bool);
    assert_eq!(bool_identity.return_type(), MonomorphicLIRType::Bool);
    let [block] = bool_identity.blocks() else {
        panic!("identity<Bool> should retain one block");
    };
    assert!(block.instructions().is_empty());
    let MonomorphicLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("the specialized identity function should end with return")
    };
    assert_eq!(*returned, parameter.value());
}

fn assert_boolean_function(function: &MonomorphicLIRFunction, expected: bool) {
    assert_eq!(function.return_type(), MonomorphicLIRType::Bool);
    let [block] = function.blocks() else {
        panic!("the literal function should have one sealed block");
    };
    let [instruction] = block.instructions() else {
        panic!("the literal function should have one sealed constant");
    };
    assert_eq!(instruction.result_type(), MonomorphicLIRType::Bool);
    assert!(matches!(
        instruction.kind(),
        MonomorphicLIRInstructionKind::BooleanConstant(value) if *value == expected
    ));
    let MonomorphicLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("a Boolean constant function should end with return")
    };
    assert_eq!(*returned, instruction.result());
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(&module)
        .expect("the Boolean monomorphization contract should pass semantic analysis");
    let generic = lower_checked_program(&checked).expect("checked source should lower");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "Boolean runtime values should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("boolean-monomorphization-contract.lace", source);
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
