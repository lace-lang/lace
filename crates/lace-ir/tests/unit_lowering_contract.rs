//! Public generic-LIR contracts for Lace's singleton runtime value.
//!
//! Unit is an ordinary typed SSA value at this boundary. Source spelling only
//! determines where that value originates: an explicit `()`, a bare return,
//! and implicit function completion all define the same operation. Parameters
//! and calls carry the same canonical type and participate in ordinary value
//! identity even when a call result has no consumer.

use lace_ir::{
    dump_lir_program, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeTermID, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIRDeclarationKind, GenericLIRFunction, GenericLIRInstruction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRSubstitutionEnvironmentKind,
    GenericLIRTerminatorKind, GenericLIRType, GenericLIRValueID,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn every_unit_completion_form_defines_the_same_typed_return_operation() {
    let program = lower(
        "alias Done = Unit\n\
         func explicit() -> Done { return () }\n\
         func bare() -> Unit { return }\n\
         func implicit() -> Done {}\n",
    );
    let explicit = only_unit_definition(&program, function_named(&program, "explicit"));
    let bare = only_unit_definition(&program, function_named(&program, "bare"));
    let implicit = only_unit_definition(&program, function_named(&program, "implicit"));

    assert_eq!(explicit.kind(), bare.kind());
    assert_eq!(explicit.kind(), implicit.kind());
    assert_eq!(explicit.result_type(), bare.result_type());
    assert_eq!(explicit.result_type(), implicit.result_type());
    assert_eq!(
        dump_lir_program(&program),
        concat!(
            "module\n",
            "  function explicit -> Unit\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      %0 = unit : Unit\n",
            "      return %0\n",
            "  function bare -> Unit\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      %0 = unit : Unit\n",
            "      return %0\n",
            "  function implicit -> Unit\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      %0 = unit : Unit\n",
            "      return %0\n",
        )
    );
}

#[test]
fn a_unit_parameter_is_the_canonical_value_returned_through_an_alias() {
    let program = lower("alias Done = Unit\nfunc keep(value: Done) -> Unit { return value }\n");
    let keep = function_named(&program, "keep");
    let [parameter] = keep.parameters() else {
        panic!("keep should retain its Unit parameter")
    };
    let block = only_block(keep);

    assert_unit_type(&program, parameter.type_());
    assert_unit_type(&program, keep.return_type());
    assert_eq!(parameter.type_(), keep.return_type());
    assert!(block.instructions().is_empty());
    assert_return(block.terminator().kind(), parameter.value());
}

#[test]
fn unit_returning_calls_define_values_whether_unused_or_returned() {
    let program = lower(
        "func make_unit() -> Unit { return () }\n\
         func keep(value: Unit) -> Unit { return value }\n\
         func calls(value: Unit) -> Unit {\n\
             make_unit()\n\
             return keep(value)\n\
         }\n",
    );
    let make_unit = function_named(&program, "make_unit");
    let keep = function_named(&program, "keep");
    let calls = function_named(&program, "calls");
    let [parameter] = calls.parameters() else {
        panic!("calls should retain its Unit parameter")
    };
    let block = only_block(calls);
    let [unused_call, returned_call] = block.instructions() else {
        panic!("both Unit-returning source calls should define instructions")
    };

    assert_function_call(&program, unused_call, make_unit, &[]);
    assert_function_call(&program, returned_call, keep, &[parameter.value()]);
    assert_unit_type(&program, unused_call.result_type());
    assert_unit_type(&program, returned_call.result_type());
    assert_ne!(unused_call.result(), returned_call.result());
    assert_return(block.terminator().kind(), returned_call.result());
}

#[test]
fn identity_unit_instantiates_both_the_call_signature_and_result() {
    let program = lower(
        "func identity<T>(value: T) -> T { return value }\n\
         func apply(value: Unit) -> Unit { return identity<Unit>(value) }\n",
    );
    let identity = function_named(&program, "identity");
    let apply = function_named(&program, "apply");
    let [parameter] = apply.parameters() else {
        panic!("apply should retain its Unit parameter")
    };
    let block = only_block(apply);
    let [instruction] = block.instructions() else {
        panic!("apply should retain the identity<Unit> call")
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(call),
        arguments,
    } = instruction.kind()
    else {
        panic!("identity<Unit> should lower to a Lace function call")
    };

    assert_eq!(call.template(), identity.id());
    assert_eq!(arguments, &[parameter.value()]);
    assert_unit_type(&program, parameter.type_());
    assert_unit_type(&program, apply.return_type());
    assert_unit_type(&program, instruction.result_type());
    assert_return(block.terminator().kind(), instruction.result());

    let environment = program
        .environment(call.environment())
        .expect("the identity<Unit> environment should belong to its LIR program");
    let GenericLIRSubstitutionEnvironmentKind::Frame {
        parent,
        generic,
        arguments,
        evidence,
    } = environment.kind()
    else {
        panic!("identity<Unit> should retain one concrete substitution frame")
    };
    let identity_declaration = program
        .declaration(identity.declaration())
        .expect("the identity function declaration should resolve");
    let outer_declaration = identity_declaration
        .outer_content()
        .and_then(|id| program.declaration(id))
        .expect("identity should retain its generic wrapper");
    let GenericLIRDeclarationKind::Generic(identity_generic) = outer_declaration.kind() else {
        panic!("identity's outer declaration should be generic")
    };
    let [unit_argument] = arguments.as_slice() else {
        panic!("identity<Unit> should retain one compile-time type argument")
    };

    assert_eq!(*parent, program.empty_environment());
    assert_eq!(generic.generic(), identity_generic);
    assert_eq!(generic.environment(), program.empty_environment());
    assert_unit_term(&program, *unit_argument);
    assert!(evidence.is_empty());
}

fn only_unit_definition<'program>(
    program: &GenericLIRProgram,
    function: &'program GenericLIRFunction,
) -> &'program GenericLIRInstruction {
    assert_unit_type(program, function.return_type());
    let block = only_block(function);
    let [instruction] = block.instructions() else {
        panic!("a Unit completion should define exactly one singleton value")
    };

    assert!(matches!(
        instruction.kind(),
        GenericLIRInstructionKind::UnitConstant
    ));
    assert_unit_type(program, instruction.result_type());
    assert_eq!(instruction.result_type(), function.return_type());
    assert_return(block.terminator().kind(), instruction.result());
    instruction
}

fn assert_function_call(
    program: &GenericLIRProgram,
    instruction: &GenericLIRInstruction,
    expected_function: &GenericLIRFunction,
    expected_arguments: &[GenericLIRValueID],
) {
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(call),
        arguments,
    } = instruction.kind()
    else {
        panic!("the source call should lower to a Lace function call")
    };

    assert_eq!(call.template(), expected_function.id());
    assert_eq!(arguments, expected_arguments);
    assert_eq!(call.environment(), program.empty_environment());
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function_name(program, function) == expected_name)
        .unwrap_or_else(|| panic!("expected a lowered function named `{expected_name}`"))
}

fn function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    let declaration = program
        .declaration(function.declaration())
        .expect("function declarations belong to their generic LIR program");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("source functions retain their written names")
}

fn only_block(function: &GenericLIRFunction) -> &lace_ir::GenericLIRBlock {
    let [block] = function.blocks() else {
        panic!("the source function should lower to one entry block")
    };
    block
}

fn assert_return(terminator: &GenericLIRTerminatorKind, expected: GenericLIRValueID) {
    let GenericLIRTerminatorKind::Return(actual) = terminator else {
        panic!("the straight-line Unit fixture should end by returning")
    };
    assert_eq!(*actual, expected);
}

fn assert_unit_type(program: &GenericLIRProgram, type_: GenericLIRType) {
    assert_unit_term(program, type_.term());
}

fn assert_unit_term(program: &GenericLIRProgram, term: GenericLIRCompileTimeTermID) {
    let term = program
        .term(term)
        .expect("canonical Unit terms belong to their generic LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Unit
        ))
    ));
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(&module)
        .expect("the Unit lowering contract should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free Unit fixture should lower to generic LIR")
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("unit-lowering-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse as a module")
}
