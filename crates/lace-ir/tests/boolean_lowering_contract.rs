//! Public generic-LIR contracts for canonical Boolean runtime values.
//!
//! Semantic analysis fixes every Boolean literal at `Bool`. Generic lowering
//! preserves that checked fact as an ordinary typed SSA constant, while locals,
//! calls, and generic substitutions reuse the same value and type mechanisms as
//! every other runtime datum.

use lace_ir::{
    dump_lir_program, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeTermKind, GenericLIRConcreteValue, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRSubstitutionEnvironmentKind,
    GenericLIRTerminatorKind, GenericLIRType,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn both_literals_define_canonical_bool_ssa_values_and_dump_deterministically() {
    let program = lower(
        "func truth() -> Bool { return true }\n\
         func falsehood() -> Bool { return false }\n",
    );

    assert_eq!(
        dump_lir_program(&program),
        concat!(
            "module\n",
            "  function truth -> Bool\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      %0 = boolean true : Bool\n",
            "      return %0\n",
            "  function falsehood -> Bool\n",
            "    block block<0>() [entry] [display: entry]\n",
            "      %0 = boolean false : Bool\n",
            "      return %0\n",
        )
    );

    assert_boolean_function(&program, function_named(&program, "truth"), true);
    assert_boolean_function(&program, function_named(&program, "falsehood"), false);
}

#[test]
fn bool_locals_calls_and_identity_specialization_share_ordinary_value_flow() {
    let program = lower(
        "func identity<T>(value: T) -> T { return value }\n\
         func keep(value: Bool) -> Bool { return value }\n\
         func exercise() -> Bool {\n\
             let inferred = true\n\
             let ascribed: Bool = false\n\
             let _ = keep(inferred)\n\
             return identity<Bool>(ascribed)\n\
         }\n",
    );
    let exercise = function_named(&program, "exercise");
    let [block] = exercise.blocks() else {
        panic!("exercise should lower to one entry block");
    };
    let [true_constant, false_constant, keep_call, identity_call] = block.instructions() else {
        panic!("exercise should retain two constants and two calls");
    };

    assert!(matches!(
        true_constant.kind(),
        GenericLIRInstructionKind::BooleanConstant(true)
    ));
    assert!(matches!(
        false_constant.kind(),
        GenericLIRInstructionKind::BooleanConstant(false)
    ));
    for type_ in [
        exercise.return_type(),
        true_constant.result_type(),
        false_constant.result_type(),
        keep_call.result_type(),
        identity_call.result_type(),
    ] {
        assert_bool_type(&program, type_);
    }

    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(keep),
        arguments: keep_arguments,
    } = keep_call.kind()
    else {
        panic!("keep(inferred) should retain one direct function call");
    };
    assert_eq!(keep.template(), function_named(&program, "keep").id());
    assert_eq!(keep_arguments, &[true_constant.result()]);

    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(identity),
        arguments: identity_arguments,
    } = identity_call.kind()
    else {
        panic!("identity<Bool>(ascribed) should retain one generic call");
    };
    assert_eq!(
        identity.template(),
        function_named(&program, "identity").id()
    );
    assert_eq!(identity_arguments, &[false_constant.result()]);
    let environment = program
        .environment(identity.environment())
        .expect("the identity<Bool> environment should resolve");
    let GenericLIRSubstitutionEnvironmentKind::Frame { arguments, .. } = environment.kind() else {
        panic!("identity<Bool> should retain one substitution frame");
    };
    let [bool_argument] = arguments.as_slice() else {
        panic!("identity<Bool> should retain one type argument");
    };
    assert_bool_term(&program, *bool_argument);

    let GenericLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("the straight-line Boolean fixture should end by returning")
    };
    assert_eq!(*returned, identity_call.result());
}

fn assert_boolean_function(
    program: &GenericLIRProgram,
    function: &GenericLIRFunction,
    expected: bool,
) {
    assert_bool_type(program, function.return_type());
    let [block] = function.blocks() else {
        panic!("the literal function should lower to one block");
    };
    let [instruction] = block.instructions() else {
        panic!("the literal function should lower to one constant");
    };
    assert!(matches!(
        instruction.kind(),
        GenericLIRInstructionKind::BooleanConstant(value) if *value == expected
    ));
    assert_bool_type(program, instruction.result_type());
    let GenericLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("the straight-line Boolean fixture should end by returning")
    };
    assert_eq!(*returned, instruction.result());
}

fn assert_bool_type(program: &GenericLIRProgram, type_: GenericLIRType) {
    assert_bool_term(program, type_.term());
}

fn assert_bool_term(program: &GenericLIRProgram, term: lace_ir::GenericLIRCompileTimeTermID) {
    let term = program
        .term(term)
        .expect("canonical Bool terms belong to their generic LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(
            GenericLIRBuiltinType::Bool
        ))
    ));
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
        .unwrap_or_else(|| panic!("expected a lowered function named `{expected_name}`"))
}

fn lower(source: &str) -> GenericLIRProgram {
    let module = parse_module(source);
    let checked = lace_sema::check_module(&module)
        .expect("the Boolean lowering contract should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free Boolean fixture should lower to generic LIR")
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("boolean-lowering-contract.lace", source);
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
