//! Downstream contracts for semantic function types.
//!
//! Generic LIR must preserve a function type as label-sensitive compile-time
//! structure so that it can participate in specialization without becoming an
//! executable value. Monomorphization therefore accepts function types used
//! only as generic arguments, including dependent nested structure, while a
//! function type that reaches a runtime signature stops at a focused readiness
//! diagnostic. These tests protect both sides of that boundary.
//!

use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, GenericLIRBuiltinType,
    GenericLIRCallableReference, GenericLIRCompileTimeTermID, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRSubstitutionEnvironmentKind,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn compile_time_function_type_arguments_survive_generic_lir_and_monomorphization() {
    let generic = lower(
        "func remember<T: Type>() -> Unit {}\n\
         func main() -> Unit { remember<Func (in: Int32, true: Bool) -> Unit>(); }\n",
    );
    let argument = only_call_type_argument(&generic, "main");
    let term = generic
        .term(argument)
        .expect("the generic argument should belong to the lowered program");
    let GenericLIRCompileTimeTermKind::FunctionType {
        parameters,
        result_type,
    } = term.kind()
    else {
        panic!("the function type should remain structural generic-LIR data");
    };
    let [input, flag] = parameters.as_slice() else {
        panic!("the source function type should retain both parameter slots");
    };

    assert_eq!(input.external_label(), Some("in"));
    assert_builtin_type(&generic, input.type_().term(), GenericLIRBuiltinType::Int32);
    assert_eq!(flag.external_label(), Some("true"));
    assert_builtin_type(&generic, flag.type_().term(), GenericLIRBuiltinType::Bool);
    assert_builtin_type(&generic, result_type.term(), GenericLIRBuiltinType::Unit);
    assert!(
        dump_lir_program(&generic).contains("Func (in: Int32, true: Bool) -> Unit"),
        "generic-LIR display should expose the complete canonical type"
    );

    monomorphize_lir(&generic)
        .expect("a function type used only as a generic key requires no runtime ABI");
}

#[test]
fn labels_distinguish_specialization_keys_while_equal_function_types_share_one_key() {
    let generic = lower(
        "func remember<T: Type>() -> Unit {}\n\
         func main() -> Unit {\n\
             remember<Func (left: Int32) -> Unit>()\n\
             remember<Func (right: Int32) -> Unit>()\n\
             remember<Func (left: Int32) -> Unit>()\n\
         }\n",
    );
    let monomorphic = monomorphize_lir(&generic)
        .expect("closed function-type keys should be valid compile-time arguments");
    let remembered = monomorphic
        .functions()
        .iter()
        .filter(|function| function.display_name() == "remember")
        .collect::<Vec<_>>();

    assert_eq!(
        remembered.len(),
        2,
        "left and right labels need distinct instances, while the repeated left key must reuse one"
    );
    assert_ne!(
        remembered[0].linkage_name(),
        remembered[1].linkage_name(),
        "label identity must survive into native specialization linkage"
    );
}

#[test]
fn nested_dependent_function_types_close_recursively() {
    let generic = lower(
        "func remember<T: Type>() -> Unit {}\n\
         func relay<U: Type>() -> Unit {\n\
             remember<Func (Func (U) -> U) -> U>()\n\
         }\n\
         func main() -> Unit { relay<Int32>(); }\n",
    );

    monomorphize_lir(&generic).expect(
        "closing relay<Int32> should substitute every nested function-type child without an ABI use",
    );
}

#[test]
fn runtime_function_types_stop_at_a_focused_monomorphic_readiness_diagnostic() {
    let generic = lower("func consume(callback: Func (Int32) -> Int32) -> Unit {}\n");
    let error = monomorphize_lir(&generic)
        .expect_err("a runtime function parameter requires deferred function-value lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported runtime function type should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "monomorphic LIR does not support first-class function values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this runtime use of a function type requires function-value representation and ABI lowering"
    );
}

/// Finds the sole compile-time argument carried by a caller's generic call.
///
/// The contract fixtures intentionally contain one direct call and one generic
/// substitution frame. Walking those public IR relationships here keeps each
/// assertion focused on the structural function type stored in that frame.
///
fn only_call_type_argument(
    program: &GenericLIRProgram,
    caller_name: &str,
) -> GenericLIRCompileTimeTermID {
    let caller = function_named(program, caller_name);
    let instruction = caller
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find(|instruction| matches!(instruction.kind(), GenericLIRInstructionKind::Call { .. }))
        .expect("the caller should contain one direct generic call");
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(reference),
        ..
    } = instruction.kind()
    else {
        panic!("the source call should target a Lace function");
    };
    let environment = program
        .environment(reference.environment())
        .expect("the call environment should belong to the generic-LIR program");
    let GenericLIRSubstitutionEnvironmentKind::Frame { arguments, .. } = environment.kind() else {
        panic!("an explicit generic call should retain one substitution frame");
    };
    let [argument] = arguments.as_slice() else {
        panic!("remember should receive exactly one compile-time argument");
    };
    *argument
}

/// Returns one lowered function by its source-level binding name.
///
/// Generic LIR assigns identities to functions and declarations separately;
/// this helper follows the declaration-to-binding edge instead of depending on
/// presentation order or arena indexes.
///
fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("expected lowered function `{expected_name}`"))
}

/// Requires one structural child to denote the expected built-in type.
///
fn assert_builtin_type(
    program: &GenericLIRProgram,
    term: GenericLIRCompileTimeTermID,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(term)
        .expect("a function-type component should belong to its generic-LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

/// Checks and lowers one focused source module into sealed generic LIR.
///
fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("the function-type lowering contract source should pass semantic analysis");
    lower_checked_program(&checked)
        .expect("the struct-free function-type fixture should lower to generic LIR")
}

/// Parses one ordinary module chunk for the lowering contracts.
///
fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("function-type-lowering-contract.lace", text);
    let source = sources
        .source(source_id)
        .expect("the contract source should remain registered");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole contract source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span)
        .expect("the function-type lowering contract should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the function-type lowering contract should parse")
}
