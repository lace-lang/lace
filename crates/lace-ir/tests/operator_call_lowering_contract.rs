//! Public lowering contracts for declaration-backed infix operator calls.
//!
//! Semantic association chooses an expression tree and overload resolution
//! chooses one ordinary Lace declaration. Generic LIR must preserve that
//! decision as an ordinary function call: neither lowering nor later linkage
//! assignment may rediscover an operator from its symbolic spelling. Symbolic
//! source names also require object-file-safe, deterministic linkage without
//! colliding with ordinary identifiers that happen to resemble the encoding.

use std::collections::HashSet;

use lace_ir::{
    monomorphize_lir, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeTermKind, GenericLIRConcreteValue, GenericLIRFunction,
    GenericLIRFunctionReference, GenericLIRInstruction, GenericLIRInstructionKind,
    GenericLIRProgram, GenericLIRType, GenericLIRValueID,
};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn operator_expression_lowers_to_the_exact_ordinary_function_in_operand_order() {
    let program = lower(
        "precedence Selection { associativity: left }\n\
         infix operator %% : Selection\n\
         infix func %%(left: Int32, right: Int32) -> Int32 { return right }\n\
         infix func %%(left: Bool, right: Bool) -> Bool { return left }\n\
         func select(left: Int32, right: Int32) -> Int32 { return left %% right }\n",
    );
    let operator = function_named_with_parameter_type(&program, "%%", GenericLIRBuiltinType::Int32);
    let select = function_named(&program, "select");
    let [left, right] = select.parameters() else {
        panic!("select should retain its left and right operands")
    };
    let [block] = select.blocks() else {
        panic!("select should lower to one entry block")
    };
    let [instruction] = block.instructions() else {
        panic!("the operator expression should lower to one call")
    };
    let (target, arguments) = ordinary_function_call(instruction);

    assert_eq!(
        target.template(),
        operator.id(),
        "lowering must preserve the exact operator overload selected by semantic analysis"
    );
    assert_eq!(
        arguments,
        &[left.value(), right.value()],
        "the infix surface order is the ordinary function's positional argument order"
    );
}

#[test]
fn symbolic_overloads_receive_safe_unique_deterministic_linkage() {
    // `lace_fn_n2_2525_o0` is exactly the shape used to encode the first `%%`
    // overload. Encoding every source spelling injectively keeps such an
    // ordinary identifier from impersonating the symbolic declaration it
    // happens to resemble.
    const SOURCE: &str = "precedence Selection { associativity: left }\n\
                         infix operator %% : Selection\n\
                         infix func %%(left: Int32, right: Int32) -> Int32 { return right }\n\
                         infix func %%(left: Bool, right: Bool) -> Bool { return left }\n\
                         func lace_fn_n2_2525_o0(value: Int32) -> Int32 { return value }\n\
                         func main() -> Int32 { return 0 }\n";

    let first = lower(SOURCE);
    let repeated = lower(SOURCE);
    let first_linkage = linkage_stems(&first);
    let repeated_linkage = linkage_stems(&repeated);

    assert_eq!(
        first_linkage, repeated_linkage,
        "linkage must depend on stable source identity rather than arena ownership"
    );
    assert_eq!(
        first_linkage.iter().collect::<HashSet<_>>().len(),
        first_linkage.len(),
        "every source function, including same-spelling overloads, needs distinct linkage"
    );
    assert!(
        first_linkage
            .iter()
            .all(|stem| is_safe_linkage_stem(stem)),
        "non-entry linkage must use only lowercase ASCII, digits, and underscores: {first_linkage:?}"
    );
    assert_eq!(function_named(&first, "main").linkage_stem(), "main");
}

#[test]
fn a_generic_symbolic_operator_keeps_safe_specialized_native_linkage() {
    let generic = lower(
        "precedence Selection { associativity: left }\n\
         infix operator %% : Selection\n\
         infix func %%<T>(left: T, right: T) -> T { return right }\n\
         func main() -> Int32 { return 19 %% 73 }\n",
    );
    let sealed = monomorphize_lir(&generic)
        .expect("the concrete generic operator application should monomorphize");
    let linkage = sealed
        .functions()
        .iter()
        .map(|function| function.linkage_name())
        .collect::<Vec<_>>();
    let operator = sealed
        .functions()
        .iter()
        .find(|function| function.display_name() == "%%")
        .expect("the generic operator should produce one reachable specialization");

    assert!(linkage.iter().all(|name| is_safe_linkage_stem(name)));
    assert_eq!(linkage.iter().collect::<HashSet<_>>().len(), linkage.len());
    assert_eq!(
        sealed
            .functions()
            .iter()
            .find(|function| function.display_name() == "main")
            .expect("the program should retain its entry function")
            .linkage_name(),
        "main"
    );
    assert!(operator.linkage_name().contains("_lace_specialization_"));
}

fn linkage_stems(program: &GenericLIRProgram) -> Vec<&str> {
    program
        .functions()
        .iter()
        .map(GenericLIRFunction::linkage_stem)
        .collect()
}

fn is_safe_linkage_stem(stem: &str) -> bool {
    !stem.is_empty()
        && stem.chars().all(|character| {
            character.is_ascii_lowercase() || character.is_ascii_digit() || character == '_'
        })
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    display_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function_name(program, function) == display_name)
        .unwrap_or_else(|| panic!("expected one lowered `{display_name}` function"))
}

fn function_named_with_parameter_type<'program>(
    program: &'program GenericLIRProgram,
    display_name: &str,
    parameter_type: GenericLIRBuiltinType,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            function_name(program, function) == display_name
                && function
                    .parameters()
                    .iter()
                    .all(|parameter| has_builtin_type(program, parameter.type_(), parameter_type))
        })
        .unwrap_or_else(|| {
            panic!("expected one lowered `{display_name}` function over {parameter_type:?}")
        })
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
        .expect("source functions retain their diagnostic spelling")
}

fn has_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) -> bool {
    program.term(type_.term()).is_some_and(|term| {
        matches!(
            term.kind(),
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
                if *actual == expected
        )
    })
}

fn ordinary_function_call(
    instruction: &GenericLIRInstruction,
) -> (GenericLIRFunctionReference, &[GenericLIRValueID]) {
    let GenericLIRInstructionKind::Call {
        callable,
        arguments,
    } = instruction.kind()
    else {
        panic!("an infix application should lower through the generic call instruction")
    };
    let GenericLIRCallableReference::Function(function) = callable else {
        panic!("a user-defined operator must remain an ordinary Lace function, not an intrinsic")
    };

    (*function, arguments)
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("the declaration-backed operator fixture should pass semantic analysis");

    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free operator fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("operator-call-lowering-contract.lace", text);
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
