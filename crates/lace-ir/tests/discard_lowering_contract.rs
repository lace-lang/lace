//! Public lowering contract for a wildcard binding's synthesized initializer.
//!
//! A wildcard binding asks semantic analysis to synthesize its initializer and
//! introduces no local place for the result. LIR lowering must therefore
//! consume the checked initializer rather than reject the statement or infer
//! the expression's meaning again. Generic LIR can represent platform `Int`
//! even though the current LLVM ordinary subset cannot emit it, so this
//! boundary preserves the wildcard computation instead of rejecting it.

use lace_literate::TokenRange;
use lace_sema::{HIRBindingPattern, HIRDeclaration, HIRExpression, HIRStatement};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn wildcard_binding_lowering_preserves_the_checked_int_computation() {
    let text = "func main() -> Int32 { let _ = 7; return 0 }\n";
    let literal_start = text
        .find('7')
        .expect("the fixture should contain its discarded integer literal");
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("a wildcard discard with a synthesizable initializer should check");
    let [checked_module] = checked.modules() else {
        panic!("the source should produce exactly one checked module");
    };
    let [HIRDeclaration::Function(main)] = checked_module.declarations() else {
        panic!("the source should produce exactly one checked function");
    };
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = main.body().statements() else {
        panic!("the checked body should preserve the wildcard binding before its return");
    };
    assert!(matches!(
        binding.pattern(),
        HIRBindingPattern::Wildcard { .. }
    ));
    assert!(binding.pattern().introduced_local().is_none());
    let HIRExpression::IntegerLiteral(initializer) = binding.initializer() else {
        panic!("the wildcard initializer should be a synthesized integer literal");
    };

    assert_eq!(initializer.text(), "7");
    assert_eq!(initializer.checked_type(), checked.types().int());
    assert_eq!(initializer.span().start().offset(), literal_start);
    assert_eq!(initializer.span().len(), 1);

    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free discard fixture should lower to generic LIR");
    let [function] = lir.functions() else {
        panic!("main should lower to one function template")
    };
    let [block] = function.blocks() else {
        panic!("main should lower to one entry block")
    };
    let [discarded, returned] = block.instructions() else {
        panic!("the discarded literal and returned literal should both be retained")
    };
    assert!(matches!(
        discarded.kind(),
        lace_ir::GenericLIRInstructionKind::IntegerConstant(7)
    ));
    let discarded_type = lir
        .term(discarded.result_type().term())
        .expect("the discarded value's type should be program-owned");
    assert!(matches!(
        discarded_type.kind(),
        lace_ir::GenericLIRCompileTimeTermKind::Concrete(
            lace_ir::GenericLIRConcreteValue::BuiltinType(lace_ir::GenericLIRBuiltinType::Int)
        )
    ));
    assert!(matches!(
        returned.kind(),
        lace_ir::GenericLIRInstructionKind::IntegerConstant(0)
    ));
}

#[test]
fn wildcard_binding_evaluates_a_call_once_without_publishing_an_alias() {
    let checked = lace_sema::check_module(&parse_module(
        "func observe(value: Int32) -> Int32 { return value }\n\
         func main() -> Int32 {\n\
             let _ = observe(7)\n\
             return 9\n\
         }\n",
    ))
    .expect("discarding a call result should pass semantic analysis");
    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free call fixture should lower to generic LIR");
    let observe = lir
        .functions()
        .iter()
        .find(|function| function_name(&lir, function) == Some("observe"))
        .expect("observe should lower as a callable template");
    let main = lir
        .functions()
        .iter()
        .find(|function| function_name(&lir, function) == Some("main"))
        .expect("main should lower as the entry function");
    let [block] = main.blocks() else {
        panic!("main should lower to one entry block")
    };
    let [argument, call, returned] = block.instructions() else {
        panic!("only the written argument, call, and return literal should define values")
    };
    let lace_ir::GenericLIRInstructionKind::Call {
        callable: lace_ir::GenericLIRCallableReference::Function(target),
        arguments,
    } = call.kind()
    else {
        panic!("the wildcard initializer should remain one direct call")
    };

    assert!(matches!(
        argument.kind(),
        lace_ir::GenericLIRInstructionKind::IntegerConstant(7)
    ));
    assert_eq!(target.template(), observe.id());
    assert_eq!(arguments, &[argument.result()]);
    assert!(matches!(
        returned.kind(),
        lace_ir::GenericLIRInstructionKind::IntegerConstant(9)
    ));
    let lace_ir::GenericLIRTerminatorKind::Return(returned_value) = block.terminator().kind()
    else {
        panic!("the straight-line discard fixture should end by returning")
    };
    assert_eq!(*returned_value, returned.result());
}

/// Returns the source-facing name independently of backend linkage encoding.
fn function_name<'program>(
    program: &'program lace_ir::GenericLIRProgram,
    function: &lace_ir::GenericLIRFunction,
) -> Option<&'program str> {
    program
        .declaration(function.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("discard-lowering-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}
