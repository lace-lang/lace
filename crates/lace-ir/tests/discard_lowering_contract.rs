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
        .expect("generic LIR should preserve a checked platform-Int computation");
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
