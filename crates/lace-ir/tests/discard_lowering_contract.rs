//! Public lowering contract for an explicitly discarded synthesized value.
//!
//! A wildcard binding asks semantic analysis to synthesize its initializer and
//! records the decision to discard only the resulting value. LIR lowering must
//! therefore consume the checked initializer rather than reject the statement
//! or infer the expression's meaning again. Until platform `Int` has an LIR
//! representation, that path ends at the existing type-capability diagnostic.

use lace_literate::TokenRange;
use lace_sema::{HIRDeclaration, HIRExpression, HIRStatement};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn discard_lowering_reaches_the_checked_int_capability_boundary_once() {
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
    let [HIRStatement::Discard(discard), HIRStatement::Return(_)] = main.body().statements() else {
        panic!("the checked body should preserve discard intent before its return");
    };
    let HIRExpression::IntegerLiteral(initializer) = discard.initializer() else {
        panic!("the discard initializer should be a synthesized integer literal");
    };

    assert_eq!(initializer.text(), "7");
    assert_eq!(initializer.checked_type(), checked.types().int());
    assert_eq!(initializer.span().start().offset(), literal_start);
    assert_eq!(initializer.span().len(), 1);

    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("platform Int does not yet have an LIR representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("discard lowering should produce exactly one capability diagnostic");
    };

    assert_eq!(diagnostic.message(), "unsupported HIR type `Int`");
    assert_eq!(diagnostic.primary().message(), "type cannot be lowered yet");
    assert_eq!(diagnostic.primary().span().start().offset(), literal_start);
    assert_eq!(diagnostic.primary().span().len(), 1);
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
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
