//! Public syntax contracts for transparent alias declarations.
//!
//! An alias promises semantically that its value is a type, but its initializer
//! is still an ordinary Lace expression.  These tests protect that distinction
//! at the CST boundary so a narrow first evaluator cannot grow into a separate
//! type-expression grammar.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    BodylessFormTerminatorSyntax, DeclarationSyntax, ExpressionSyntax, ModuleSyntax,
};

#[test]
fn alias_initializer_uses_the_ordinary_call_expression_syntax() {
    let module = parse_module("alias Number = make_type()\n");
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias declaration");
    };

    assert_eq!(alias.alias_token().text(), "alias");
    assert_eq!(alias.name().text(), "Number");
    assert!(alias.annotation().is_none());
    assert_eq!(alias.equals().text(), "=");
    assert!(matches!(
        alias.value(),
        ExpressionSyntax::Call(call)
            if matches!(call.callee(), ExpressionSyntax::Identifier(identifier)
                if identifier.name().text() == "make_type")
                && call.arguments().is_empty()
    ));
    assert_eq!(alias.span(), module.span());
    assert!(matches!(
        alias.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));
}

#[test]
fn alias_preserves_an_expression_annotation_and_explicit_terminator() {
    let module = parse_module("alias Number: Type = Int32; alias Other = Number\n");
    let [DeclarationSyntax::Alias(number), DeclarationSyntax::Alias(other)] = module.declarations()
    else {
        panic!("the module should contain two alias declarations");
    };

    let annotation = number
        .annotation()
        .expect("the first alias should preserve its annotation");
    assert_eq!(annotation.colon().text(), ":");
    assert!(matches!(
        annotation.expression(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Type"
    ));
    assert_eq!(number.equals().text(), "=");
    assert!(matches!(
        number.value(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Int32"
    ));
    assert_eq!(
        number
            .terminator()
            .semicolon()
            .expect("the first alias should preserve its semicolon")
            .text(),
        ";"
    );

    assert_eq!(other.name().text(), "Other");
    assert!(matches!(
        other.value(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == "Number"
    ));
    assert!(matches!(
        other.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("alias-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module")
}
