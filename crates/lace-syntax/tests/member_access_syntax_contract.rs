//! Public CST contracts for member-access token classes and chained spans.
//!
//! Member spelling remains contextual syntax. Identifier-shaped keywords such
//! as `in` and `this` are therefore preserved as ordinary named members, while
//! integer tokens remain distinguishable for the separate tuple-element rule.
//! Postfix parsing associates a chain from left to right and gives every edge
//! a complete base-through-member span.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax, StatementSyntax};

#[test]
fn keyword_shaped_and_positional_members_keep_their_token_classes() {
    let module = parse_module(
        "func inspect(value: Int32) {\n\
             value.in\n\
             value.this\n\
             value.0\n\
         }\n",
    );
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function");
    };
    let [in_statement, this_statement, zero_statement] = function.body().statements() else {
        panic!("the function should contain all three member expressions");
    };

    for (statement, kind, spelling) in [
        (in_statement, TokenKind::Identifier, "in"),
        (this_statement, TokenKind::Identifier, "this"),
        (zero_statement, TokenKind::IntegerLiteral, "0"),
    ] {
        let StatementSyntax::Expression(statement) = statement else {
            panic!("each body item should remain an expression statement");
        };
        let ExpressionSyntax::MemberAccess(access) = statement.expression() else {
            panic!("`value.{spelling}` should remain member-access syntax");
        };
        assert_eq!(access.member().kind(), &kind);
        assert_eq!(access.member().text(), spelling);
        assert_eq!(
            access.member_is_positional(),
            kind == TokenKind::IntegerLiteral
        );
    }
}

#[test]
fn a_member_chain_associates_left_to_right_with_complete_edge_spans() {
    let source = "func inspect(value: Int32) { return value.inner.in }\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function");
    };
    let [StatementSyntax::Return(returned)] = function.body().statements() else {
        panic!("the function should contain one return");
    };
    let ExpressionSyntax::MemberAccess(outer) = returned.expression().expect("return has a value")
    else {
        panic!("the outer `.in` should be the final postfix edge");
    };
    let ExpressionSyntax::MemberAccess(inner) = outer.base() else {
        panic!("the inner `.inner` should be selected first");
    };

    assert_span_text(inner.span(), source, "value.inner");
    assert_span_text(outer.span(), source, "value.inner.in");
    assert_eq!(inner.member().text(), "inner");
    assert_eq!(outer.member().text(), "in");
}

fn assert_span_text(span: lace_source::Span, source: &str, expected: &str) {
    assert_eq!(
        &source[span.start().offset()..span.end().offset()],
        expected
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("member-access-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
