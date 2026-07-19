//! Public syntax contracts for unresolved infix-operator sequences.
//!
//! Precedence belongs to declarations and semantic resolution rather than to
//! a fixed parser table. The CST therefore preserves alternating postfix
//! operands and exact operator tokens as one flat sequence. These contracts
//! protect that representation both in ordinary expressions and at the
//! contextual angle boundary of a generic argument list.

use lace_lex::{LexemeKind, TokenKind};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax};

#[test]
fn generic_argument_preserves_one_exact_flat_infix_sequence() {
    let text = "alias Result = value<3 + 1>()\n";
    let module = parse_module(text);
    let ExpressionSyntax::Call(call) = only_alias_value(&module) else {
        panic!("the outer postfix operation should be the empty call");
    };
    let ExpressionSyntax::GenericApplication(application) = call.callee() else {
        panic!("the call should apply the specialized value");
    };
    let [ExpressionSyntax::InfixOperatorSequence(sequence)] = application.arguments() else {
        panic!("the generic argument should remain one infix sequence");
    };
    let [ExpressionSyntax::IntegerLiteral(three), ExpressionSyntax::IntegerLiteral(one)] =
        sequence.operands()
    else {
        panic!("the sequence should preserve its two literal operands");
    };
    let [plus] = sequence.operators() else {
        panic!("the sequence should preserve exactly one operator");
    };

    assert_eq!(three.token().text(), "3");
    assert_eq!(plus.kind(), &TokenKind::Operator);
    assert_eq!(plus.text(), "+");
    assert_eq!(one.token().text(), "1");

    let sequence_start = text.find("3 + 1").unwrap();
    assert_span_offsets(sequence.span(), sequence_start, sequence_start + 5);
    assert_span_offsets(three.span(), sequence_start, sequence_start + 1);
    assert_span_offsets(plus.span(), sequence_start + 2, sequence_start + 3);
    assert_span_offsets(one.span(), sequence_start + 4, sequence_start + 5);
}

#[test]
fn mixed_operator_spellings_remain_one_unassociated_sequence() {
    let text = "alias Result = 1 + 2 * 3\n";
    let module = parse_module(text);
    let ExpressionSyntax::InfixOperatorSequence(sequence) = only_alias_value(&module) else {
        panic!("the alias value should remain one unresolved infix sequence");
    };
    let [ExpressionSyntax::IntegerLiteral(one), ExpressionSyntax::IntegerLiteral(two), ExpressionSyntax::IntegerLiteral(three)] =
        sequence.operands()
    else {
        panic!("precedence must not nest either side of the flat CST sequence");
    };
    let [plus, star] = sequence.operators() else {
        panic!("the flat sequence should preserve both operators in source order");
    };

    assert_eq!(one.token().text(), "1");
    assert_eq!(two.token().text(), "2");
    assert_eq!(three.token().text(), "3");
    assert_eq!(plus.text(), "+");
    assert_eq!(star.text(), "*");
    assert_eq!(plus.kind(), &TokenKind::Operator);
    assert_eq!(star.kind(), &TokenKind::Operator);

    let sequence_start = text.find("1 + 2 * 3").unwrap();
    assert_span_offsets(sequence.span(), sequence_start, sequence_start + 9);
}

#[test]
fn nested_generic_closers_are_not_absorbed_by_infix_sequences() {
    let text = "alias Result = Outer<3 + 1, Inner<5 + 1>>()\n";
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("nested-infix-generics.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let raw_closer = lexed
        .tokens()
        .iter()
        .find(|token| lexed.lexeme_info(token.raw_token()).text() == ">>")
        .expect("maximal munch should retain one raw nested closer");
    assert!(matches!(
        lexed.lexeme_info(raw_closer.raw_token()).kind(),
        LexemeKind::Token(TokenKind::Operator)
    ));
    let raw_closer_span = raw_closer.raw_token().span();

    let chunks = lace_literate::chunk_code_block(&lexed);
    let module = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect("infix generic arguments should stop before contextual closers");
    let ExpressionSyntax::Call(call) = only_alias_value(&module) else {
        panic!("the completed outer application should remain callable");
    };
    let ExpressionSyntax::GenericApplication(outer) = call.callee() else {
        panic!("the call callee should be the outer generic application");
    };
    let [ExpressionSyntax::InfixOperatorSequence(outer_sum), ExpressionSyntax::GenericApplication(inner)] =
        outer.arguments()
    else {
        panic!("the outer arguments should preserve a sum followed by the inner application");
    };
    let [ExpressionSyntax::InfixOperatorSequence(inner_sum)] = inner.arguments() else {
        panic!("the inner argument should preserve its sum");
    };

    assert_eq!(operator_spellings(outer_sum), ["+"]);
    assert_eq!(operator_spellings(inner_sum), ["+"]);

    let inner_closer = inner.right_angle();
    let outer_closer = outer.right_angle();
    assert_eq!(inner_closer.text(), ">");
    assert_eq!(outer_closer.text(), ">");
    assert_eq!(inner_closer.token_index(), outer_closer.token_index());
    assert_eq!(inner_closer.origin().fragment_start(), 0);
    assert_eq!(inner_closer.origin().fragment_end(), 1);
    assert_eq!(outer_closer.origin().fragment_start(), 1);
    assert_eq!(outer_closer.origin().fragment_end(), 2);
    assert_eq!(inner_closer.span().start(), raw_closer_span.start());
    assert_eq!(inner_closer.span().end(), outer_closer.span().start());
    assert_eq!(outer_closer.span().end(), raw_closer_span.end());
}

fn only_alias_value(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the test module should contain one alias");
    };

    alias.value()
}

fn operator_spellings(sequence: &lace_syntax::InfixOperatorSequenceExpressionSyntax) -> Vec<&str> {
    sequence
        .operators()
        .iter()
        .map(|operator| operator.text())
        .collect()
}

fn assert_span_offsets(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("infix-syntax-contract.lace", text);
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
