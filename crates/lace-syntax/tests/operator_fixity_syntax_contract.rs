//! Public parser contracts for lexical operator fixity.
//!
//! Symbolic tokens do not carry a fixed prefix, infix, or postfix role from
//! their spelling. The lexer classifies each occurrence from the space-like or
//! token-like lexemes on either side, including comments, line breaks, source
//! boundaries, and directional delimiter rules. The expression parser admits
//! both spaced and unspaced infix occurrences into its flat unresolved CST,
//! while the currently deferred declaration-backed prefix and postfix forms
//! receive focused diagnostics instead of masquerading as infix syntax. The
//! one source primitive admitted here is the standard `-` immediately before
//! an integer literal: its CST preserves both the operator and unsigned
//! literal so semantic checking can apply a contextual signed range.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{ExpressionSyntax, ParseError, StatementSequenceSyntax, StatementSyntax};

#[test]
fn spaced_and_unspaced_occurrences_both_form_flat_infix_sequences() {
    for text in ["left + right", "left+right"] {
        let sequence = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = sequence.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::InfixOperatorSequence(expression) = statement.expression() else {
            panic!("{text:?} should form one unresolved infix sequence");
        };

        let [ExpressionSyntax::Identifier(left), ExpressionSyntax::Identifier(right)] =
            expression.operands()
        else {
            panic!("the infix sequence should retain two identifier operands");
        };
        let [operator] = expression.operators() else {
            panic!("the infix sequence should retain one exact operator token");
        };

        assert_eq!(left.name().text(), "left");
        assert_eq!(operator.text(), "+");
        assert_eq!(right.name().text(), "right");
        assert_span(expression.span(), 0, text.len());
    }
}

#[test]
fn comments_and_line_breaks_are_space_like_on_both_sides_of_an_operator() {
    for text in [
        "left/* before */+/* after */right",
        "left/* before */+\nright",
        "left// before\n+\nright",
        "left\n+// after\nright",
        "left\n+\nright",
    ] {
        let sequence = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = sequence.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::InfixOperatorSequence(expression) = statement.expression() else {
            panic!("space-like trivia on both sides should classify `+` as infix");
        };

        assert_eq!(operator_spellings(expression), ["+"]);
        assert_span(expression.span(), 0, text.len());
    }
}

#[test]
fn one_sided_whitespace_and_comments_receive_their_classified_fixity_diagnostics() {
    for (text, fixity) in [
        ("left +right", "prefix"),
        ("left/* gap */+right", "prefix"),
        ("left+ right", "postfix"),
        ("left+/* gap */right", "postfix"),
        ("left+// gap\nright", "postfix"),
    ] {
        assert_unsupported_expression_fixity(text, "+", fixity);
    }
}

#[test]
fn source_boundaries_classify_leading_and_trailing_operators() {
    assert_unsupported_expression_fixity("-value", "-", "prefix");
    assert_unsupported_expression_fixity("value!", "!", "postfix");
}

#[test]
fn minus_before_an_integer_literal_forms_a_source_faithful_prefix_expression() {
    let text = "-0x8000_0000_0000_0000";
    let sequence = parse_statement_sequence(text);
    let [StatementSyntax::Expression(statement)] = sequence.statements() else {
        panic!("the source should contain one expression statement");
    };
    let ExpressionSyntax::PrefixOperator(expression) = statement.expression() else {
        panic!("standard minus before an integer literal should form prefix syntax");
    };
    let ExpressionSyntax::IntegerLiteral(literal) = expression.operand() else {
        panic!("the prefix operand should preserve the unsigned literal token");
    };

    assert_eq!(expression.operator().text(), "-");
    assert_eq!(literal.token().text(), "0x8000_0000_0000_0000");
    assert_span(expression.span(), 0, text.len());
    assert_span(expression.operator().span(), 0, 1);
    assert_span(literal.span(), 1, text.len());
}

#[test]
fn directional_parenthesis_rules_classify_operators_facing_delimiters() {
    assert_unsupported_expression_fixity("(+value)", "+", "prefix");
    assert_unsupported_expression_fixity("(value!)", "!", "postfix");
}

#[test]
fn malformed_prefix_or_postfix_occurrence_never_enters_a_flat_infix_sequence() {
    for (text, spelling, fixity) in [
        ("left **right", "**", "prefix"),
        ("left** right", "**", "postfix"),
        ("~value + right", "~", "prefix"),
        ("-(1)", "-", "prefix"),
        ("left + value?", "?", "postfix"),
    ] {
        let error = parse_statement_sequence_result(text)
            .expect_err("a deferred prefix or postfix occurrence should be rejected");
        let diagnostic = error.diagnostic();

        assert_eq!(
            diagnostic.message(),
            format!("{fixity} operator expressions are not implemented yet")
        );
        assert_eq!(
            diagnostic.primary().message(),
            format!("this operator has {fixity} fixity")
        );
        let operator_start = text.find(spelling).unwrap();
        assert_span(
            diagnostic.primary().span(),
            operator_start,
            operator_start + spelling.len(),
        );
    }
}

#[test]
fn operator_suffix_after_a_generic_closer_keeps_fragment_fixity() {
    for (text, expected_operator) in [("Foo<T >+x", "+"), ("Foo<T >>x", ">")] {
        let sequence = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = sequence.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::InfixOperatorSequence(expression) = statement.expression() else {
            panic!("the surviving closer suffix should form an infix sequence");
        };
        let [ExpressionSyntax::GenericApplication(left), ExpressionSyntax::Identifier(right)] =
            expression.operands()
        else {
            panic!("the generic application should remain the complete left operand");
        };

        assert_eq!(left.base().span().start().offset(), 0);
        assert_eq!(right.name().text(), "x");
        assert_eq!(operator_spellings(expression), [expected_operator]);
        assert_span(expression.span(), 0, text.len());
    }

    assert_unsupported_expression_fixity("Foo<T >+ x", "+", "postfix");
    assert_unsupported_expression_fixity("Foo<+x>", "+", "prefix");
    assert_unsupported_expression_fixity("Foo<!x>", "!", "prefix");
}

fn assert_unsupported_expression_fixity(text: &str, spelling: &str, fixity: &str) {
    let error = parse_statement_sequence_result(text)
        .expect_err("the selected expression subset accepts only infix symbolic operators");
    let diagnostic = error.diagnostic();

    assert_eq!(
        diagnostic.message(),
        format!("{fixity} operator expressions are not implemented yet")
    );
    assert_eq!(
        diagnostic.primary().message(),
        format!("this operator has {fixity} fixity")
    );
    let operator_start = text.find(spelling).unwrap();
    assert_span(
        diagnostic.primary().span(),
        operator_start,
        operator_start + spelling.len(),
    );
}

fn operator_spellings(sequence: &lace_syntax::InfixOperatorSequenceExpressionSyntax) -> Vec<&str> {
    sequence
        .operators()
        .iter()
        .map(|operator| operator.text())
        .collect()
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_statement_sequence(text: &str) -> StatementSequenceSyntax {
    parse_statement_sequence_result(text).expect("the infix expression syntax should parse")
}

fn parse_statement_sequence_result(text: &str) -> Result<StatementSequenceSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("operator-fixity-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");

    lace_syntax::parse_statement_sequence(&lexed, TokenRange::new(0, lexed.tokens().len()))
}
