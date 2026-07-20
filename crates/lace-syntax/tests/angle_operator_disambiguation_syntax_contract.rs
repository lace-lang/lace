//! Public parser contracts for generic-angle and infix-operator disambiguation.
//!
//! A leading `<` can begin a generic-argument suffix, but `<`, `<<`, and `<=`
//! are also ordinary maximal-munch operator spellings. The postfix parser may
//! commit to the delimiter interpretation only when a complete generic suffix
//! leaves a continuation valid for the surrounding grammar. A conservatively
//! closed malformed shell may also commit solely to retain its focused
//! argument diagnostic. Every rejected candidate restores the exact cursor and
//! token fragment before the unresolved infix sequence is parsed. This is a
//! structural distinction; trivia around angle brackets does not choose a
//! different grammar, and a `>` embedded later in an operator such as `<+>` is
//! not a contextually splittable closer. Nested candidates and `>` occurrences
//! are explored transactionally so a greedy inner interpretation cannot steal
//! delimiters that an enclosing generic application needs.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{ExpressionSyntax, StatementSequenceSyntax, StatementSyntax};

#[test]
fn noncommittable_angle_operator_spellings_remain_whole_infix_occurrences() {
    for (text, expected_operator) in [
        ("left < right", "<"),
        ("left<right", "<"),
        ("left << right", "<<"),
        ("left<<right", "<<"),
        ("left <= right", "<="),
        ("left<=right", "<="),
        ("left <+> right", "<+>"),
        ("left<+>right", "<+>"),
    ] {
        let statements = parse_statement_sequence(text);
        let sequence = only_infix_sequence(&statements, text);
        let [ExpressionSyntax::Identifier(left), ExpressionSyntax::Identifier(right)] =
            sequence.operands()
        else {
            panic!("{text:?} should preserve its two identifier operands");
        };
        let [operator] = sequence.operators() else {
            panic!("{text:?} should preserve one whole operator occurrence");
        };

        assert_eq!(left.name().text(), "left");
        assert_eq!(operator.text(), expected_operator);
        assert_eq!(right.name().text(), "right");
        let operator_start = text.find(expected_operator).unwrap();
        assert_span(
            operator.span(),
            operator_start,
            operator_start + expected_operator.len(),
        );
        assert_eq!(operator.origin().fragment_start(), 0);
        assert_eq!(
            operator.origin().fragment_end(),
            expected_operator.len(),
            "a failed generic probe must not leak contextual token splitting"
        );
        assert_span(sequence.span(), 0, text.len());
    }
}

#[test]
fn a_balanced_angle_candidate_that_leaves_an_adjacent_operand_remains_infix() {
    for text in ["left < middle > right", "left<middle>right"] {
        let statements = parse_statement_sequence(text);
        let sequence = only_infix_sequence(&statements, text);
        let [ExpressionSyntax::Identifier(left), ExpressionSyntax::Identifier(middle), ExpressionSyntax::Identifier(right)] =
            sequence.operands()
        else {
            panic!("{text:?} should preserve its three identifier operands");
        };

        assert_eq!(left.name().text(), "left");
        assert_eq!(middle.name().text(), "middle");
        assert_eq!(right.name().text(), "right");
        assert_eq!(
            sequence
                .operators()
                .iter()
                .map(|operator| operator.text())
                .collect::<Vec<_>>(),
            ["<", ">"]
        );
        assert_span(sequence.span(), 0, text.len());
    }
}

#[test]
fn an_unclosed_application_shaped_expression_is_syntactically_infix() {
    let text = "Array<Int32";
    let statements = parse_statement_sequence(text);
    let sequence = only_infix_sequence(&statements, text);
    let [ExpressionSyntax::Identifier(array), ExpressionSyntax::Identifier(int32)] =
        sequence.operands()
    else {
        panic!("the ambiguous unclosed form should retain two identifier operands");
    };
    let [less_than] = sequence.operators() else {
        panic!("the ambiguous unclosed form should retain its exact `<` operator");
    };

    assert_eq!(array.name().text(), "Array");
    assert_eq!(less_than.text(), "<");
    assert_eq!(int32.name().text(), "Int32");
    assert_span(sequence.span(), 0, text.len());
}

#[test]
fn a_long_chain_without_any_possible_closer_remains_flat_infix_syntax() {
    const OPERAND_COUNT: usize = 96;
    let text = std::iter::repeat_n("value", OPERAND_COUNT)
        .collect::<Vec<_>>()
        .join("<");
    let statements = parse_statement_sequence(&text);
    let sequence = only_infix_sequence(&statements, &text);

    assert_eq!(sequence.operands().len(), OPERAND_COUNT);
    assert_eq!(sequence.operators().len(), OPERAND_COUNT - 1);
    assert!(sequence
        .operators()
        .iter()
        .all(|operator| operator.text() == "<"));
    assert_span(sequence.span(), 0, text.len());
}

#[test]
fn greater_than_text_inside_a_non_operator_token_cannot_enable_angle_replay() {
    const IDENTIFIER_COUNT: usize = 64;
    let text = std::iter::repeat_n("value", IDENTIFIER_COUNT)
        .chain(std::iter::once(r#"">""#))
        .collect::<Vec<_>>()
        .join("<");
    let statements = parse_statement_sequence(&text);
    let sequence = only_infix_sequence(&statements, &text);

    assert_eq!(sequence.operands().len(), IDENTIFIER_COUNT + 1);
    assert_eq!(sequence.operators().len(), IDENTIFIER_COUNT);
    assert!(matches!(
        sequence.operands().last(),
        Some(ExpressionSyntax::StringLiteral(_))
    ));
    assert!(sequence
        .operators()
        .iter()
        .all(|operator| operator.text() == "<"));
    assert_span(sequence.span(), 0, text.len());
}

#[test]
fn a_closer_in_a_later_statement_cannot_enable_angle_replay() {
    const FIRST_OPERAND_COUNT: usize = 64;
    let first = std::iter::repeat_n("value", FIRST_OPERAND_COUNT)
        .collect::<Vec<_>>()
        .join("<");
    let text = format!("{first}; left > right");
    let statements = parse_statement_sequence(&text);
    let [StatementSyntax::Expression(first_statement), StatementSyntax::Expression(second_statement)] =
        statements.statements()
    else {
        panic!("the source should retain two expression statements");
    };
    let ExpressionSyntax::InfixOperatorSequence(first_sequence) = first_statement.expression()
    else {
        panic!("the first statement should remain one flat infix sequence");
    };
    let ExpressionSyntax::InfixOperatorSequence(second_sequence) = second_statement.expression()
    else {
        panic!("the second statement should remain one flat infix sequence");
    };

    assert_eq!(first_sequence.operands().len(), FIRST_OPERAND_COUNT);
    assert_eq!(first_sequence.operators().len(), FIRST_OPERAND_COUNT - 1);
    assert!(first_sequence
        .operators()
        .iter()
        .all(|operator| operator.text() == "<"));
    let [greater_than] = second_sequence.operators() else {
        panic!("the second statement should retain one greater-than operator");
    };
    assert_eq!(greater_than.text(), ">");
}

#[test]
fn a_closer_after_an_implicit_statement_boundary_cannot_enable_angle_replay() {
    const FIRST_OPERAND_COUNT: usize = 64;
    let first = std::iter::repeat_n("value", FIRST_OPERAND_COUNT)
        .collect::<Vec<_>>()
        .join("<");
    let text = format!("{first}\nleft > right");
    let statements = parse_statement_sequence(&text);
    let [StatementSyntax::Expression(first_statement), StatementSyntax::Expression(second_statement)] =
        statements.statements()
    else {
        panic!("the line break should retain two expression statements");
    };
    let ExpressionSyntax::InfixOperatorSequence(first_sequence) = first_statement.expression()
    else {
        panic!("the first statement should remain one flat infix sequence");
    };
    let ExpressionSyntax::InfixOperatorSequence(second_sequence) = second_statement.expression()
    else {
        panic!("the second statement should remain one flat infix sequence");
    };

    assert_eq!(first_sequence.operands().len(), FIRST_OPERAND_COUNT);
    assert_eq!(first_sequence.operators().len(), FIRST_OPERAND_COUNT - 1);
    assert!(first_sequence
        .operators()
        .iter()
        .all(|operator| operator.text() == "<"));
    let [greater_than] = second_sequence.operators() else {
        panic!("the second statement should retain one greater-than operator");
    };
    assert_eq!(greater_than.text(), ">");
}

#[test]
fn a_closer_after_a_statement_scrap_cannot_enable_angle_replay() {
    const FIRST_OPERAND_COUNT: usize = 64;
    let first = std::iter::repeat_n("value", FIRST_OPERAND_COUNT)
        .collect::<Vec<_>>()
        .join("<");
    let text = format!("{first}\n<<body>>\nleft > right");
    let statements = parse_statement_sequence(&text);
    let [StatementSyntax::Expression(first_statement), StatementSyntax::ScrapReference(scrap), StatementSyntax::Expression(last_statement)] =
        statements.statements()
    else {
        panic!("the source should retain the expression, scrap, and final expression statements");
    };
    let ExpressionSyntax::InfixOperatorSequence(first_sequence) = first_statement.expression()
    else {
        panic!("the first statement should remain one flat infix sequence");
    };
    let ExpressionSyntax::InfixOperatorSequence(last_sequence) = last_statement.expression() else {
        panic!("the last statement should remain one flat infix sequence");
    };

    assert_eq!(first_sequence.operands().len(), FIRST_OPERAND_COUNT);
    assert_eq!(first_sequence.operators().len(), FIRST_OPERAND_COUNT - 1);
    assert_eq!(scrap.reference().raw_name(), "body");
    let [greater_than] = last_sequence.operators() else {
        panic!("the last statement should retain one greater-than operator");
    };
    assert_eq!(greater_than.text(), ">");
}

#[test]
fn multiline_generic_continuations_do_not_form_implicit_statement_edges() {
    for (text, expected_argument_count) in [("Foo<\nT>", 1), ("Foo<T,\nU>", 2), ("Foo<T +\nU>", 1)]
    {
        let statements = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = statements.statements() else {
            panic!("{text:?} should remain one expression statement");
        };
        let ExpressionSyntax::GenericApplication(application) = statement.expression() else {
            panic!("{text:?} should remain one generic application");
        };

        assert_identifier(application.base(), "Foo");
        assert_eq!(application.arguments().len(), expected_argument_count);
        assert_eq!(application.right_angle().text(), ">");
    }
}

#[test]
fn a_closer_after_an_unmatched_group_boundary_cannot_enable_angle_replay() {
    const ARGUMENT_OPERAND_COUNT: usize = 64;
    let argument_text = std::iter::repeat_n("value", ARGUMENT_OPERAND_COUNT)
        .collect::<Vec<_>>()
        .join("<");
    let text = format!("f({argument_text}) > right");
    let statements = parse_statement_sequence(&text);
    let sequence = only_infix_sequence(&statements, &text);
    let [ExpressionSyntax::Call(call), ExpressionSyntax::Identifier(right)] = sequence.operands()
    else {
        panic!("the source should retain a call and the right-hand operand");
    };
    let [call_argument] = call.arguments() else {
        panic!("the call argument should remain one flat infix sequence");
    };
    let ExpressionSyntax::InfixOperatorSequence(argument) = call_argument.expression() else {
        panic!("the call argument should remain one flat infix sequence");
    };

    assert_eq!(argument.operands().len(), ARGUMENT_OPERAND_COUNT);
    assert_eq!(argument.operators().len(), ARGUMENT_OPERAND_COUNT - 1);
    assert!(argument
        .operators()
        .iter()
        .all(|operator| operator.text() == "<"));
    let [greater_than] = sequence.operators() else {
        panic!("the outer expression should retain one greater-than operator");
    };
    assert_eq!(greater_than.text(), ">");
    assert_eq!(right.name().text(), "right");
}

#[test]
fn a_conservatively_closed_malformed_shell_owns_its_argument_diagnostic() {
    for text in ["Array<, Int32>", "Array<, f(value)>"] {
        let error = parse_statement_sequence_result(text)
            .expect_err("the malformed generic argument list should be rejected");
        let comma = text
            .find(',')
            .expect("the malformed source should contain a comma");

        assert_eq!(error.diagnostic().message(), "expected an expression");
        assert_span(error.diagnostic().primary().span(), comma, comma + 1);
    }
}

#[test]
fn an_enclosing_generic_application_keeps_its_only_closer() {
    for text in ["Value<left < right>", "Value<left<right>"] {
        let statements = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = statements.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::GenericApplication(application) = statement.expression() else {
            panic!("{text:?} should preserve the enclosing generic application");
        };
        let [ExpressionSyntax::InfixOperatorSequence(argument)] = application.arguments() else {
            panic!("the generic argument should preserve its infix expression");
        };
        let [operator] = argument.operators() else {
            panic!("the generic argument should contain one infix operator");
        };

        assert_identifier(application.base(), "Value");
        assert_eq!(operator.text(), "<");
        assert_eq!(application.right_angle().text(), ">");
        let argument_operator_start = text[application.left_angle().span().end().offset()..]
            .find('<')
            .expect("the generic argument should contain its own `<`")
            + application.left_angle().span().end().offset();
        assert_span(
            operator.span(),
            argument_operator_start,
            argument_operator_start + 1,
        );
        assert!(argument.span().end() <= application.right_angle().span().start());
        assert_span(application.span(), 0, text.len());
    }
}

#[test]
fn an_inner_infix_probe_cannot_borrow_a_closer_across_parentheses() {
    for text in ["Foo<(left < right)>", "Foo<f(left < right)>"] {
        let statements = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = statements.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::GenericApplication(application) = statement.expression() else {
            panic!("{text:?} should preserve the enclosing generic application");
        };
        let [argument] = application.arguments() else {
            panic!("the generic application should retain one argument");
        };
        let nested = match argument {
            ExpressionSyntax::Parenthesized(parenthesized) => parenthesized.expression(),
            ExpressionSyntax::Call(call) => {
                assert_identifier(call.callee(), "f");
                let [argument] = call.arguments() else {
                    panic!("the nested call should retain one argument");
                };
                argument.expression()
            }
            _ => panic!("the generic argument should retain its grouping construct"),
        };
        let ExpressionSyntax::InfixOperatorSequence(sequence) = nested else {
            panic!("the grouping construct should retain its inner infix sequence");
        };
        let [operator] = sequence.operators() else {
            panic!("the inner infix sequence should retain one operator");
        };

        assert_identifier(application.base(), "Foo");
        assert_eq!(operator.text(), "<");
        assert_eq!(application.right_angle().text(), ">");
        assert!(sequence.span().end() < application.right_angle().span().start());
        assert_span(application.span(), 0, text.len());
    }
}

#[test]
fn an_inner_candidate_cannot_borrow_ancestor_list_closers() {
    for text in [
        "Foo<left < right, Other>",
        "Outer<Foo<left < right, Other>>",
    ] {
        let statements = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = statements.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::GenericApplication(outermost) = statement.expression() else {
            panic!("the expression should preserve its outer generic application");
        };
        let application = if text.starts_with("Outer") {
            let [ExpressionSyntax::GenericApplication(inner)] = outermost.arguments() else {
                panic!(
                    "Outer should retain Foo's complete generic application: {:?}",
                    outermost.arguments()
                );
            };
            inner.as_ref()
        } else {
            outermost.as_ref()
        };
        let [ExpressionSyntax::InfixOperatorSequence(first), second] = application.arguments()
        else {
            panic!("Foo should retain two independent arguments");
        };
        let [operator] = first.operators() else {
            panic!("the first argument should retain one infix operator");
        };

        assert_identifier(application.base(), "Foo");
        assert_eq!(operator.text(), "<");
        assert_identifier(second, "Other");
        assert_eq!(application.comma_tokens().len(), 1);
        assert_eq!(application.right_angle().text(), ">");
        assert_span(outermost.span(), 0, text.len());
    }
}

#[test]
fn an_outer_list_may_continue_after_an_inner_ancestor_closes() {
    let text = "Outer<Middle<Inner<T>>, V>";
    let statements = parse_statement_sequence(text);
    let [StatementSyntax::Expression(statement)] = statements.statements() else {
        panic!("the source should contain one expression statement");
    };
    let ExpressionSyntax::GenericApplication(outer) = statement.expression() else {
        panic!("the expression should preserve the Outer application");
    };
    let [ExpressionSyntax::GenericApplication(middle), v] = outer.arguments() else {
        panic!("Outer should retain its Middle application and V arguments");
    };
    let [ExpressionSyntax::GenericApplication(inner)] = middle.arguments() else {
        panic!("Middle should retain its Inner application argument");
    };
    let [t] = inner.arguments() else {
        panic!("Inner should retain its T argument");
    };

    assert_identifier(outer.base(), "Outer");
    assert_identifier(middle.base(), "Middle");
    assert_identifier(inner.base(), "Inner");
    assert_identifier(t, "T");
    assert_identifier(v, "V");
    assert_eq!(outer.comma_tokens().len(), 1);
    assert_span(outer.span(), 0, text.len());
}

#[test]
fn a_greater_than_operator_may_continue_an_outer_generic_argument() {
    let text = "Outer<Middle<Inner<T>> > right>";
    let statements = parse_statement_sequence(text);
    let [StatementSyntax::Expression(statement)] = statements.statements() else {
        panic!("the source should contain one expression statement");
    };
    let ExpressionSyntax::GenericApplication(outer) = statement.expression() else {
        panic!("the expression should preserve the Outer application");
    };
    let [ExpressionSyntax::InfixOperatorSequence(argument)] = outer.arguments() else {
        panic!("Outer should retain one greater-than argument expression");
    };
    let [ExpressionSyntax::GenericApplication(middle), right] = argument.operands() else {
        panic!("the argument should retain Middle and right as operands");
    };
    let [operator] = argument.operators() else {
        panic!("the argument should retain one greater-than operator");
    };
    let [ExpressionSyntax::GenericApplication(inner)] = middle.arguments() else {
        panic!("Middle should retain its Inner application argument");
    };

    assert_identifier(outer.base(), "Outer");
    assert_identifier(middle.base(), "Middle");
    assert_identifier(inner.base(), "Inner");
    assert_identifier(right, "right");
    assert_eq!(operator.text(), ">");
    assert!(operator.span().start() > middle.right_angle().span().end());
    assert!(operator.span().end() < outer.right_angle().span().start());
    assert_span(outer.span(), 0, text.len());
}

#[test]
fn a_nested_candidate_cannot_consume_closers_needed_before_an_outer_infix() {
    let text = "Outer<Foo<left < right>> + Other";
    let statements = parse_statement_sequence(text);
    let sequence = only_infix_sequence(&statements, text);
    let [ExpressionSyntax::GenericApplication(outer), other] = sequence.operands() else {
        panic!("the outer sequence should retain Outer and Other as operands");
    };
    let [ExpressionSyntax::GenericApplication(foo)] = outer.arguments() else {
        panic!("Outer should retain Foo's complete application");
    };
    let [ExpressionSyntax::InfixOperatorSequence(foo_argument)] = foo.arguments() else {
        panic!("Foo should retain the less-than argument expression");
    };
    let [inner_operator] = foo_argument.operators() else {
        panic!("Foo's argument should retain one less-than operator");
    };
    let [outer_operator] = sequence.operators() else {
        panic!("the outer expression should retain one plus operator");
    };

    assert_identifier(outer.base(), "Outer");
    assert_identifier(foo.base(), "Foo");
    assert_identifier(other, "Other");
    assert_eq!(inner_operator.text(), "<");
    assert_eq!(outer_operator.text(), "+");
    assert_span(sequence.span(), 0, text.len());
}

#[test]
fn incomplete_angle_suffix_after_a_generic_application_returns_to_infix_parsing() {
    for (text, expected_operator) in [
        ("Foo<Arg> < right", "<"),
        ("Foo<Arg><right", "<"),
        ("Foo<Arg> << right", "<<"),
        ("Foo<Arg><<right", "<<"),
        ("Foo<Arg> <= right", "<="),
        ("Foo<Arg><=right", "<="),
    ] {
        let statements = parse_statement_sequence(text);
        let sequence = only_infix_sequence(&statements, text);
        let [ExpressionSyntax::GenericApplication(left), ExpressionSyntax::Identifier(right)] =
            sequence.operands()
        else {
            panic!("{text:?} should keep the completed application as the left operand");
        };
        let [operator] = sequence.operators() else {
            panic!("{text:?} should preserve one whole operator occurrence");
        };

        assert_identifier(left.base(), "Foo");
        let [argument] = left.arguments() else {
            panic!("the completed application should retain its one argument");
        };
        assert_identifier(argument, "Arg");
        assert_eq!(operator.text(), expected_operator);
        assert_eq!(right.name().text(), "right");

        let operator_start = text.rfind(expected_operator).unwrap();
        assert_span(
            operator.span(),
            operator_start,
            operator_start + expected_operator.len(),
        );
        if !text.as_bytes()[operator_start - 1].is_ascii_whitespace() {
            assert_eq!(left.right_angle().span().end(), operator.span().start());
        }
        assert_span(sequence.span(), 0, text.len());
    }
}

#[test]
fn complete_angle_suffixes_remain_generic_applications_regardless_of_trivia() {
    for text in ["Foo<Arg>", "Foo < Arg >"] {
        let sequence = parse_statement_sequence(text);
        let [StatementSyntax::Expression(statement)] = sequence.statements() else {
            panic!("the source should contain one expression statement");
        };
        let ExpressionSyntax::GenericApplication(application) = statement.expression() else {
            panic!("{text:?} should remain a generic application");
        };

        assert_identifier(application.base(), "Foo");
        let [argument] = application.arguments() else {
            panic!("the application should retain its one argument");
        };
        assert_identifier(argument, "Arg");
        assert_eq!(application.left_angle().text(), "<");
        assert_eq!(application.right_angle().text(), ">");
        assert_span(application.span(), 0, text.len());
    }
}

fn only_infix_sequence<'a>(
    sequence: &'a StatementSequenceSyntax,
    text: &str,
) -> &'a lace_syntax::InfixOperatorSequenceExpressionSyntax {
    let [StatementSyntax::Expression(statement)] = sequence.statements() else {
        panic!("the source should contain one expression statement");
    };
    let ExpressionSyntax::InfixOperatorSequence(expression) = statement.expression() else {
        panic!("{text:?} should form one unresolved infix sequence");
    };

    expression
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };

    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_statement_sequence(text: &str) -> StatementSequenceSyntax {
    parse_statement_sequence_result(text).expect("the expression syntax should parse")
}

fn parse_statement_sequence_result(
    text: &str,
) -> Result<StatementSequenceSyntax, lace_syntax::ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("angle-operator-disambiguation-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");

    lace_syntax::parse_statement_sequence(&lexed, TokenRange::new(0, lexed.tokens().len()))
}
