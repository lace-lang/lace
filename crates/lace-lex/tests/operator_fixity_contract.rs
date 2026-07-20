//! Black-box contracts for lexical operator-fixity classification.
//!
//! A symbolic spelling can denote a prefix, infix, or postfix occurrence
//! depending on the source lexemes immediately beside that particular token.
//! These tests therefore query complete-token fixity by token-stream position
//! rather than by spelling. A contextual suffix additionally uses its validated
//! UTF-8 byte offset after consumed leading angle delimiters. Both paths exercise
//! the public lexer boundary and retain the queried token's exact source span so
//! that repeated spellings cannot be conflated or arbitrary substrings invented.
//!
//! Trivia attachment is intentionally not the classifier's contract. Same-line
//! trivia is generally trailing trivia on the previous token. A line break or
//! line-breaking block comment, together with subsequent trivia, becomes
//! leading trivia on the next token or final trivia at the code-block boundary.
//! The cases below cross those attachment boundaries and require every trivia
//! lexeme to remain space-like regardless of which parser-facing token owns it.

use lace_lex::{lex_code_block, LexedCodeBlock, LexemeKind, OperatorFixity, TokenKind};
use lace_source::{BytePosition, SourceFile, SourceManager, Span};

#[test]
fn classifies_spaced_and_unspaced_infix_without_treating_one_sided_space_as_infix() {
    assert_single_operator("left + right", 5, OperatorFixity::Infix);
    assert_single_operator("left+right", 4, OperatorFixity::Infix);

    assert_single_operator("left +right", 5, OperatorFixity::Prefix);
    assert_single_operator("left+ right", 4, OperatorFixity::Postfix);
}

#[test]
fn treats_comments_and_line_breaks_as_space_like_on_their_respective_sides() {
    assert_single_operator("left/*gap*/+right", 11, OperatorFixity::Prefix);
    assert_single_operator("left+/*gap*/right", 4, OperatorFixity::Postfix);
    assert_single_operator("left+// gap\nright", 4, OperatorFixity::Postfix);
    assert_single_operator("left/*l*/+/*r*/right", 9, OperatorFixity::Infix);

    assert_single_operator("left\n+right", 5, OperatorFixity::Prefix);
    assert_single_operator("left+\nright", 4, OperatorFixity::Postfix);
    assert_single_operator("left\n+\nright", 5, OperatorFixity::Infix);

    assert_single_operator("left// gap\n+right", 11, OperatorFixity::Prefix);
}

#[test]
fn treats_source_boundaries_as_space_like() {
    assert_single_operator("-value", 0, OperatorFixity::Prefix);
    assert_single_operator("value!", 5, OperatorFixity::Postfix);
    assert_single_operator("+", 0, OperatorFixity::Infix);

    let mut source_manager = SourceManager::new();
    let source_id = source_manager.add_source("operator-fixity.lace.md", "prose\n+value!\nprose");
    let source = source_manager
        .source(source_id)
        .expect("test source should remain in the manager");
    let code_span = source
        .span(BytePosition::new(6), BytePosition::new(13))
        .expect("embedded code block should form a valid span");
    let lexed = lex_code_block(source, code_span).expect("embedded code block should lex");
    let operators = operator_tokens(&lexed);

    assert_eq!(operators.len(), 2);
    assert_eq!(token_span_offsets(operators[0].1), (6, 7));
    assert_eq!(token_span_offsets(operators[1].1), (12, 13));
    assert_eq!(
        lexed.operator_fixity(operators[0].0),
        Some(OperatorFixity::Prefix)
    );
    assert_eq!(
        lexed.operator_fixity(operators[1].0),
        Some(OperatorFixity::Postfix)
    );
}

#[test]
fn applies_delimiter_space_likeness_only_in_the_documented_direction() {
    for text in ["(+value", "[+value", "{+value"] {
        assert_single_operator(text, 1, OperatorFixity::Prefix);
    }
    for text in ["value+)", "value+]", "value+}"] {
        assert_single_operator(text, 5, OperatorFixity::Postfix);
    }

    for text in ["value+(", "value+[", "value+{"] {
        assert_single_operator(text, 5, OperatorFixity::Infix);
    }
    for text in [")+value", "]+value", "}+value"] {
        assert_single_operator(text, 1, OperatorFixity::Infix);
    }
}

#[test]
fn treats_separators_as_space_like_before_or_after_an_operator() {
    for text in [",+value", ";+value", ":+value"] {
        assert_single_operator(text, 1, OperatorFixity::Prefix);
    }
    for text in ["value+,", "value+;", "value+:"] {
        assert_single_operator(text, 5, OperatorFixity::Postfix);
    }
}

#[test]
fn classifies_each_exact_operator_token_without_conflating_repeated_spellings() {
    let lexed = lex_source("+a b+ c + d");
    let operators = operator_tokens(&lexed);

    assert_eq!(operators.len(), 3);
    assert_eq!(operators[0].1.info_id(), operators[1].1.info_id());
    assert_eq!(operators[1].1.info_id(), operators[2].1.info_id());
    assert_eq!(token_span_offsets(operators[0].1), (0, 1));
    assert_eq!(token_span_offsets(operators[1].1), (4, 5));
    assert_eq!(token_span_offsets(operators[2].1), (8, 9));
    assert_eq!(
        operators
            .iter()
            .map(|(token_index, _raw_token)| lexed.operator_fixity(*token_index))
            .collect::<Vec<_>>(),
        vec![
            Some(OperatorFixity::Prefix),
            Some(OperatorFixity::Postfix),
            Some(OperatorFixity::Infix),
        ]
    );
}

#[test]
fn classifies_surviving_operator_fragments_from_their_actual_token_edges() {
    let lexed = lex_source("T >+x");
    let operators = operator_tokens(&lexed);
    let [(token_index, raw_token)] = operators.as_slice() else {
        panic!("the closer and operator should form one maximal-munch token");
    };
    assert_eq!(lexed.lexeme_info(*raw_token).text(), ">+");
    assert_eq!(
        lexed.operator_fixity(*token_index),
        Some(OperatorFixity::Prefix),
        "leading trivia governs the complete `>+` token"
    );
    assert_eq!(
        lexed.operator_suffix_fixity_after_leading_angles(*token_index, 1),
        Some(OperatorFixity::Infix),
        "the consumed closer is a token-like left neighbor of `+`"
    );

    let lexed = lex_source("T >+ x");
    let operators = operator_tokens(&lexed);
    let [(token_index, _raw_token)] = operators.as_slice() else {
        panic!("the closer and operator should form one maximal-munch token");
    };
    assert_eq!(
        lexed.operator_suffix_fixity_after_leading_angles(*token_index, 1),
        Some(OperatorFixity::Postfix)
    );

    let lexed = lex_source("T <+x");
    let operators = operator_tokens(&lexed);
    let [(token_index, _raw_token)] = operators.as_slice() else {
        panic!("the opener and operator should form one maximal-munch token");
    };
    assert_eq!(
        lexed.operator_suffix_fixity_after_leading_angles(*token_index, 1),
        Some(OperatorFixity::Prefix),
        "an opening delimiter is space-like on the suffix's left"
    );

    let lexed = lex_source("T ++x");
    let operators = operator_tokens(&lexed);
    let [(token_index, _raw_token)] = operators.as_slice() else {
        panic!("the source should contain one unsplit operator");
    };
    assert_eq!(
        lexed.operator_suffix_fixity_after_leading_angles(*token_index, 1),
        None,
        "a non-angle prefix cannot authorize an invented suffix"
    );

    let lexed = lex_source("T +<!x");
    let operators = operator_tokens(&lexed);
    let [(token_index, raw_token)] = operators.as_slice() else {
        panic!("the source should contain one unsplit operator");
    };
    assert_eq!(lexed.lexeme_info(*raw_token).text(), "+<!");
    assert_eq!(
        lexed.operator_suffix_fixity_after_leading_angles(*token_index, 2),
        None,
        "a suffix cannot be invented after a prefix that merely ends in an angle"
    );

    let lexed = lex_source("T >=x");
    let operators = operator_tokens(&lexed);
    let [(token_index, raw_token)] = operators.as_slice() else {
        panic!("the closer and equals sign should form one maximal-munch token");
    };
    assert_eq!(lexed.lexeme_info(*raw_token).text(), ">=");
    assert_eq!(
        lexed.operator_suffix_fixity_after_leading_angles(*token_index, 1),
        None,
        "a surviving equals token is punctuation, not an operator occurrence"
    );
}

#[test]
fn declines_to_classify_non_operator_tokens_or_missing_positions() {
    let lexed = lex_source("name -> Int32 = value");

    for token_index in 0..lexed.tokens().len() {
        assert_eq!(lexed.operator_fixity(token_index), None);
    }
    assert_eq!(lexed.operator_fixity(lexed.tokens().len()), None);
}

fn assert_single_operator(text: &str, start: usize, expected_fixity: OperatorFixity) {
    let lexed = lex_source(text);
    let operators = operator_tokens(&lexed);

    assert_eq!(
        operators.len(),
        1,
        "expected one operator token in {text:?}"
    );

    let (token_index, raw_token) = operators[0];
    assert_eq!(lexed.lexeme_info(raw_token).text(), &text[start..start + 1]);
    assert_eq!(token_span_offsets(raw_token), (start, start + 1));
    assert_eq!(lexed.operator_fixity(token_index), Some(expected_fixity));
}

fn operator_tokens(lexed: &LexedCodeBlock) -> Vec<(usize, lace_lex::RawLexeme)> {
    lexed
        .tokens()
        .iter()
        .enumerate()
        .filter_map(|(token_index, token)| {
            let raw_token = token.raw_token();
            let LexemeKind::Token(TokenKind::Operator) = lexed.lexeme_info(raw_token).kind() else {
                return None;
            };

            Some((token_index, raw_token))
        })
        .collect()
}

fn token_span_offsets(raw_token: lace_lex::RawLexeme) -> (usize, usize) {
    (
        raw_token.span().start().offset(),
        raw_token.span().end().offset(),
    )
}

fn lex_source(text: &str) -> LexedCodeBlock {
    let mut source_manager = SourceManager::new();
    let source_id = source_manager.add_source("operator-fixity.lace", text);
    let source = source_manager
        .source(source_id)
        .expect("test source should remain in the manager");

    lex_code_block(source, whole_file_span(source)).expect("test source should lex")
}

fn whole_file_span(source: &SourceFile) -> Span {
    source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("whole source file should form a valid span")
}
