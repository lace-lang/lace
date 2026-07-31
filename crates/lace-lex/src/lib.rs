#![allow(
    clippy::upper_case_acronyms,
    reason = "ID is the repository-wide spelling for identifier handles."
)]

//! Source-backed lexical structure for Lace code blocks.
//!
//! This crate preserves raw lexemes, shared token/trivia information, and exact
//! source spans while separating malformed user constructs from violations of
//! the lexer's span contract. Source-backed failures can therefore carry
//! ordinary structured diagnostics, while structural failures remain internal
//! at the driver boundary.
//!
//! It also classifies the fixity of an exact symbolic-operator occurrence from
//! its immediate raw-lexeme neighbors. Parser-facing trivia attachment is not
//! authoritative for that query. When contextual generic parsing consumes
//! leading angle-delimiter fragments from a maximal-munch operator token, the
//! parser supplies the validated suffix boundary so the lexer can classify the
//! surviving occurrence from its actual left and right edges.

use std::error::Error;
use std::fmt;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::{BytePosition, SourceFile, SourceID, Span};

/// Raw lexemes and their shared information for one Lace code block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexedCodeBlock {
    source_id: SourceID,
    span: Span,
    lexeme_pool: LexemePool,
    raw_lexemes: Vec<RawLexeme>,
    tokens: Vec<Token>,
    final_trivia: Vec<RawLexeme>,
}

impl LexedCodeBlock {
    /// Returns the source file that owns this code block.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the source span that was lexed.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the pool that owns lexeme information.
    pub fn lexeme_pool(&self) -> &LexemePool {
        &self.lexeme_pool
    }

    /// Returns the flat raw lexeme stream.
    pub fn raw_lexemes(&self) -> &[RawLexeme] {
        &self.raw_lexemes
    }

    /// Returns parser-ready tokens with attached trivia.
    pub fn tokens(&self) -> &[Token] {
        &self.tokens
    }

    /// Returns leading-style trivia left over after the final token.
    ///
    /// Same-line trivia after the final token remains trailing trivia on that
    /// token. This accessor returns trivia that follows a line break or, for a
    /// trivia-only input, all trivia in the code block.
    pub fn final_trivia(&self) -> &[RawLexeme] {
        &self.final_trivia
    }

    /// Returns information for a raw lexeme in this code block.
    pub fn lexeme_info(&self, lexeme: RawLexeme) -> &LexemeInfo {
        self.lexeme_pool
            .info(lexeme.info_id())
            .expect("raw lexeme should refer to this code block's pool")
    }

    /// Returns the lexical fixity of the exact token occurrence at `token_index`.
    ///
    /// Fixity belongs to an occurrence rather than to an operator spelling:
    /// the same pooled `+` information can be prefix, infix, and postfix at
    /// different source positions. The query therefore accepts the parser's
    /// token-stream index and returns `None` for an out-of-range position or a
    /// token that is not a symbolic operator.
    ///
    /// Classification examines the immediate raw lexemes so that all trivia is
    /// space-like regardless of how [`Token`] attaches it for presentation.
    /// The beginning and end of this code block are also space-like.
    pub fn operator_fixity(&self, token_index: usize) -> Option<OperatorFixity> {
        let token = self.tokens.get(token_index)?;
        let info = self.lexeme_info(token.raw_token());
        if info.kind() != &LexemeKind::Token(TokenKind::Operator) {
            return None;
        }

        let left_is_space_like = token
            .raw_lexeme_index
            .checked_sub(1)
            .and_then(|index| self.raw_lexemes.get(index))
            .is_none_or(|lexeme| self.lexeme_is_space_like_on_operator_left(*lexeme));
        let right_is_space_like = self
            .raw_lexemes
            .get(token.raw_lexeme_index + 1)
            .is_none_or(|lexeme| self.lexeme_is_space_like_on_operator_right(*lexeme));

        Some(classify_operator_sides(
            left_is_space_like,
            right_is_space_like,
        ))
    }

    /// Returns fixity for a suffix left after consuming leading angles.
    ///
    /// Contextual generic syntax can consume one or more leading `<` or `>`
    /// delimiters from a maximal-munch operator token and leave the nonempty
    /// suffix as an operator occurrence. `suffix_start` is its UTF-8 byte offset
    /// within that token. Every byte before the suffix must be a consumed angle;
    /// the immediately preceding angle controls the suffix's left side. `<`
    /// makes that side space-like, while `>` is token-like, in accordance with
    /// the directional delimiter rules. The right side uses the raw lexeme
    /// following the complete lexical token.
    ///
    /// Returns `None` for any other token or byte range, including a surviving
    /// `=` that contextual splitting classifies as punctuation. In particular,
    /// this is not a facility for inventing arbitrary operator substrings.
    pub fn operator_suffix_fixity_after_leading_angles(
        &self,
        token_index: usize,
        suffix_start: usize,
    ) -> Option<OperatorFixity> {
        let token = self.tokens.get(token_index)?;
        let info = self.lexeme_info(token.raw_token());
        if info.kind() != &LexemeKind::Token(TokenKind::Operator)
            || suffix_start == 0
            || suffix_start >= info.len()
            || !info.text().is_char_boundary(suffix_start)
        {
            return None;
        }
        let consumed_prefix = &info.text().as_bytes()[..suffix_start];
        if !consumed_prefix
            .iter()
            .all(|byte| matches!(byte, b'<' | b'>'))
        {
            return None;
        }
        if &info.text()[suffix_start..] == "=" {
            // Contextual angle splitting reclassifies this one surviving
            // punctuation spelling exactly as the parser does. It is not an
            // operator occurrence and therefore has no operator fixity.
            return None;
        }
        let consumed_angle = consumed_prefix[suffix_start - 1];

        let left_is_space_like = consumed_angle == b'<';
        let right_is_space_like = self
            .raw_lexemes
            .get(token.raw_lexeme_index + 1)
            .is_none_or(|lexeme| self.lexeme_is_space_like_on_operator_right(*lexeme));

        Some(classify_operator_sides(
            left_is_space_like,
            right_is_space_like,
        ))
    }

    /// Reports whether a raw lexeme makes the following operator's left side
    /// space-like.
    fn lexeme_is_space_like_on_operator_left(&self, lexeme: RawLexeme) -> bool {
        matches!(
            self.lexeme_info(lexeme).kind(),
            LexemeKind::Trivia(_)
                | LexemeKind::Token(
                    TokenKind::LeftParenthesis
                        | TokenKind::LeftBrace
                        | TokenKind::LeftBracket
                        | TokenKind::Comma
                        | TokenKind::Semicolon
                        | TokenKind::Colon
                )
        )
    }

    /// Reports whether a raw lexeme makes the preceding operator's right side
    /// space-like.
    fn lexeme_is_space_like_on_operator_right(&self, lexeme: RawLexeme) -> bool {
        matches!(
            self.lexeme_info(lexeme).kind(),
            LexemeKind::Trivia(_)
                | LexemeKind::Token(
                    TokenKind::RightParenthesis
                        | TokenKind::RightBrace
                        | TokenKind::RightBracket
                        | TokenKind::Comma
                        | TokenKind::Semicolon
                        | TokenKind::Colon
                )
        )
    }
}

/// Maps the two lexical side classifications to Lace's three fixities.
fn classify_operator_sides(left_is_space_like: bool, right_is_space_like: bool) -> OperatorFixity {
    match (left_is_space_like, right_is_space_like) {
        (true, false) => OperatorFixity::Prefix,
        (false, true) => OperatorFixity::Postfix,
        (true, true) | (false, false) => OperatorFixity::Infix,
    }
}

/// A parser-facing token with nearby trivia attached.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Token {
    /// Position of `raw_token` in its code block's flat raw-lexeme stream.
    ///
    /// Retaining this private bridge lets occurrence-sensitive queries inspect
    /// exact neighboring lexemes without repeatedly searching the stream.
    raw_lexeme_index: usize,
    leading_trivia: Vec<RawLexeme>,
    raw_token: RawLexeme,
    trailing_trivia: Vec<RawLexeme>,
}

impl Token {
    /// Returns trivia that logically precedes this token.
    ///
    /// This includes trivia at the start of the code block and trivia after a
    /// previous line break or line-breaking block comment.
    pub fn leading_trivia(&self) -> &[RawLexeme] {
        &self.leading_trivia
    }

    /// Returns the raw token lexeme.
    pub fn raw_token(&self) -> RawLexeme {
        self.raw_token
    }

    /// Returns same-line trivia that follows this token.
    pub fn trailing_trivia(&self) -> &[RawLexeme] {
        &self.trailing_trivia
    }
}

/// Owns the information shared by raw lexemes and future tokens.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LexemePool {
    infos: Vec<LexemeInfo>,
}

impl LexemePool {
    /// Creates an empty lexeme pool.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns lexeme information for a pool handle.
    pub fn info(&self, info_id: LexemeInfoID) -> Option<&LexemeInfo> {
        self.infos.get(info_id.index())
    }

    fn add(&mut self, info: LexemeInfo) -> LexemeInfoID {
        if let Some((index, _existing)) = self
            .infos
            .iter()
            .enumerate()
            .find(|(_index, existing)| *existing == &info)
        {
            return LexemeInfoID(index);
        }

        let info_id = LexemeInfoID(self.infos.len());

        self.infos.push(info);

        info_id
    }
}

/// Stable handle to lexeme information in a `LexemePool`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LexemeInfoID(usize);

impl LexemeInfoID {
    /// Returns the zero-based storage index for this lexeme information handle.
    pub fn index(self) -> usize {
        self.0
    }
}

/// A raw lexeme occurrence with a source span.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RawLexeme {
    info_id: LexemeInfoID,
    span: Span,
}

impl RawLexeme {
    /// Returns the pool handle for this lexeme's information.
    pub fn info_id(self) -> LexemeInfoID {
        self.info_id
    }

    /// Returns the source span covered by this lexeme occurrence.
    pub fn span(self) -> Span {
        self.span
    }
}

/// Source-independent information for a raw lexeme.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexemeInfo {
    kind: LexemeKind,
    text: String,
}

impl LexemeInfo {
    /// Returns the lexical classification.
    pub fn kind(&self) -> &LexemeKind {
        &self.kind
    }

    /// Returns the exact source text covered by this lexeme.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the byte length of this lexeme's source text.
    pub fn len(&self) -> usize {
        self.text.len()
    }

    /// Returns whether this lexeme covers no source bytes.
    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }
}

/// The top-level raw lexeme category.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LexemeKind {
    /// A syntax-significant token.
    Token(TokenKind),
    /// Source trivia retained for formatting, diagnostics, and later attachment.
    Trivia(TriviaKind),
}

/// Token kinds produced by the raw code-block lexer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenKind {
    /// A name. Contextual keywords are intentionally lexed as identifiers.
    Identifier,
    /// The reserved placeholder spelling `_`.
    Wildcard,
    /// An integer literal spelling.
    IntegerLiteral,
    /// A double-quoted string literal spelling.
    StringLiteral,
    /// `(`
    LeftParenthesis,
    /// `)`
    RightParenthesis,
    /// `{`
    LeftBrace,
    /// `}`
    RightBrace,
    /// `[`
    LeftBracket,
    /// `]`
    RightBracket,
    /// `,`
    Comma,
    /// `:`
    Colon,
    /// `;`
    Semicolon,
    /// `.`
    Dot,
    /// `->`
    Arrow,
    /// `=`
    Equals,
    /// `@`
    AtSign,
    /// An operator spelling that is not one of the punctuation special cases.
    Operator,
    /// A literate scrap reference such as `<<name>>`.
    ScrapReference,
    /// A literate scrap definition introduction using `=` or `+=`.
    ScrapDefinition { append: bool },
    /// A source character that the current lexer does not classify.
    Invalid,
}

/// Lexical fixity of one exact symbolic operator occurrence.
///
/// Both spaced and unspaced infix occurrences use [`Self::Infix`]. Whitespace
/// only determines the classification; it does not create distinct semantic
/// fixities or declaration keys.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OperatorFixity {
    /// Space-like on the left and token-like on the right.
    Prefix,
    /// Space-like on both sides or token-like on both sides.
    Infix,
    /// Token-like on the left and space-like on the right.
    Postfix,
}

/// Trivia kinds produced by the raw code-block lexer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TriviaKind {
    /// Spaces and horizontal tabs.
    HorizontalWhitespace,
    /// A line break, including CRLF as one lexeme.
    LineBreak,
    /// A `//` comment, excluding the terminating line break.
    LineComment,
    /// A possibly nested `/* ... */` comment.
    BlockComment,
}

/// Error returned when source text cannot be lexed as a complete code block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LexError {
    /// The span belongs to a different source file than the one supplied.
    SpanSourceMismatch {
        source_id: SourceID,
        span_source_id: SourceID,
    },
    /// The requested span extends past the end of the source text.
    SpanOutOfBounds {
        source_id: SourceID,
        end: BytePosition,
        source_end: BytePosition,
    },
    /// The requested span does not begin and end on UTF-8 character boundaries.
    SpanNotCharBoundary { span: Span },
    /// A string literal reached a line break or end of input before closing.
    UnterminatedStringLiteral { span: Span },
    /// The reserved `"""` delimiter selected an unsupported multiline literal.
    UnsupportedMultilineStringLiteral { span: Span },
    /// The reserved `\(` opener selected unsupported String interpolation.
    UnsupportedStringInterpolation { span: Span },
    /// A nested block comment reached end of input before closing.
    UnterminatedBlockComment { span: Span },
}

impl LexError {
    /// Builds the structured diagnostic for a source-backed lexer error.
    ///
    /// Span-validation variants represent broken compiler-owned call contracts,
    /// so they return `None` and remain internal failures. Rejected source
    /// constructs retain their exact lexer span regardless of whether the
    /// source is user-authored or compiler-owned; the driver classifies that
    /// provenance before a client renders the diagnostic.
    pub fn diagnostic(&self) -> Option<Diagnostic> {
        match self {
            LexError::UnterminatedStringLiteral { span } => Some(
                Diagnostic::new(
                    Severity::Error,
                    "unterminated string literal",
                    Label::new(*span, "this string literal is not closed"),
                )
                .with_note("add a closing quote before the line break or end of input"),
            ),
            LexError::UnsupportedMultilineStringLiteral { span } => Some(Diagnostic::new(
                Severity::Error,
                "multiline string literals are not implemented yet",
                Label::new(
                    *span,
                    "use a plain single-line string literal in this compiler subset",
                ),
            )),
            LexError::UnsupportedStringInterpolation { span } => Some(Diagnostic::new(
                Severity::Error,
                "string interpolation is not implemented",
                Label::new(
                    *span,
                    "this reserved interpolation opener is not supported yet",
                ),
            )),
            LexError::UnterminatedBlockComment { span } => Some(
                Diagnostic::new(
                    Severity::Error,
                    "unterminated block comment",
                    Label::new(*span, "this block comment is not closed"),
                )
                .with_note("add a closing `*/` before the end of input"),
            ),
            LexError::SpanSourceMismatch { .. }
            | LexError::SpanOutOfBounds { .. }
            | LexError::SpanNotCharBoundary { .. } => None,
        }
    }
}

impl fmt::Display for LexError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LexError::SpanSourceMismatch {
                source_id,
                span_source_id,
            } => write!(
                formatter,
                "cannot lex span from source ID {} with source ID {}",
                span_source_id.index(),
                source_id.index()
            ),
            LexError::SpanOutOfBounds {
                source_id,
                end,
                source_end,
            } => write!(
                formatter,
                "lex span end byte {} is past end byte {} for source ID {}",
                end.offset(),
                source_end.offset(),
                source_id.index()
            ),
            LexError::SpanNotCharBoundary { span } => write!(
                formatter,
                "lex span {}..{} does not fall on UTF-8 character boundaries",
                span.start().offset(),
                span.end().offset()
            ),
            LexError::UnterminatedStringLiteral { span } => write!(
                formatter,
                "unterminated string literal at byte {}",
                span.start().offset()
            ),
            LexError::UnsupportedMultilineStringLiteral { span } => write!(
                formatter,
                "unsupported multiline string literal at byte {}",
                span.start().offset()
            ),
            LexError::UnsupportedStringInterpolation { span } => write!(
                formatter,
                "unsupported string interpolation at byte {}",
                span.start().offset()
            ),
            LexError::UnterminatedBlockComment { span } => write!(
                formatter,
                "unterminated block comment at byte {}",
                span.start().offset()
            ),
        }
    }
}

impl Error for LexError {}

/// Lexes one source-backed Lace code block into raw lexemes.
pub fn lex_code_block(source: &SourceFile, code_span: Span) -> Result<LexedCodeBlock, LexError> {
    validate_code_span(source, code_span)?;

    let lexer = Lexer::new(source, code_span);
    lexer.lex_all()
}

fn validate_code_span(source: &SourceFile, code_span: Span) -> Result<(), LexError> {
    if code_span.source_id() != source.id() {
        return Err(LexError::SpanSourceMismatch {
            source_id: source.id(),
            span_source_id: code_span.source_id(),
        });
    }

    let source_end = source.text().end_position();
    if code_span.end() > source_end {
        return Err(LexError::SpanOutOfBounds {
            source_id: source.id(),
            end: code_span.end(),
            source_end,
        });
    }

    let source_text = source.text().as_str();
    if !source_text.is_char_boundary(code_span.start().offset())
        || !source_text.is_char_boundary(code_span.end().offset())
    {
        return Err(LexError::SpanNotCharBoundary { span: code_span });
    }

    Ok(())
}

#[derive(Debug)]
struct Lexer<'source> {
    source: &'source SourceFile,
    code_span: Span,
    text: &'source str,
    base_offset: usize,
    cursor: usize,
    lexeme_pool: LexemePool,
    raw_lexemes: Vec<RawLexeme>,
}

impl<'source> Lexer<'source> {
    fn new(source: &'source SourceFile, code_span: Span) -> Self {
        let base_offset = code_span.start().offset();
        let text = &source.text().as_str()[base_offset..code_span.end().offset()];

        Self {
            source,
            code_span,
            text,
            base_offset,
            cursor: 0,
            lexeme_pool: LexemePool::new(),
            raw_lexemes: Vec::new(),
        }
    }

    fn lex_all(mut self) -> Result<LexedCodeBlock, LexError> {
        while !self.is_at_end() {
            self.lex_one()?;
        }

        let attached_tokens = attach_trivia(&self.lexeme_pool, &self.raw_lexemes);

        Ok(LexedCodeBlock {
            source_id: self.source.id(),
            span: self.code_span,
            tokens: attached_tokens.tokens,
            final_trivia: attached_tokens.final_trivia,
            lexeme_pool: self.lexeme_pool,
            raw_lexemes: self.raw_lexemes,
        })
    }

    fn lex_one(&mut self) -> Result<(), LexError> {
        if self.try_lex_line_break() {
            return Ok(());
        }
        if self.try_lex_horizontal_whitespace() {
            return Ok(());
        }
        if self.try_lex_line_comment() {
            return Ok(());
        }
        if self.try_lex_block_comment()? {
            return Ok(());
        }
        if self.try_lex_scrap() {
            return Ok(());
        }
        if self.try_lex_punctuation() {
            return Ok(());
        }

        let Some(character) = self.peek_char() else {
            return Ok(());
        };

        if is_identifier_start(character) {
            self.lex_identifier_or_wildcard();
            return Ok(());
        }
        if character.is_ascii_digit() {
            self.lex_integer_literal();
            return Ok(());
        }
        if character == '"' {
            self.lex_string_literal()?;
            return Ok(());
        }
        if is_operator_start(character) {
            self.lex_operator();
            return Ok(());
        }

        let start = self.cursor;
        self.advance_char();
        self.push_lexeme(start, TokenKind::Invalid.into());

        Ok(())
    }

    fn try_lex_line_break(&mut self) -> bool {
        let start = self.cursor;

        if self.remaining_text().starts_with("\r\n") {
            self.cursor += 2;
            self.push_lexeme(start, TriviaKind::LineBreak.into());
            return true;
        }

        if self.remaining_text().starts_with('\n') || self.remaining_text().starts_with('\r') {
            self.advance_char();
            self.push_lexeme(start, TriviaKind::LineBreak.into());
            return true;
        }

        false
    }

    fn try_lex_horizontal_whitespace(&mut self) -> bool {
        let start = self.cursor;

        while matches!(self.peek_char(), Some(' ' | '\t')) {
            self.advance_char();
        }

        if self.cursor == start {
            return false;
        }

        self.push_lexeme(start, TriviaKind::HorizontalWhitespace.into());

        true
    }

    fn try_lex_line_comment(&mut self) -> bool {
        if !self.remaining_text().starts_with("//") {
            return false;
        }

        let start = self.cursor;
        self.cursor += 2;

        while let Some(character) = self.peek_char() {
            if is_line_break_start(character) {
                break;
            }

            self.advance_char();
        }

        self.push_lexeme(start, TriviaKind::LineComment.into());

        true
    }

    fn try_lex_block_comment(&mut self) -> Result<bool, LexError> {
        if !self.remaining_text().starts_with("/*") {
            return Ok(false);
        }

        let start = self.cursor;
        self.cursor += 2;
        let mut nesting_depth = 1usize;

        while !self.is_at_end() {
            if self.remaining_text().starts_with("/*") {
                self.cursor += 2;
                nesting_depth += 1;
                continue;
            }

            if self.remaining_text().starts_with("*/") {
                self.cursor += 2;
                nesting_depth -= 1;

                if nesting_depth == 0 {
                    self.push_lexeme(start, TriviaKind::BlockComment.into());
                    return Ok(true);
                }

                continue;
            }

            self.advance_char();
        }

        Err(LexError::UnterminatedBlockComment {
            span: self.span_for_relative_range(start, self.cursor),
        })
    }

    fn try_lex_scrap(&mut self) -> bool {
        if !self.remaining_text().starts_with("<<") || !self.scrap_opener_is_allowed() {
            return false;
        }

        let start = self.cursor;
        let mut scan_cursor = self.cursor + 2;
        let Some(first_name_character) = self.char_at(scan_cursor) else {
            return false;
        };

        if !first_name_character.is_alphabetic() {
            return false;
        }

        scan_cursor += first_name_character.len_utf8();

        while scan_cursor < self.text.len() {
            let remaining = &self.text[scan_cursor..];

            if remaining.starts_with(">>") {
                let close_end = scan_cursor + 2;
                let after_close = &self.text[close_end..];
                let (end, kind) = if after_close.starts_with("+=") {
                    (close_end + 2, TokenKind::ScrapDefinition { append: true })
                } else if after_close.starts_with('=') {
                    (close_end + 1, TokenKind::ScrapDefinition { append: false })
                } else {
                    (close_end, TokenKind::ScrapReference)
                };

                self.cursor = end;
                self.push_lexeme(start, kind.into());
                return true;
            }

            let Some(character) = self.char_at(scan_cursor) else {
                return false;
            };

            if is_line_break_start(character) {
                return false;
            }

            scan_cursor += character.len_utf8();
        }

        false
    }

    fn try_lex_punctuation(&mut self) -> bool {
        let start = self.cursor;

        if self.remaining_text().starts_with("->") {
            self.cursor += 2;
            self.push_lexeme(start, TokenKind::Arrow.into());
            return true;
        }

        let Some(character) = self.peek_char() else {
            return false;
        };

        let kind = match character {
            '(' => TokenKind::LeftParenthesis,
            ')' => TokenKind::RightParenthesis,
            '{' => TokenKind::LeftBrace,
            '}' => TokenKind::RightBrace,
            '[' => TokenKind::LeftBracket,
            ']' => TokenKind::RightBracket,
            ',' => TokenKind::Comma,
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semicolon,
            '.' if !self.second_char_is('.') => TokenKind::Dot,
            '=' if !self.second_char_is('=') => TokenKind::Equals,
            '@' => TokenKind::AtSign,
            _ => return false,
        };

        self.advance_char();
        self.push_lexeme(start, kind.into());

        true
    }

    fn lex_identifier_or_wildcard(&mut self) {
        let start = self.cursor;

        self.advance_char();

        while matches!(self.peek_char(), Some(character) if is_identifier_continue(character)) {
            self.advance_char();
        }

        let kind = if &self.text[start..self.cursor] == "_" {
            TokenKind::Wildcard
        } else {
            TokenKind::Identifier
        };

        self.push_lexeme(start, kind.into());
    }

    fn lex_integer_literal(&mut self) {
        let start = self.cursor;

        if self.remaining_text().starts_with("0x") || self.remaining_text().starts_with("0X") {
            self.cursor += 2;
            self.take_while(|character| character.is_ascii_hexdigit() || character == '_');
        } else if self.remaining_text().starts_with("0b") || self.remaining_text().starts_with("0B")
        {
            self.cursor += 2;
            self.take_while(|character| matches!(character, '0' | '1' | '_'));
        } else {
            self.take_while(|character| character.is_ascii_digit() || character == '_');
        }

        self.push_lexeme(start, TokenKind::IntegerLiteral.into());
    }

    fn lex_string_literal(&mut self) -> Result<(), LexError> {
        let start = self.cursor;

        if self.remaining_text().starts_with("\"\"\"") {
            self.cursor += 3;
            return Err(LexError::UnsupportedMultilineStringLiteral {
                span: self.span_for_relative_range(start, self.cursor),
            });
        }

        self.advance_char();

        while let Some(character) = self.peek_char() {
            if character == '"' {
                self.advance_char();
                self.push_lexeme(start, TokenKind::StringLiteral.into());
                return Ok(());
            }

            if is_line_break_start(character) {
                return Err(LexError::UnterminatedStringLiteral {
                    span: self.span_for_relative_range(start, self.cursor),
                });
            }

            if character == '\\' {
                let escape_start = self.cursor;
                self.advance_char();

                let Some(escaped_character) = self.peek_char() else {
                    continue;
                };

                if is_line_break_start(escaped_character) {
                    return Err(LexError::UnterminatedStringLiteral {
                        span: self.span_for_relative_range(start, self.cursor),
                    });
                }

                if escaped_character == '(' {
                    self.advance_char();
                    return Err(LexError::UnsupportedStringInterpolation {
                        span: self.span_for_relative_range(escape_start, self.cursor),
                    });
                }

                self.advance_char();

                continue;
            }

            self.advance_char();
        }

        Err(LexError::UnterminatedStringLiteral {
            span: self.span_for_relative_range(start, self.cursor),
        })
    }

    fn lex_operator(&mut self) {
        let start = self.cursor;

        if self.remaining_text().starts_with("..") {
            self.take_while(|character| character == '.');
            self.take_operator_continuations_before_comment();
        } else if self.remaining_text().starts_with('=') {
            self.take_while(|character| character == '=');
        } else {
            // Comment openers have lexical priority over continuing an
            // operator. The first character cannot itself begin a comment here
            // because `lex_one` tries both comment forms before operators.
            self.advance_char();
            self.take_operator_continuations_before_comment();
        }

        self.push_lexeme(start, TokenKind::Operator.into());
    }

    /// Consumes operator continuations until a comment opener or another token.
    ///
    /// Without the explicit comment boundary, maximal munch would turn source
    /// such as `+/* explanation */` into a `+/*` operator followed by unrelated
    /// tokens. Lace instead gives both comment openers lexical priority wherever
    /// they begin, so the comment remains one trivia lexeme and consequently a
    /// space-like side of the preceding operator.
    fn take_operator_continuations_before_comment(&mut self) {
        while self.peek_char().is_some_and(is_operator_continue)
            && !self.remaining_text().starts_with("//")
            && !self.remaining_text().starts_with("/*")
        {
            self.advance_char();
        }
    }

    fn scrap_opener_is_allowed(&self) -> bool {
        let Some(previous_lexeme) = self.raw_lexemes.last() else {
            return true;
        };
        let previous_info = self
            .lexeme_pool
            .info(previous_lexeme.info_id())
            .expect("raw lexeme should refer to the local pool");

        matches!(previous_info.kind(), LexemeKind::Trivia(_))
    }

    fn take_while(&mut self, mut predicate: impl FnMut(char) -> bool) {
        while let Some(character) = self.peek_char() {
            if !predicate(character) {
                break;
            }

            self.advance_char();
        }
    }

    fn push_lexeme(&mut self, relative_start: usize, kind: LexemeKind) {
        let text = self.text[relative_start..self.cursor].to_owned();
        let info_id = self.lexeme_pool.add(LexemeInfo { kind, text });
        let span = self.span_for_relative_range(relative_start, self.cursor);

        self.raw_lexemes.push(RawLexeme { info_id, span });
    }

    fn span_for_relative_range(&self, relative_start: usize, relative_end: usize) -> Span {
        self.source
            .span(
                BytePosition::new(self.base_offset + relative_start),
                BytePosition::new(self.base_offset + relative_end),
            )
            .expect("lexer-created span should fit the validated code block span")
    }

    fn is_at_end(&self) -> bool {
        self.cursor == self.text.len()
    }

    fn remaining_text(&self) -> &str {
        &self.text[self.cursor..]
    }

    fn peek_char(&self) -> Option<char> {
        self.remaining_text().chars().next()
    }

    fn second_char_is(&self, expected: char) -> bool {
        self.remaining_text().chars().nth(1) == Some(expected)
    }

    fn char_at(&self, byte_offset: usize) -> Option<char> {
        self.text[byte_offset..].chars().next()
    }

    fn advance_char(&mut self) -> Option<char> {
        let character = self.peek_char()?;

        self.cursor += character.len_utf8();

        Some(character)
    }
}

impl From<TokenKind> for LexemeKind {
    fn from(kind: TokenKind) -> Self {
        Self::Token(kind)
    }
}

impl From<TriviaKind> for LexemeKind {
    fn from(kind: TriviaKind) -> Self {
        Self::Trivia(kind)
    }
}

#[derive(Debug)]
struct AttachedTokens {
    tokens: Vec<Token>,
    final_trivia: Vec<RawLexeme>,
}

fn attach_trivia(lexeme_pool: &LexemePool, raw_lexemes: &[RawLexeme]) -> AttachedTokens {
    let mut tokens = Vec::new();
    let mut pending_leading_trivia = Vec::new();
    let mut index = 0usize;

    while index < raw_lexemes.len() {
        let raw_lexeme = raw_lexemes[index];
        let info = lexeme_pool
            .info(raw_lexeme.info_id())
            .expect("raw lexeme should refer to the local pool");

        if matches!(info.kind(), LexemeKind::Trivia(_)) {
            pending_leading_trivia.push(raw_lexeme);
            index += 1;
            continue;
        }

        let leading_trivia = std::mem::take(&mut pending_leading_trivia);
        let raw_lexeme_index = index;
        let raw_token = raw_lexeme;
        let mut trailing_trivia = Vec::new();
        index += 1;

        while index < raw_lexemes.len() {
            let trivia = raw_lexemes[index];
            let info = lexeme_pool
                .info(trivia.info_id())
                .expect("raw lexeme should refer to the local pool");
            let LexemeKind::Trivia(trivia_kind) = info.kind() else {
                break;
            };

            if trivia_starts_new_line(lexeme_pool, trivia, trivia_kind)
                || !pending_leading_trivia.is_empty()
            {
                pending_leading_trivia.push(trivia);
            } else {
                trailing_trivia.push(trivia);
            }

            index += 1;
        }

        tokens.push(Token {
            raw_lexeme_index,
            leading_trivia,
            raw_token,
            trailing_trivia,
        });
    }

    AttachedTokens {
        tokens,
        final_trivia: pending_leading_trivia,
    }
}

fn trivia_starts_new_line(
    lexeme_pool: &LexemePool,
    trivia: RawLexeme,
    trivia_kind: &TriviaKind,
) -> bool {
    if matches!(trivia_kind, TriviaKind::LineBreak) {
        return true;
    }
    if !matches!(trivia_kind, TriviaKind::BlockComment) {
        return false;
    }

    let info = lexeme_pool
        .info(trivia.info_id())
        .expect("raw lexeme should refer to the local pool");

    info.text().contains('\n') || info.text().contains('\r')
}

fn is_line_break_start(character: char) -> bool {
    matches!(character, '\n' | '\r')
}

fn is_identifier_start(character: char) -> bool {
    character == '_' || character.is_alphabetic()
}

fn is_identifier_continue(character: char) -> bool {
    character == '_' || character.is_alphanumeric()
}

fn is_operator_start(character: char) -> bool {
    matches!(
        character,
        '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^' | '~' | '!' | '?' | '<' | '>' | '=' | '.'
    )
}

fn is_operator_continue(character: char) -> bool {
    is_operator_start(character) && character != '.'
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::SourceManager;

    #[test]
    fn lexes_minimal_function_without_keyword_tokens() {
        let lexed = lex_source("func main() -> Int32\n{\n    return 0\n}\n");

        assert_eq!(
            token_kinds(&lexed),
            vec![
                TokenKind::Identifier,
                TokenKind::Identifier,
                TokenKind::LeftParenthesis,
                TokenKind::RightParenthesis,
                TokenKind::Arrow,
                TokenKind::Identifier,
                TokenKind::LeftBrace,
                TokenKind::Identifier,
                TokenKind::IntegerLiteral,
                TokenKind::RightBrace,
            ]
        );
        assert_eq!(
            token_texts(&lexed),
            vec!["func", "main", "(", ")", "->", "Int32", "{", "return", "0", "}"]
        );
    }

    #[test]
    fn distinguishes_wildcard_from_underscore_identifiers() {
        let lexed = lex_source("_ _name __");

        assert_eq!(
            token_kinds(&lexed),
            vec![
                TokenKind::Wildcard,
                TokenKind::Identifier,
                TokenKind::Identifier
            ]
        );
        assert_eq!(token_texts(&lexed), vec!["_", "_name", "__"]);
    }

    #[test]
    fn preserves_comments_line_breaks_and_horizontal_whitespace_as_trivia() {
        let lexed = lex_source("a // note\r\n\tb /* outer /* inner */ done */ c");

        assert_eq!(
            trivia_pairs(&lexed),
            vec![
                (TriviaKind::HorizontalWhitespace, " "),
                (TriviaKind::LineComment, "// note"),
                (TriviaKind::LineBreak, "\r\n"),
                (TriviaKind::HorizontalWhitespace, "\t"),
                (TriviaKind::HorizontalWhitespace, " "),
                (TriviaKind::BlockComment, "/* outer /* inner */ done */"),
                (TriviaKind::HorizontalWhitespace, " "),
            ]
        );
    }

    #[test]
    fn recognizes_scrap_tokens_only_when_the_opener_is_unambiguous() {
        let lexed = lex_source(
            "a << b\n\
             <<program body>>=\n\
                 return 0\n\
              <<more>>+=\n\
             <<ref>>\n\
             a<<not scrap>>",
        );

        assert_eq!(
            token_pairs(&lexed),
            vec![
                (TokenKind::Identifier, "a"),
                (TokenKind::Operator, "<<"),
                (TokenKind::Identifier, "b"),
                (
                    TokenKind::ScrapDefinition { append: false },
                    "<<program body>>="
                ),
                (TokenKind::Identifier, "return"),
                (TokenKind::IntegerLiteral, "0"),
                (TokenKind::ScrapDefinition { append: true }, "<<more>>+="),
                (TokenKind::ScrapReference, "<<ref>>"),
                (TokenKind::Identifier, "a"),
                (TokenKind::Operator, "<<"),
                (TokenKind::Identifier, "not"),
                (TokenKind::Identifier, "scrap"),
                (TokenKind::Operator, ">>"),
            ]
        );
    }

    #[test]
    fn lexes_string_literals_punctuation_and_operators() {
        let lexed = lex_source("@call(\"hi \\\"there\\\"\", value == 0..=1);");

        assert_eq!(
            token_pairs(&lexed),
            vec![
                (TokenKind::AtSign, "@"),
                (TokenKind::Identifier, "call"),
                (TokenKind::LeftParenthesis, "("),
                (TokenKind::StringLiteral, "\"hi \\\"there\\\"\""),
                (TokenKind::Comma, ","),
                (TokenKind::Identifier, "value"),
                (TokenKind::Operator, "=="),
                (TokenKind::IntegerLiteral, "0"),
                (TokenKind::Operator, "..="),
                (TokenKind::IntegerLiteral, "1"),
                (TokenKind::RightParenthesis, ")"),
                (TokenKind::Semicolon, ";"),
            ]
        );
    }

    #[test]
    fn raw_lexeme_spans_point_into_the_original_source() {
        let mut source_manager = SourceManager::new();
        let source_id = source_manager.add_source("test.lace.md", "prose\nreturn 0\nmore");
        let source = source_manager.source(source_id).unwrap();
        let code_span = source
            .span(BytePosition::new(6), BytePosition::new(14))
            .unwrap();

        let lexed = lex_code_block(source, code_span).unwrap();

        assert_eq!(lexed.source_id(), source.id());
        assert_eq!(lexed.span(), code_span);
        assert_eq!(
            raw_pairs(&lexed),
            vec![
                (LexemeKind::Token(TokenKind::Identifier), "return", 6, 12),
                (
                    LexemeKind::Trivia(TriviaKind::HorizontalWhitespace),
                    " ",
                    12,
                    13
                ),
                (LexemeKind::Token(TokenKind::IntegerLiteral), "0", 13, 14),
            ]
        );
    }

    #[test]
    fn attaches_same_line_trivia_to_previous_token_and_line_trivia_to_next_token() {
        let lexed = lex_source("  a + b // note\n  c");
        let tokens = lexed.tokens();

        assert_eq!(token_stream_texts(&lexed), vec!["a", "+", "b", "c"]);
        assert_eq!(trivia_texts(&lexed, tokens[0].leading_trivia()), vec!["  "]);
        assert_eq!(trivia_texts(&lexed, tokens[0].trailing_trivia()), vec![" "]);
        assert!(tokens[1].leading_trivia().is_empty());
        assert_eq!(trivia_texts(&lexed, tokens[1].trailing_trivia()), vec![" "]);
        assert!(tokens[2].leading_trivia().is_empty());
        assert_eq!(
            trivia_texts(&lexed, tokens[2].trailing_trivia()),
            vec![" ", "// note"]
        );
        assert_eq!(
            trivia_texts(&lexed, tokens[3].leading_trivia()),
            vec!["\n", "  "]
        );
        assert!(tokens[3].trailing_trivia().is_empty());
        assert!(lexed.final_trivia().is_empty());
    }

    #[test]
    fn exposes_line_leading_final_trivia_without_a_following_token() {
        let lexed = lex_source("a\n  ");
        let tokens = lexed.tokens();

        assert_eq!(token_stream_texts(&lexed), vec!["a"]);
        assert!(tokens[0].trailing_trivia().is_empty());
        assert_eq!(trivia_texts(&lexed, lexed.final_trivia()), vec!["\n", "  "]);
    }

    #[test]
    fn keeps_same_line_trivia_after_the_last_token_trailing() {
        let lexed = lex_source("a   ");
        let tokens = lexed.tokens();

        assert_eq!(token_stream_texts(&lexed), vec!["a"]);
        assert_eq!(
            trivia_texts(&lexed, tokens[0].trailing_trivia()),
            vec!["   "]
        );
        assert!(lexed.final_trivia().is_empty());
    }

    #[test]
    fn treats_line_breaking_block_comments_as_leading_trivia_for_the_next_token() {
        let lexed = lex_source("a /* first\nsecond */ b");
        let tokens = lexed.tokens();

        assert_eq!(token_stream_texts(&lexed), vec!["a", "b"]);
        assert_eq!(trivia_texts(&lexed, tokens[0].trailing_trivia()), vec![" "]);
        assert_eq!(
            trivia_texts(&lexed, tokens[1].leading_trivia()),
            vec!["/* first\nsecond */", " "]
        );
    }

    #[test]
    fn trivia_only_input_has_final_trivia_but_no_tokens() {
        let lexed = lex_source(" \n\t");

        assert!(lexed.tokens().is_empty());
        assert_eq!(
            trivia_texts(&lexed, lexed.final_trivia()),
            vec![" ", "\n", "\t"]
        );
    }

    #[test]
    fn reports_unterminated_block_comments() {
        let (source_manager, source_id) = source_file("a /* unfinished");
        let source = source_manager.source(source_id).unwrap();
        let span = whole_file_span(source);

        let error = lex_code_block(source, span).unwrap_err();

        assert!(matches!(error, LexError::UnterminatedBlockComment { .. }));
    }

    #[test]
    fn reports_unterminated_string_literals() {
        let (source_manager, source_id) = source_file("\"unfinished\n");
        let source = source_manager.source(source_id).unwrap();
        let span = whole_file_span(source);

        let error = lex_code_block(source, span).unwrap_err();

        assert!(matches!(error, LexError::UnterminatedStringLiteral { .. }));
        let diagnostic = error
            .diagnostic()
            .expect("unterminated source constructs should have source diagnostics");
        assert_eq!(diagnostic.message(), "unterminated string literal");
        assert_eq!(
            diagnostic.primary().message(),
            "this string literal is not closed"
        );
    }

    #[test]
    fn rejects_reserved_multiline_string_syntax_with_a_source_diagnostic() {
        let (source_manager, source_id) = source_file("\"\"\"\nfuture text\n\"\"\"");
        let source = source_manager.source(source_id).unwrap();
        let span = whole_file_span(source);

        let error = lex_code_block(source, span).unwrap_err();

        let LexError::UnsupportedMultilineStringLiteral { span } = error else {
            panic!("a triple quote should select the reserved multiline-string diagnostic");
        };
        assert_eq!(
            span.len(),
            3,
            "the opening delimiter is the diagnostic anchor"
        );
        let diagnostic = LexError::UnsupportedMultilineStringLiteral { span }
            .diagnostic()
            .expect("unsupported source syntax should retain a diagnostic");
        assert_eq!(
            diagnostic.message(),
            "multiline string literals are not implemented yet"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "use a plain single-line string literal in this compiler subset"
        );
    }

    #[test]
    fn rejects_interpolation_before_nested_quotes_can_end_the_outer_token() {
        let text = r#""x \(g("y"))""#;
        let (source_manager, source_id) = source_file(text);
        let source = source_manager.source(source_id).unwrap();
        let span = whole_file_span(source);

        let error = lex_code_block(source, span).unwrap_err();

        let LexError::UnsupportedStringInterpolation { span } = error else {
            panic!("the reserved interpolation opener should fail during string lexing");
        };
        let opener = text.find(r"\(").expect("the fixture contains one opener");
        assert_eq!(span.start().offset(), opener);
        assert_eq!(span.len(), 2);
        let diagnostic = LexError::UnsupportedStringInterpolation { span }
            .diagnostic()
            .expect("reserved interpolation syntax should retain a diagnostic");
        assert_eq!(
            diagnostic.message(),
            "string interpolation is not implemented"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this reserved interpolation opener is not supported yet"
        );
    }

    #[test]
    fn structural_lexer_errors_do_not_masquerade_as_source_diagnostics() {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("first.lace", "");
        let other_source_id = sources.add_source("second.lace", "");
        let error = LexError::SpanSourceMismatch {
            source_id,
            span_source_id: other_source_id,
        };

        assert!(error.diagnostic().is_none());
    }

    #[test]
    fn reports_escaped_line_breaks_in_string_literals() {
        let (source_manager, source_id) = source_file("\"unfinished\\\n");
        let source = source_manager.source(source_id).unwrap();
        let span = whole_file_span(source);

        let error = lex_code_block(source, span).unwrap_err();

        assert!(matches!(error, LexError::UnterminatedStringLiteral { .. }));
    }

    #[test]
    fn reuses_identical_lexeme_info() {
        let lexed = lex_source("name name");
        let identifiers = lexed
            .raw_lexemes()
            .iter()
            .filter(|lexeme| {
                matches!(
                    lexed.lexeme_info(**lexeme).kind(),
                    LexemeKind::Token(TokenKind::Identifier)
                )
            })
            .copied()
            .collect::<Vec<_>>();

        assert_eq!(identifiers.len(), 2);
        assert_eq!(identifiers[0].info_id(), identifiers[1].info_id());
    }

    fn lex_source(text: &str) -> LexedCodeBlock {
        let (source_manager, source_id) = source_file(text);
        let source = source_manager.source(source_id).unwrap();

        lex_code_block(source, whole_file_span(source)).unwrap()
    }

    fn source_file(text: &str) -> (SourceManager, SourceID) {
        let mut source_manager = SourceManager::new();
        let source_id = source_manager.add_source("test.lace", text);

        (source_manager, source_id)
    }

    fn whole_file_span(source: &SourceFile) -> Span {
        source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap()
    }

    fn token_kinds(lexed: &LexedCodeBlock) -> Vec<TokenKind> {
        token_pairs(lexed)
            .into_iter()
            .map(|(kind, _text)| kind)
            .collect()
    }

    fn token_texts(lexed: &LexedCodeBlock) -> Vec<&str> {
        token_pairs(lexed)
            .into_iter()
            .map(|(_kind, text)| text)
            .collect()
    }

    fn token_pairs(lexed: &LexedCodeBlock) -> Vec<(TokenKind, &str)> {
        lexed
            .raw_lexemes()
            .iter()
            .filter_map(|lexeme| {
                let info = lexed.lexeme_info(*lexeme);
                let LexemeKind::Token(kind) = info.kind() else {
                    return None;
                };

                Some((kind.clone(), info.text()))
            })
            .collect()
    }

    fn trivia_pairs(lexed: &LexedCodeBlock) -> Vec<(TriviaKind, &str)> {
        lexed
            .raw_lexemes()
            .iter()
            .filter_map(|lexeme| {
                let info = lexed.lexeme_info(*lexeme);
                let LexemeKind::Trivia(kind) = info.kind() else {
                    return None;
                };

                Some((kind.clone(), info.text()))
            })
            .collect()
    }

    fn raw_pairs(lexed: &LexedCodeBlock) -> Vec<(LexemeKind, &str, usize, usize)> {
        lexed
            .raw_lexemes()
            .iter()
            .map(|lexeme| {
                let info = lexed.lexeme_info(*lexeme);
                (
                    info.kind().clone(),
                    info.text(),
                    lexeme.span().start().offset(),
                    lexeme.span().end().offset(),
                )
            })
            .collect()
    }

    fn token_stream_texts(lexed: &LexedCodeBlock) -> Vec<&str> {
        lexed
            .tokens()
            .iter()
            .map(|token| lexed.lexeme_info(token.raw_token()).text())
            .collect()
    }

    fn trivia_texts<'lexed>(
        lexed: &'lexed LexedCodeBlock,
        trivia: &[RawLexeme],
    ) -> Vec<&'lexed str> {
        trivia
            .iter()
            .map(|raw_lexeme| lexed.lexeme_info(*raw_lexeme).text())
            .collect()
    }
}
