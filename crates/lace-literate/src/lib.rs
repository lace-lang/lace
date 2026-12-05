//! Token-level chunking and literate-scrap resolution for Lace.
//!
//! Markdown ingestion identifies code-block source spans, and lexing turns each
//! span into tokens. This crate performs the document-level work between lexing
//! and parsing: it separates ordinary module tokens from named scrap
//! definitions, inventories references across all code blocks in one document,
//! and resolves each reference to its ordered definitions.
//!
//! # Ownership and invariants
//!
//! [`CodeBlockChunks`] belongs to the exact [`LexedCodeBlock`] passed to
//! [`chunk_code_block`]. Its [`TokenRange`] values are indexes in that block's
//! token array, not portable source coordinates. [`DocumentCodeBlock`] pairs the
//! two values for resolution, but its type cannot prove that a caller supplied
//! matching values. That owner-local pairing is currently a constructor
//! discipline maintained by the driver and tests.
//!
//! A [`ResolvedScrapGraph`] is similarly local to the ordered code-block input
//! passed to [`resolve_scraps_in_document`]. Every stored code-block index refers
//! to that input order. The graph owns names, spans, ranges, and definition
//! order, while the lexed blocks continue to own token text and trivia.
//!
//! # Construction and dependency direction
//!
//! [`chunk_code_block`] scans one attached token stream for line-start scrap
//! definition introducers and partitions it into a leading module range plus
//! definition bodies. [`resolve_scraps_in_document`] then collects references
//! and definitions across a document, matches them by normalized name,
//! diagnoses duplicate, missing, and unreferenced sites, and builds the
//! resolved graph.
//!
//! This crate depends downward on `lace-lex`, `lace-source`, and structured
//! diagnostics. The driver owns document ordering and invokes both passes;
//! `lace-syntax` legitimately consumes ranges and resolved graphs to parse each
//! definition under the grammar selected by its reference position. Keeping the
//! representation beside these constructors protects private invariants and is
//! not, by itself, a reason to split the crate.
//!
//! # Scrap name matching
//!
//! The language reference's name-matching rule
//! (`docs/reference/literate/scraps.md`) compares two scrap names after a
//! six-step normalization. That rule removes Markdown formatting, apostrophes,
//! and quotation marks; turns other punctuation into spaces; trims and
//! collapses whitespace; and folds case. This resolver implements the
//! whitespace and case steps, and records their result for every site as a
//! [`NormalizedScrapName`]:
//!
//! 1. Remove leading and trailing spaces and horizontal tabs.
//! 2. Replace each internal run of spaces and horizontal tabs with one space.
//! 3. Fold ASCII letters to lower case.
//!
//! Every other code point is compared exactly. Spaces and horizontal tabs are
//! the horizontal whitespace of Lace's lexical syntax, and the lexer never
//! forms a scrap name that contains a line break, so these steps cover every
//! character that the lexical syntax treats as whitespace inside a name.
//!
//! A **plain scrap name** is written only with letters, digits, spaces, and
//! horizontal tabs. For plain names the three steps are the complete reference
//! rule: such a name has no Markdown formatting or punctuation to remove, and
//! the rule requires case folding only for ASCII letters. The prototype folds
//! no other letters, as the rule permits, so `<<Élan>>` and `<<élan>>` name
//! different scraps.
//!
//! The prototype does not implement the rest of the reference rule, which
//! matters only for names outside the plain subset. It does not:
//!
//! - remove Markdown formatting;
//! - remove apostrophes and quotation marks;
//! - replace other punctuation with spaces; or
//! - treat other whitespace, such as U+00A0 NO-BREAK SPACE, as spacing.
//!
//! Names outside the plain subset are still accepted and normalized by the
//! three steps above, so they match only names that agree in every remaining
//! code point. For example, `<<read-value>>` does not match `<<read value>>`,
//! although the reference rule treats the two as the same name.
//!
//! Normalization decides which sites name the same scrap; it does not replace
//! what the author wrote. Every site keeps its exact spelling as its raw name,
//! so diagnostics can quote the text written at each location and later stages
//! can display a reference as it appears in the source.
//!
//! # Reading order
//!
//! Read [`TokenRange`], [`CodeBlockChunks`], and [`ScrapDefinitionChunk`] first;
//! then [`chunk_code_block`]. Continue with [`DocumentCodeBlock`],
//! [`NormalizedScrapName`], the reference and definition site types,
//! [`ResolvedScrapGraph`], and finally [`resolve_scraps_in_document`].

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_lex::{LexedCodeBlock, LexemeKind, RawLexeme, TokenKind, TriviaKind};
use lace_source::Span;

/// Token-indexed chunking result for one lexed Lace code block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeBlockChunks {
    module_chunk: Option<TokenRange>,
    scrap_definitions: Vec<ScrapDefinitionChunk>,
}

impl CodeBlockChunks {
    /// Returns the module-level tokens that appear before the first scrap definition.
    pub fn module_chunk(&self) -> Option<TokenRange> {
        self.module_chunk
    }

    /// Returns scrap definition chunks in source order.
    pub fn scrap_definitions(&self) -> &[ScrapDefinitionChunk] {
        &self.scrap_definitions
    }
}

/// A half-open token range in one lexed code block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TokenRange {
    start: usize,
    end: usize,
}

impl TokenRange {
    /// Creates a token range from `start` up to but not including `end`.
    ///
    /// Panics if `start` is greater than `end`.
    pub fn new(start: usize, end: usize) -> Self {
        assert!(start <= end, "token range start must not exceed end");

        Self { start, end }
    }

    /// Returns the first token index in the range.
    pub fn start(self) -> usize {
        self.start
    }

    /// Returns the token index one past the end of the range.
    pub fn end(self) -> usize {
        self.end
    }

    /// Returns the number of tokens in the range.
    pub fn len(self) -> usize {
        self.end - self.start
    }

    /// Returns whether the range covers no tokens.
    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// A scrap definition introduction and its body tokens.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScrapDefinitionChunk {
    introduction_token_index: usize,
    raw_name: String,
    append: bool,
    body: TokenRange,
}

impl ScrapDefinitionChunk {
    /// Returns the token index of the scrap definition introduction.
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns whether the definition used `+=`.
    pub fn append(&self) -> bool {
        self.append
    }

    /// Returns the definition body tokens, excluding the introduction token.
    pub fn body(&self) -> TokenRange {
        self.body
    }
}

/// One lexed and chunked code block in a single-document resolution scope.
#[derive(Clone, Copy, Debug)]
pub struct DocumentCodeBlock<'a> {
    lexed_code_block: &'a LexedCodeBlock,
    chunks: &'a CodeBlockChunks,
}

impl<'a> DocumentCodeBlock<'a> {
    /// Creates a resolver input from matching lexed and chunked code-block data.
    pub fn new(lexed_code_block: &'a LexedCodeBlock, chunks: &'a CodeBlockChunks) -> Self {
        Self {
            lexed_code_block,
            chunks,
        }
    }

    /// Returns the lexed code block.
    pub fn lexed_code_block(&self) -> &'a LexedCodeBlock {
        self.lexed_code_block
    }

    /// Returns the chunking result for the lexed code block.
    pub fn chunks(&self) -> &'a CodeBlockChunks {
        self.chunks
    }
}

/// The form of a scrap name that resolution compares.
///
/// Two scrap sites name the same scrap exactly when their normalized names are
/// equal. A normalized name is the raw name with leading and trailing spaces
/// and horizontal tabs removed, each internal run of them replaced by one
/// space, and ASCII letters folded to lower case; every other code point is
/// unchanged. The crate-level "Scrap name matching" section relates this
/// normalization to the language reference's rule.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct NormalizedScrapName(String);

impl NormalizedScrapName {
    /// Normalizes the exact text written between `<<` and `>>`.
    ///
    fn from_raw_name(raw_name: &str) -> Self {
        // Splitting at horizontal whitespace yields the name's words, along
        // with an empty piece wherever whitespace begins the name, ends it, or
        // repeats. Discarding the empty pieces and joining the remaining words
        // with single spaces trims the name and collapses its internal runs;
        // folding each word to ASCII lower case completes the normalization.
        //
        let folded_words = raw_name
            .split(is_horizontal_whitespace)
            .filter(|word| !word.is_empty())
            .map(str::to_ascii_lowercase)
            .collect::<Vec<_>>();

        Self(folded_words.join(" "))
    }

    /// Returns the normalized name text used for resolver comparisons.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Returns whether `character` is horizontal whitespace as defined by Lace's
/// lexical syntax: a space (U+0020) or a horizontal tab (U+0009).
///
fn is_horizontal_whitespace(character: char) -> bool {
    matches!(character, ' ' | '\t')
}

/// One scrap reference discovered in a resolution scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScrapReferenceSite {
    code_block_index: usize,
    token_index: usize,
    raw_name: String,
    normalized_name: NormalizedScrapName,
    span: Span,
}

impl ScrapReferenceSite {
    /// Returns the zero-based code-block index in the resolution input.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the token index of the scrap reference.
    pub fn token_index(&self) -> usize {
        self.token_index
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the normalized name used for matching.
    pub fn normalized_name(&self) -> &NormalizedScrapName {
        &self.normalized_name
    }

    /// Returns the source span of the scrap reference token.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// One scrap definition discovered in a resolution scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScrapDefinitionSite {
    code_block_index: usize,
    introduction_token_index: usize,
    raw_name: String,
    normalized_name: NormalizedScrapName,
    append: bool,
    body: TokenRange,
    span: Span,
}

impl ScrapDefinitionSite {
    /// Returns the zero-based code-block index in the resolution input.
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the token index of the scrap definition introduction.
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the exact scrap name text between `<<` and `>>`.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the normalized name used for matching.
    pub fn normalized_name(&self) -> &NormalizedScrapName {
        &self.normalized_name
    }

    /// Returns whether the definition used `+=`.
    pub fn append(&self) -> bool {
        self.append
    }

    /// Returns the definition body tokens, excluding the introduction token.
    pub fn body(&self) -> TokenRange {
        self.body
    }

    /// Returns the source span of the scrap definition introduction token.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// A resolved scrap reference with its matching definitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedScrapReference {
    reference: ScrapReferenceSite,
    definitions: Vec<ScrapDefinitionSite>,
}

impl ResolvedScrapReference {
    /// Returns the resolved reference site.
    pub fn reference(&self) -> &ScrapReferenceSite {
        &self.reference
    }

    /// Returns matching definition sites in definition order.
    pub fn definitions(&self) -> &[ScrapDefinitionSite] {
        &self.definitions
    }
}

/// A resolved single-document scrap graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedScrapGraph {
    references: Vec<ResolvedScrapReference>,
}

impl ResolvedScrapGraph {
    /// Returns resolved references in first-reference source order.
    pub fn references(&self) -> &[ResolvedScrapReference] {
        &self.references
    }
}

/// Error returned when scrap resolution finds invalid references or definitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScrapResolutionError {
    diagnostics: Vec<Diagnostic>,
}

impl ScrapResolutionError {
    /// Returns every diagnostic discovered during resolution.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for ScrapResolutionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(first_diagnostic) = self.diagnostics.first() else {
            return formatter.write_str("scrap resolution produced no diagnostics");
        };

        if self.diagnostics.len() == 1 {
            return write!(
                formatter,
                "scrap resolution diagnostic: {}",
                first_diagnostic.message()
            );
        }

        write!(
            formatter,
            "scrap resolution produced {} diagnostics; first: {}",
            self.diagnostics.len(),
            first_diagnostic.message()
        )
    }
}

impl Error for ScrapResolutionError {}

/// Resolves scrap references and definitions within one source document.
///
/// A reference and a definition match when their [`NormalizedScrapName`]s are
/// equal, which happens exactly when their names contain the same words in the
/// same order after ASCII case folding. A word is a maximal run of characters
/// other than spaces and horizontal tabs, so the spaces and tabs around and
/// between words do not affect matching, but joining or splitting words does:
/// `read value` and `readvalue` name different scraps.
///
/// Resolution reports each of these problems and fails if it finds any of them:
///
/// - a reference whose name matches an earlier reference;
/// - a referenced name that no definition matches, reported at the name's
///   first reference; and
/// - a definition that matches no reference.
///
/// Otherwise the graph lists each reference with its matching definitions in
/// definition order.
///
/// This resolver does not check the structural constraints on where a
/// definition may appear relative to its reference, or the rule that a scrap
/// with an `=` definition has no other definitions. Documents that violate only
/// those rules resolve without a diagnostic.
///
pub fn resolve_scraps_in_document<'a>(
    code_blocks: impl IntoIterator<Item = DocumentCodeBlock<'a>>,
) -> Result<ResolvedScrapGraph, ScrapResolutionError> {
    let mut references = Vec::new();
    let mut reference_by_name = HashMap::new();
    let mut definitions = Vec::new();
    let mut diagnostics = Vec::new();

    for (code_block_index, code_block) in code_blocks.into_iter().enumerate() {
        if let Some(module_chunk) = code_block.chunks().module_chunk() {
            collect_references_from_range(
                code_block_index,
                code_block.lexed_code_block(),
                module_chunk,
                &mut references,
                &mut reference_by_name,
                &mut diagnostics,
            );
        }

        for definition_chunk in code_block.chunks().scrap_definitions() {
            definitions.push(scrap_definition_site(
                code_block_index,
                code_block.lexed_code_block(),
                definition_chunk,
            ));
            collect_references_from_range(
                code_block_index,
                code_block.lexed_code_block(),
                definition_chunk.body(),
                &mut references,
                &mut reference_by_name,
                &mut diagnostics,
            );
        }
    }

    let mut definitions_by_name: HashMap<NormalizedScrapName, Vec<ScrapDefinitionSite>> =
        HashMap::new();

    for definition in definitions.iter().cloned() {
        definitions_by_name
            .entry(definition.normalized_name.clone())
            .or_default()
            .push(definition);
    }

    for reference in &references {
        if !definitions_by_name.contains_key(reference.normalized_name()) {
            diagnostics.push(missing_definition_diagnostic(reference));
        }
    }

    for definition in &definitions {
        if !reference_by_name.contains_key(definition.normalized_name()) {
            diagnostics.push(unreferenced_definition_diagnostic(definition));
        }
    }

    if !diagnostics.is_empty() {
        return Err(ScrapResolutionError { diagnostics });
    }

    let references = references
        .into_iter()
        .map(|reference| {
            let normalized_name = reference.normalized_name().clone();
            let definitions = definitions_by_name
                .remove(&normalized_name)
                .expect("validated reference should have matching definitions");

            ResolvedScrapReference {
                reference,
                definitions,
            }
        })
        .collect();

    Ok(ResolvedScrapGraph { references })
}

fn collect_references_from_range(
    code_block_index: usize,
    lexed_code_block: &LexedCodeBlock,
    range: TokenRange,
    references: &mut Vec<ScrapReferenceSite>,
    reference_by_name: &mut HashMap<NormalizedScrapName, usize>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for token_index in range.start()..range.end() {
        let Some(reference) = scrap_reference_site(code_block_index, lexed_code_block, token_index)
        else {
            continue;
        };

        if let Some(first_reference_index) = reference_by_name.get(reference.normalized_name()) {
            diagnostics.push(duplicate_reference_diagnostic(
                &reference,
                &references[*first_reference_index],
            ));
            continue;
        }

        reference_by_name.insert(reference.normalized_name().clone(), references.len());
        references.push(reference);
    }
}

fn scrap_reference_site(
    code_block_index: usize,
    lexed_code_block: &LexedCodeBlock,
    token_index: usize,
) -> Option<ScrapReferenceSite> {
    let token = &lexed_code_block.tokens()[token_index];
    let token_info = lexed_code_block.lexeme_info(token.raw_token());
    let LexemeKind::Token(TokenKind::ScrapReference) = token_info.kind() else {
        return None;
    };
    let raw_name = raw_scrap_reference_name(token_info.text());
    let normalized_name = NormalizedScrapName::from_raw_name(&raw_name);

    Some(ScrapReferenceSite {
        code_block_index,
        token_index,
        raw_name,
        normalized_name,
        span: token.raw_token().span(),
    })
}

fn scrap_definition_site(
    code_block_index: usize,
    lexed_code_block: &LexedCodeBlock,
    definition_chunk: &ScrapDefinitionChunk,
) -> ScrapDefinitionSite {
    let introduction_token =
        &lexed_code_block.tokens()[definition_chunk.introduction_token_index()];
    let raw_name = definition_chunk.raw_name().to_owned();
    let normalized_name = NormalizedScrapName::from_raw_name(&raw_name);

    ScrapDefinitionSite {
        code_block_index,
        introduction_token_index: definition_chunk.introduction_token_index(),
        raw_name,
        normalized_name,
        append: definition_chunk.append(),
        body: definition_chunk.body(),
        span: introduction_token.raw_token().span(),
    }
}

fn duplicate_reference_diagnostic(
    duplicate_reference: &ScrapReferenceSite,
    first_reference: &ScrapReferenceSite,
) -> Diagnostic {
    // The two references may be spelled differently, so the message names the
    // scrap they share by its normalized name. Each label quotes the spelling
    // written at its own location, so an author can find both references even
    // when a presentation shows only label locations and messages.
    //
    Diagnostic::new(
        Severity::Error,
        format!(
            "duplicate scrap reference `{}`",
            duplicate_reference.normalized_name().as_str()
        ),
        Label::new(
            duplicate_reference.span(),
            format!(
                "duplicate reference spelled `{}`",
                duplicate_reference.raw_name()
            ),
        ),
    )
    .with_secondary_label(Label::new(
        first_reference.span(),
        format!("first reference spelled `{}`", first_reference.raw_name()),
    ))
}

fn missing_definition_diagnostic(reference: &ScrapReferenceSite) -> Diagnostic {
    Diagnostic::new(
        Severity::Error,
        format!("missing scrap definition `{}`", reference.raw_name()),
        Label::new(reference.span(), "this reference has no definition"),
    )
}

fn unreferenced_definition_diagnostic(definition: &ScrapDefinitionSite) -> Diagnostic {
    Diagnostic::new(
        Severity::Error,
        format!("unreferenced scrap definition `{}`", definition.raw_name()),
        Label::new(
            definition.span(),
            "this definition has no matching reference",
        ),
    )
}

fn raw_scrap_reference_name(text: &str) -> String {
    text.strip_prefix("<<")
        .and_then(|text_after_opener| text_after_opener.strip_suffix(">>"))
        .expect("scrap reference token should be enclosed in << and >>")
        .to_owned()
}

/// Divides one lexed code block into module code and scrap definitions.
pub fn chunk_code_block(lexed_code_block: &LexedCodeBlock) -> CodeBlockChunks {
    let tokens = lexed_code_block.tokens();
    let mut module_end = tokens.len();
    let mut scrap_definitions = Vec::new();
    let mut pending_definition: Option<PendingScrapDefinition> = None;

    for token_index in 0..tokens.len() {
        let Some((raw_name, append)) = line_start_scrap_definition(lexed_code_block, token_index)
        else {
            continue;
        };

        if let Some(definition) = pending_definition.take() {
            scrap_definitions.push(definition.finish(token_index));
        } else {
            module_end = token_index;
        }

        pending_definition = Some(PendingScrapDefinition {
            introduction_token_index: token_index,
            raw_name,
            append,
            body_start: token_index + 1,
        });
    }

    if let Some(definition) = pending_definition {
        scrap_definitions.push(definition.finish(tokens.len()));
    }

    let module_chunk = if module_end == 0 {
        None
    } else {
        Some(TokenRange::new(0, module_end))
    };

    CodeBlockChunks {
        module_chunk,
        scrap_definitions,
    }
}

#[derive(Debug)]
struct PendingScrapDefinition {
    introduction_token_index: usize,
    raw_name: String,
    append: bool,
    body_start: usize,
}

impl PendingScrapDefinition {
    fn finish(self, body_end: usize) -> ScrapDefinitionChunk {
        ScrapDefinitionChunk {
            introduction_token_index: self.introduction_token_index,
            raw_name: self.raw_name,
            append: self.append,
            body: TokenRange::new(self.body_start, body_end),
        }
    }
}

fn line_start_scrap_definition(
    lexed_code_block: &LexedCodeBlock,
    token_index: usize,
) -> Option<(String, bool)> {
    if !token_starts_logical_line(lexed_code_block, token_index) {
        return None;
    }

    let token = &lexed_code_block.tokens()[token_index];
    let token_info = lexed_code_block.lexeme_info(token.raw_token());
    let LexemeKind::Token(TokenKind::ScrapDefinition { append }) = token_info.kind() else {
        return None;
    };

    Some((
        raw_scrap_definition_name(token_info.text(), *append),
        *append,
    ))
}

fn token_starts_logical_line(lexed_code_block: &LexedCodeBlock, token_index: usize) -> bool {
    if token_index == 0 {
        return true;
    }

    lexed_code_block.tokens()[token_index]
        .leading_trivia()
        .iter()
        .any(|trivia| trivia_starts_logical_line(lexed_code_block, *trivia))
}

fn trivia_starts_logical_line(lexed_code_block: &LexedCodeBlock, trivia: RawLexeme) -> bool {
    let trivia_info = lexed_code_block.lexeme_info(trivia);

    match trivia_info.kind() {
        LexemeKind::Trivia(TriviaKind::LineBreak) => true,
        LexemeKind::Trivia(TriviaKind::BlockComment) => {
            trivia_info.text().contains('\n') || trivia_info.text().contains('\r')
        }
        LexemeKind::Trivia(TriviaKind::HorizontalWhitespace | TriviaKind::LineComment)
        | LexemeKind::Token(_) => false,
    }
}

fn raw_scrap_definition_name(text: &str, append: bool) -> String {
    let text_after_opener = text
        .strip_prefix("<<")
        .expect("scrap definition token should begin with <<");
    let raw_name = if append {
        text_after_opener
            .strip_suffix(">>+=")
            .expect("appending scrap definition token should end with >>+=")
    } else {
        text_after_opener
            .strip_suffix(">>=")
            .expect("scrap definition token should end with >>=")
    };

    raw_name.to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_lex::{lex_code_block, LexedCodeBlock};
    use lace_source::{BytePosition, SourceFile, SourceID, SourceManager, Span};

    #[test]
    fn keeps_module_only_code_as_one_module_chunk() {
        let lexed = lex_source(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n",
        );

        let chunks = chunk_code_block(&lexed);

        assert_eq!(chunks.module_chunk(), Some(TokenRange::new(0, 9)));
        assert!(chunks.scrap_definitions().is_empty());
        assert_eq!(
            token_texts_in_range(&lexed, chunks.module_chunk().unwrap()),
            vec![
                "func",
                "main",
                "(",
                ")",
                "->",
                "Int32",
                "{",
                "<<program body>>",
                "}"
            ]
        );
    }

    #[test]
    fn splits_module_code_from_following_definition() {
        let lexed = lex_source(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );

        let chunks = chunk_code_block(&lexed);

        assert_eq!(chunks.module_chunk(), Some(TokenRange::new(0, 9)));
        assert_eq!(chunks.scrap_definitions().len(), 1);

        let definition = &chunks.scrap_definitions()[0];

        assert_eq!(definition.introduction_token_index(), 9);
        assert_eq!(definition.raw_name(), "program body");
        assert!(!definition.append());
        assert_eq!(definition.body(), TokenRange::new(10, 12));
        assert_eq!(
            token_texts_in_range(&lexed, definition.body()),
            vec!["return", "0"]
        );
    }

    #[test]
    fn keeps_ordered_consecutive_definitions() {
        let lexed = lex_source(
            "<<first>>=\n\
                 first\n\
             <<second>>+=\n\
                 second\n",
        );

        let chunks = chunk_code_block(&lexed);

        assert_eq!(chunks.module_chunk(), None);
        assert_eq!(chunks.scrap_definitions().len(), 2);

        let first = &chunks.scrap_definitions()[0];
        let second = &chunks.scrap_definitions()[1];

        assert_eq!(first.introduction_token_index(), 0);
        assert_eq!(first.raw_name(), "first");
        assert!(!first.append());
        assert_eq!(token_texts_in_range(&lexed, first.body()), vec!["first"]);
        assert_eq!(second.introduction_token_index(), 2);
        assert_eq!(second.raw_name(), "second");
        assert!(second.append());
        assert_eq!(token_texts_in_range(&lexed, second.body()), vec!["second"]);
    }

    #[test]
    fn accepts_indented_definition_introductions_at_line_start() {
        let lexed = lex_source(
            "    <<body>>=\n\
                 return 0\n",
        );

        let chunks = chunk_code_block(&lexed);

        assert_eq!(chunks.module_chunk(), None);
        assert_eq!(chunks.scrap_definitions().len(), 1);
        assert_eq!(chunks.scrap_definitions()[0].raw_name(), "body");
        assert_eq!(
            token_texts_in_range(&lexed, chunks.scrap_definitions()[0].body()),
            vec!["return", "0"]
        );
    }

    #[test]
    fn leaves_non_line_start_definition_tokens_in_module_code() {
        let lexed = lex_source("let <<body>>= return 0\n");

        let chunks = chunk_code_block(&lexed);

        assert_eq!(chunks.module_chunk(), Some(TokenRange::new(0, 4)));
        assert!(chunks.scrap_definitions().is_empty());
        assert_eq!(
            token_texts_in_range(&lexed, chunks.module_chunk().unwrap()),
            vec!["let", "<<body>>=", "return", "0"]
        );
    }

    #[test]
    fn resolves_hello_style_reference_to_definition() {
        let graph = resolve_code_blocks(&[
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n",
            "<<program body>>=\n\
                 return 0\n",
        ])
        .unwrap();

        assert_eq!(graph.references().len(), 1);

        let resolved = &graph.references()[0];

        assert_eq!(resolved.reference().raw_name(), "program body");
        assert_eq!(
            resolved.reference().normalized_name().as_str(),
            "program body"
        );
        assert_eq!(resolved.definitions().len(), 1);

        let definition = &resolved.definitions()[0];

        assert_eq!(definition.raw_name(), "program body");
        assert_eq!(definition.body(), TokenRange::new(1, 3));
        assert!(!definition.append());
    }

    #[test]
    fn resolves_references_nested_inside_definition_bodies() {
        let graph = resolve_code_blocks(&[
            "<<outer>>\n",
            "<<outer>>=\n\
                 <<inner>>\n",
            "<<inner>>=\n\
                 return 0\n",
        ])
        .unwrap();

        assert_eq!(graph.references().len(), 2);
        assert_eq!(graph.references()[0].reference().raw_name(), "outer");
        assert_eq!(graph.references()[0].definitions().len(), 1);
        assert_eq!(graph.references()[1].reference().raw_name(), "inner");
        assert_eq!(graph.references()[1].definitions().len(), 1);
    }

    #[test]
    fn keeps_appending_definitions_in_definition_order() {
        let graph = resolve_code_blocks(&[
            "<<body>>\n",
            "<<body>>+=\n\
                 first\n",
            "<<body>>+=\n\
                 second\n",
        ])
        .unwrap();

        let definitions = graph.references()[0].definitions();

        assert_eq!(definitions.len(), 2);
        assert!(definitions[0].append());
        assert!(definitions[1].append());
        assert_eq!(definitions[0].code_block_index(), 1);
        assert_eq!(definitions[1].code_block_index(), 2);
    }

    #[test]
    fn reports_duplicate_reference_names() {
        let error = resolve_code_blocks(&[
            "<<same>>\n\
             <<same>>\n",
            "<<same>>=\n\
                 return 0\n",
        ])
        .unwrap_err();

        assert_eq!(error.diagnostics().len(), 1);

        let diagnostic = &error.diagnostics()[0];

        assert_eq!(diagnostic.message(), "duplicate scrap reference `same`");
        assert_eq!(
            diagnostic.primary().message(),
            "duplicate reference spelled `same`"
        );
        assert_eq!(diagnostic.secondary_labels().len(), 1);
        assert_eq!(
            diagnostic.secondary_labels()[0].message(),
            "first reference spelled `same`"
        );
    }

    #[test]
    fn reports_references_without_definitions() {
        let error = resolve_code_blocks(&["<<missing>>\n"]).unwrap_err();

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "missing scrap definition `missing`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "this reference has no definition"
        );
    }

    #[test]
    fn reports_definitions_without_references() {
        let error = resolve_code_blocks(&["<<unused>>=\n\
                 return 0\n"])
        .unwrap_err();

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "unreferenced scrap definition `unused`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "this definition has no matching reference"
        );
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

    fn token_texts_in_range(lexed: &LexedCodeBlock, range: TokenRange) -> Vec<&str> {
        lexed.tokens()[range.start()..range.end()]
            .iter()
            .map(|token| lexed.lexeme_info(token.raw_token()).text())
            .collect()
    }

    fn resolve_code_blocks(texts: &[&str]) -> Result<ResolvedScrapGraph, ScrapResolutionError> {
        let lexed_code_blocks = texts
            .iter()
            .map(|text| lex_source(text))
            .collect::<Vec<_>>();
        let chunked_code_blocks = lexed_code_blocks
            .iter()
            .map(chunk_code_block)
            .collect::<Vec<_>>();
        let document_code_blocks = lexed_code_blocks
            .iter()
            .zip(chunked_code_blocks.iter())
            .map(|(lexed_code_block, chunks)| DocumentCodeBlock::new(lexed_code_block, chunks))
            .collect::<Vec<_>>();

        resolve_scraps_in_document(document_code_blocks)
    }
}
