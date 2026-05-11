use lace_lex::{LexedCodeBlock, LexemeKind, RawLexeme, TokenKind, TriviaKind};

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
}
