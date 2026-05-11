use std::error::Error;
use std::fmt;
use std::ops::Range;

use lace_source::{BytePosition, SourceFile, SourceID, SourceSpanError, Span};
use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

/// A parsed Lace Markdown source document.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownDocument {
    source_id: SourceID,
    code_blocks: Vec<MarkdownCodeBlock>,
}

impl MarkdownDocument {
    /// Returns the source file that owns this Markdown document.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns Lace code blocks extracted from the Markdown document.
    pub fn code_blocks(&self) -> &[MarkdownCodeBlock] {
        &self.code_blocks
    }
}

/// A Lace code block extracted from a Markdown document.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownCodeBlock {
    source_id: SourceID,
    block_span: Span,
    body_span: Span,
    language: Option<String>,
    metadata: Option<String>,
    body_text: String,
}

impl MarkdownCodeBlock {
    /// Returns the source file that owns this code block.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the parser-reported Markdown block span.
    pub fn block_span(&self) -> Span {
        self.block_span
    }

    /// Returns the original-source span for the code body.
    pub fn body_span(&self) -> Span {
        self.body_span
    }

    /// Returns the fenced code language, when one was written.
    pub fn language(&self) -> Option<&str> {
        self.language.as_deref()
    }

    /// Returns the fenced code metadata after the language, when present.
    pub fn metadata(&self) -> Option<&str> {
        self.metadata.as_deref()
    }

    /// Returns the code body text exactly as reported by the Markdown parser.
    pub fn body_text(&self) -> &str {
        &self.body_text
    }
}

/// Error returned when Markdown source cannot be converted into Lace spans.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MarkdownParseError {
    /// The Markdown parser produced a source range that did not fit the source file.
    InvalidSpan { source: SourceSpanError },
}

impl fmt::Display for MarkdownParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MarkdownParseError::InvalidSpan { source } => {
                write!(formatter, "invalid Markdown source span: {source}")
            }
        }
    }
}

impl Error for MarkdownParseError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            MarkdownParseError::InvalidSpan { source } => Some(source),
        }
    }
}

/// Parses a Markdown source file into the Lace Markdown document model.
pub fn parse_markdown_document(
    source: &SourceFile,
) -> Result<MarkdownDocument, MarkdownParseError> {
    let mut options = Options::empty();
    options.insert(Options::ENABLE_GFM);

    let mut code_blocks = Vec::new();
    let mut open_code_block = None;

    for (event, range) in Parser::new_ext(source.text().as_str(), options).into_offset_iter() {
        match event {
            Event::Start(Tag::CodeBlock(kind)) => {
                let (language, metadata) = split_code_block_info(&kind);
                let is_lace_code = language
                    .as_deref()
                    .map(|language| language == "lace")
                    .unwrap_or(true);

                open_code_block = Some(OpenCodeBlock {
                    block_range: range,
                    body_start: None,
                    body_end: None,
                    language,
                    metadata,
                    body_text: String::new(),
                    is_lace_code,
                });
            }
            Event::Text(text) => {
                let Some(code_block) = open_code_block.as_mut() else {
                    continue;
                };

                if !code_block.is_lace_code {
                    continue;
                }

                code_block.body_start.get_or_insert(range.start);
                code_block.body_end = Some(range.end);
                code_block.body_text.push_str(text.as_ref());
            }
            Event::End(TagEnd::CodeBlock) => {
                let Some(code_block) = open_code_block.take() else {
                    continue;
                };

                if !code_block.is_lace_code {
                    continue;
                }

                code_blocks.push(code_block.finish(source)?);
            }
            _ => {}
        }
    }

    Ok(MarkdownDocument {
        source_id: source.id(),
        code_blocks,
    })
}

#[derive(Debug)]
struct OpenCodeBlock {
    block_range: Range<usize>,
    body_start: Option<usize>,
    body_end: Option<usize>,
    language: Option<String>,
    metadata: Option<String>,
    body_text: String,
    is_lace_code: bool,
}

impl OpenCodeBlock {
    fn finish(self, source: &SourceFile) -> Result<MarkdownCodeBlock, MarkdownParseError> {
        let body_start = self.body_start.unwrap_or(self.block_range.end);
        let body_end = self.body_end.unwrap_or(body_start);
        let block_span = span_for_range(source, self.block_range)?;
        let body_span = span_for_range(source, body_start..body_end)?;

        Ok(MarkdownCodeBlock {
            source_id: source.id(),
            block_span,
            body_span,
            language: self.language,
            metadata: self.metadata,
            body_text: self.body_text,
        })
    }
}

fn split_code_block_info(kind: &CodeBlockKind<'_>) -> (Option<String>, Option<String>) {
    match kind {
        CodeBlockKind::Indented => (None, None),
        CodeBlockKind::Fenced(info) => split_fenced_info(info.as_ref()),
    }
}

fn split_fenced_info(info: &str) -> (Option<String>, Option<String>) {
    let info = info.trim();

    if info.is_empty() {
        return (None, None);
    }

    let first_whitespace = info
        .char_indices()
        .find_map(|(index, character)| character.is_whitespace().then_some(index));

    let Some(first_whitespace) = first_whitespace else {
        return (Some(info.to_owned()), None);
    };

    let language = &info[..first_whitespace];
    let metadata = info[first_whitespace..].trim();
    let metadata = if metadata.is_empty() {
        None
    } else {
        Some(metadata.to_owned())
    };

    (Some(language.to_owned()), metadata)
}

fn span_for_range(source: &SourceFile, range: Range<usize>) -> Result<Span, MarkdownParseError> {
    source
        .span(BytePosition::new(range.start), BytePosition::new(range.end))
        .map_err(|source| MarkdownParseError::InvalidSpan { source })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lace_source::{BytePosition, SourceManager};

    #[test]
    fn extracts_lace_fenced_code_block_with_body_span_and_metadata() {
        let (source_manager, source_id) =
            source_file("# Hello 😀\n\n```lace scrap\nreturn 0\n```\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.source_id(), source.id());
        assert_eq!(document.code_blocks().len(), 1);

        let code_block = &document.code_blocks()[0];
        assert_eq!(code_block.source_id(), source.id());
        assert_eq!(code_block.language(), Some("lace"));
        assert_eq!(code_block.metadata(), Some("scrap"));
        assert_eq!(code_block.body_text(), "return 0\n");
        assert_eq!(
            code_block.block_span(),
            span_for_text(source, "```lace scrap\nreturn 0\n```")
        );
        assert_eq!(code_block.body_span(), span_for_text(source, "return 0\n"));
    }

    #[test]
    fn treats_unmarked_fenced_and_indented_code_blocks_as_lace() {
        let (source_manager, source_id) = source_file("```\nreturn 1\n```\n\n    return 2\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.code_blocks().len(), 2);
        assert_eq!(document.code_blocks()[0].language(), None);
        assert_eq!(document.code_blocks()[0].metadata(), None);
        assert_eq!(document.code_blocks()[0].body_text(), "return 1\n");
        assert_eq!(
            document.code_blocks()[0].body_span(),
            span_for_text(source, "return 1\n")
        );
        assert_eq!(document.code_blocks()[1].language(), None);
        assert_eq!(document.code_blocks()[1].metadata(), None);
        assert_eq!(document.code_blocks()[1].body_text(), "return 2\n");
        assert_eq!(
            document.code_blocks()[1].body_span(),
            span_for_text(source, "return 2\n")
        );
    }

    #[test]
    fn ignores_fenced_code_blocks_for_other_languages() {
        let (source_manager, source_id) =
            source_file("```rust\nfn ignored() {}\n```\n\n```lace\nreturn 0\n```\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.code_blocks().len(), 1);
        assert_eq!(document.code_blocks()[0].language(), Some("lace"));
        assert_eq!(document.code_blocks()[0].body_text(), "return 0\n");
    }

    fn source_file(text: &str) -> (SourceManager, SourceID) {
        let mut source_manager = SourceManager::new();
        let source_id = source_manager.add_source("test.lace.md", text);

        (source_manager, source_id)
    }

    fn span_for_text(source: &SourceFile, text: &str) -> Span {
        let start = source
            .text()
            .as_str()
            .find(text)
            .expect("test text should appear in source");
        let end = start + text.len();

        source
            .span(BytePosition::new(start), BytePosition::new(end))
            .unwrap()
    }
}
