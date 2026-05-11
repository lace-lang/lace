#![allow(
    clippy::upper_case_acronyms,
    reason = "ID is the repository-wide spelling for identifier handles."
)]

use std::error::Error;
use std::fmt;

/// Stable handle for source text owned by a `SourceManager`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SourceID(usize);

impl SourceID {
    /// Returns the zero-based storage index for this source handle.
    pub fn index(self) -> usize {
        self.0
    }
}

/// Stable handle for a source document.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DocumentID(usize);

impl DocumentID {
    /// Returns the zero-based storage index for this document handle.
    pub fn index(self) -> usize {
        self.0
    }
}

/// Stable handle for a code chunk inside a source document.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CodeChunkID(usize);

impl CodeChunkID {
    /// Returns the zero-based storage index for this code chunk handle.
    pub fn index(self) -> usize {
        self.0
    }
}

/// Zero-based byte offset into a source file.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct BytePosition(usize);

impl BytePosition {
    /// Creates a byte position from a zero-based byte offset.
    pub fn new(offset: usize) -> Self {
        Self(offset)
    }

    /// Returns the zero-based byte offset.
    pub fn offset(self) -> usize {
        self.0
    }
}

impl From<usize> for BytePosition {
    fn from(offset: usize) -> Self {
        Self::new(offset)
    }
}

/// One-based line and column coordinates derived from a byte position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LineColumn {
    line: usize,
    column: usize,
}

impl LineColumn {
    /// Creates a line/column pair.
    ///
    /// Lines and columns are one-based because this type is intended for user
    /// diagnostics and editor-facing conversions.
    pub fn new(line: usize, column: usize) -> Self {
        assert!(line > 0, "line numbers are one-based");
        assert!(column > 0, "columns are one-based");

        Self { line, column }
    }

    /// Returns the one-based line number.
    pub fn line(self) -> usize {
        self.line
    }

    /// Returns the one-based column number.
    pub fn column(self) -> usize {
        self.column
    }
}

/// A half-open byte range in one source file.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Span {
    source_id: SourceID,
    start: BytePosition,
    end: BytePosition,
}

impl Span {
    /// Creates a source span when `start <= end`.
    pub fn new(
        source_id: SourceID,
        start: BytePosition,
        end: BytePosition,
    ) -> Result<Self, SourceSpanError> {
        if start > end {
            return Err(SourceSpanError::ReversedRange { start, end });
        }

        Ok(Self {
            source_id,
            start,
            end,
        })
    }

    /// Returns the source file that owns this span.
    pub fn source_id(self) -> SourceID {
        self.source_id
    }

    /// Returns the inclusive start byte position.
    pub fn start(self) -> BytePosition {
        self.start
    }

    /// Returns the exclusive end byte position.
    pub fn end(self) -> BytePosition {
        self.end
    }

    /// Returns the byte length of the span.
    pub fn len(self) -> usize {
        self.end.offset() - self.start.offset()
    }

    /// Returns whether this span contains no bytes.
    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

/// Error returned when a span cannot describe a valid range in a source file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceSpanError {
    /// The requested source handle is not owned by the queried source manager.
    UnknownSource { source_id: SourceID },
    /// The span start came after the span end.
    ReversedRange {
        start: BytePosition,
        end: BytePosition,
    },
    /// The span end was beyond the end of the source text.
    EndOutOfBounds {
        source_id: SourceID,
        end: BytePosition,
        source_end: BytePosition,
    },
}

impl fmt::Display for SourceSpanError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SourceSpanError::UnknownSource { source_id } => {
                write!(formatter, "unknown source ID {}", source_id.index())
            }
            SourceSpanError::ReversedRange { start, end } => write!(
                formatter,
                "span start byte {} is after end byte {}",
                start.offset(),
                end.offset()
            ),
            SourceSpanError::EndOutOfBounds {
                source_id,
                end,
                source_end,
            } => write!(
                formatter,
                "span end byte {} is past end byte {} for source ID {}",
                end.offset(),
                source_end.offset(),
                source_id.index()
            ),
        }
    }
}

impl Error for SourceSpanError {}

/// A contiguous Lace code chunk rooted in source text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeChunk {
    id: CodeChunkID,
    source_id: SourceID,
    span: Span,
}

impl CodeChunk {
    /// Returns this code chunk's stable handle.
    pub fn id(&self) -> CodeChunkID {
        self.id
    }

    /// Returns the source file that contains this code chunk.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the source span covered by this code chunk.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// The root shape of a source document.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceDocumentKind {
    /// A plain `.lace` file represented as one root code chunk.
    PlainCode { code_chunk_id: CodeChunkID },
}

/// Source document metadata that connects source text to code chunks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceDocument {
    id: DocumentID,
    source_id: SourceID,
    kind: SourceDocumentKind,
}

impl SourceDocument {
    /// Returns this source document's stable handle.
    pub fn id(&self) -> DocumentID {
        self.id
    }

    /// Returns the source file that contains this document.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the document's root shape.
    pub fn kind(&self) -> SourceDocumentKind {
        self.kind
    }
}

/// Owns source documents and code chunks.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SourceDocumentManager {
    documents: Vec<SourceDocument>,
    code_chunks: Vec<CodeChunk>,
}

impl SourceDocumentManager {
    /// Creates an empty source document manager.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a plain `.lace` document rooted at one code chunk.
    pub fn add_plain_code_document(&mut self, span: Span) -> DocumentID {
        let document_id = DocumentID(self.documents.len());
        let code_chunk_id = CodeChunkID(self.code_chunks.len());
        let source_id = span.source_id();

        self.code_chunks.push(CodeChunk {
            id: code_chunk_id,
            source_id,
            span,
        });
        self.documents.push(SourceDocument {
            id: document_id,
            source_id,
            kind: SourceDocumentKind::PlainCode { code_chunk_id },
        });

        document_id
    }

    /// Returns a source document by handle.
    pub fn document(&self, document_id: DocumentID) -> Option<&SourceDocument> {
        self.documents.get(document_id.index())
    }

    /// Returns a code chunk by handle.
    pub fn code_chunk(&self, code_chunk_id: CodeChunkID) -> Option<&CodeChunk> {
        self.code_chunks.get(code_chunk_id.index())
    }
}

/// UTF-8 source text with a line-start table.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceText {
    text: String,
    line_starts: Vec<BytePosition>,
}

impl SourceText {
    /// Stores source text and builds its byte-based line map.
    pub fn new(text: impl Into<String>) -> Self {
        let text = text.into();
        let line_starts = line_starts_for(&text);

        Self { text, line_starts }
    }

    /// Returns the source contents.
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// Returns the byte length of the source text.
    pub fn len(&self) -> usize {
        self.text.len()
    }

    /// Returns whether the source text is empty.
    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    /// Returns the byte position one past the final byte in the source text.
    pub fn end_position(&self) -> BytePosition {
        BytePosition::new(self.len())
    }

    /// Returns the byte offset where each line starts.
    pub fn line_starts(&self) -> &[BytePosition] {
        &self.line_starts
    }

    /// Converts a byte position into a one-based line and byte column.
    ///
    /// The column is byte-oriented. Use `utf16_line_column` when producing LSP
    /// positions.
    pub fn byte_line_column(&self, position: BytePosition) -> Option<LineColumn> {
        let line_index = self.line_index_for(position)?;
        let line_start = self.line_starts[line_index];
        let column = position.offset() - line_start.offset() + 1;

        Some(LineColumn::new(line_index + 1, column))
    }

    /// Converts a byte position into a one-based line and UTF-16 column.
    ///
    /// Returns `None` when the position is outside the file or does not fall on
    /// a UTF-8 character boundary.
    pub fn utf16_line_column(&self, position: BytePosition) -> Option<LineColumn> {
        let position_offset = position.offset();

        if !self.text.is_char_boundary(position_offset) {
            return None;
        }

        let line_index = self.line_index_for(position)?;
        let line_start = self.line_starts[line_index].offset();
        let line_prefix = &self.text[line_start..position_offset];
        let column = line_prefix.chars().map(char::len_utf16).sum::<usize>() + 1;

        Some(LineColumn::new(line_index + 1, column))
    }

    fn line_index_for(&self, position: BytePosition) -> Option<usize> {
        if position.offset() > self.len() {
            return None;
        }

        match self.line_starts.binary_search(&position) {
            Ok(line_index) => Some(line_index),
            Err(0) => None,
            Err(insertion_index) => Some(insertion_index - 1),
        }
    }
}

/// Source file metadata and text owned by a `SourceManager`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceFile {
    id: SourceID,
    name: String,
    text: SourceText,
}

impl SourceFile {
    /// Returns this source file's stable handle.
    pub fn id(&self) -> SourceID {
        self.id
    }

    /// Returns the user-facing source name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the stored source text.
    pub fn text(&self) -> &SourceText {
        &self.text
    }

    /// Creates a span in this source file after validating its byte range.
    pub fn span(&self, start: BytePosition, end: BytePosition) -> Result<Span, SourceSpanError> {
        let span = Span::new(self.id, start, end)?;
        let source_end = self.text.end_position();

        if end > source_end {
            return Err(SourceSpanError::EndOutOfBounds {
                source_id: self.id,
                end,
                source_end,
            });
        }

        Ok(span)
    }

    /// Converts a byte position into a one-based line and byte column.
    pub fn byte_line_column(&self, position: BytePosition) -> Option<LineColumn> {
        self.text.byte_line_column(position)
    }

    /// Converts a byte position into a one-based line and UTF-16 column.
    pub fn utf16_line_column(&self, position: BytePosition) -> Option<LineColumn> {
        self.text.utf16_line_column(position)
    }
}

/// Owns source files and assigns stable source handles.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SourceManager {
    sources: Vec<SourceFile>,
}

impl SourceManager {
    /// Creates an empty source manager.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds source text and returns its stable source handle.
    pub fn add_source(&mut self, name: impl Into<String>, text: impl Into<String>) -> SourceID {
        let id = SourceID(self.sources.len());
        let source = SourceFile {
            id,
            name: name.into(),
            text: SourceText::new(text),
        };

        self.sources.push(source);

        id
    }

    /// Returns the source file for a handle.
    pub fn source(&self, source_id: SourceID) -> Option<&SourceFile> {
        self.sources.get(source_id.index())
    }

    /// Creates a span in a known source file after validating its byte range.
    pub fn span(
        &self,
        source_id: SourceID,
        start: BytePosition,
        end: BytePosition,
    ) -> Result<Span, SourceSpanError> {
        let source = self
            .source(source_id)
            .ok_or(SourceSpanError::UnknownSource { source_id })?;

        source.span(start, end)
    }

    /// Formats the start of a span as `source:line:column`.
    ///
    /// The column is byte-oriented so the output can be produced for any valid
    /// byte span. UTF-16 conversion remains available through `SourceText`.
    pub fn format_span_start(&self, span: Span) -> Option<String> {
        let source = self.source(span.source_id())?;
        let location = source.byte_line_column(span.start())?;

        Some(format!(
            "{}:{}:{}",
            source.name(),
            location.line(),
            location.column()
        ))
    }
}

fn line_starts_for(text: &str) -> Vec<BytePosition> {
    let mut line_starts = vec![BytePosition::new(0)];

    for (byte_index, byte) in text.bytes().enumerate() {
        if byte == b'\n' {
            line_starts.push(BytePosition::new(byte_index + 1));
        }
    }

    line_starts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_manager_assigns_stable_source_ids() {
        let mut sources = SourceManager::new();

        let first = sources.add_source("first.lace", "");
        let second = sources.add_source("second.lace", "");

        assert_eq!(first.index(), 0);
        assert_eq!(second.index(), 1);
        assert_eq!(sources.source(first).unwrap().name(), "first.lace");
        assert_eq!(sources.source(second).unwrap().name(), "second.lace");
    }

    #[test]
    fn byte_line_columns_are_one_based() {
        let source = SourceText::new("first\nsecond\nthird");

        assert_eq!(
            source.byte_line_column(BytePosition::new(0)),
            Some(LineColumn::new(1, 1))
        );
        assert_eq!(
            source.byte_line_column(BytePosition::new(2)),
            Some(LineColumn::new(1, 3))
        );
        assert_eq!(
            source.byte_line_column(BytePosition::new(6)),
            Some(LineColumn::new(2, 1))
        );
        assert_eq!(
            source.byte_line_column(source.end_position()),
            Some(LineColumn::new(3, 6))
        );
    }

    #[test]
    fn trailing_newline_starts_an_empty_line() {
        let source = SourceText::new("line\n");

        assert_eq!(
            source.byte_line_column(source.end_position()),
            Some(LineColumn::new(2, 1))
        );
    }

    #[test]
    fn utf16_columns_count_surrogate_pairs() {
        let source = SourceText::new("a😀b");

        assert_eq!(
            source.byte_line_column(BytePosition::new(5)),
            Some(LineColumn::new(1, 6))
        );
        assert_eq!(
            source.utf16_line_column(BytePosition::new(5)),
            Some(LineColumn::new(1, 4))
        );
        assert_eq!(source.utf16_line_column(BytePosition::new(2)), None);
    }

    #[test]
    fn spans_reject_reversed_and_out_of_bounds_ranges() {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("main.lace", "return 0");

        assert_eq!(
            sources.span(source_id, BytePosition::new(4), BytePosition::new(2)),
            Err(SourceSpanError::ReversedRange {
                start: BytePosition::new(4),
                end: BytePosition::new(2),
            })
        );
        assert_eq!(
            sources.span(source_id, BytePosition::new(0), BytePosition::new(9)),
            Err(SourceSpanError::EndOutOfBounds {
                source_id,
                end: BytePosition::new(9),
                source_end: BytePosition::new(8),
            })
        );
    }

    #[test]
    fn source_manager_formats_span_starts() {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("hello.lace", "one\ntwo\n");
        let span = sources
            .span(source_id, BytePosition::new(4), BytePosition::new(7))
            .unwrap();

        assert_eq!(
            sources.format_span_start(span),
            Some("hello.lace:2:1".to_owned())
        );
    }

    #[test]
    fn plain_code_documents_have_one_root_code_chunk() {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("hello.lace", "func main() -> Int32\n{\n}\n");
        let source = sources.source(source_id).unwrap();
        let whole_file = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();

        let mut documents = SourceDocumentManager::new();
        let document_id = documents.add_plain_code_document(whole_file);
        let document = documents.document(document_id).unwrap();

        assert_eq!(document.id(), document_id);
        assert_eq!(document.source_id(), source_id);

        let SourceDocumentKind::PlainCode { code_chunk_id } = document.kind();
        let code_chunk = documents.code_chunk(code_chunk_id).unwrap();

        assert_eq!(code_chunk.id(), code_chunk_id);
        assert_eq!(code_chunk.source_id(), source_id);
        assert_eq!(code_chunk.span(), whole_file);
    }
}
