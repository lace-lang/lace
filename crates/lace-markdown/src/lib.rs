//! Markdown ingestion for source-backed literate Lace documents.
//!
//! The compiler needs Lace code embedded in Markdown to retain original-source
//! coordinates, while documentation tools may need an owned Markdown model
//! after `pulldown-cmark`'s borrowed event stream is gone. [`MarkdownDocument`]
//! therefore owns three related projections: the parsed node forest, a derived
//! heading-section hierarchy, and the Lace [`MarkdownCodeBlock`] inventory used
//! by the compiler pipeline.
//!
//! # Ownership and construction
//!
//! [`parse_markdown_document`] is the representation constructor. It folds
//! parser events with an open-element stack, records source spans through
//! `lace-source`, extracts unmarked or `lace` code blocks, and then derives the
//! section hierarchy from the completed nodes. Private fields keep nodes,
//! sections, and extracted blocks tied to the document's [`SourceID`]. The AST
//! and section hierarchy intentionally contain owned data; the code-block body
//! span remains the authoritative coordinate for subsequent lexing.
//!
//! A `SourceID` is local to its `SourceManager`, even though that manager is not
//! carried by this representation. Callers must keep a document paired with the
//! manager and [`SourceFile`] supplied to the parser. The constructor maintains
//! that pairing; public accessors do not attempt to revalidate it.
//!
//! # Dependency direction and clients
//!
//! This crate depends only on `lace-source` and the Markdown parser. It neither
//! lexes Lace code nor knows about literate scraps. The driver is the production
//! compiler client: it turns extracted body spans into code chunks and passes
//! them down to `lace-lex`. The richer node and section projections are public
//! for documentation-oriented clients and are not prerequisites for lexing.
//!
//! # Reading order
//!
//! Start with [`MarkdownDocument`] and [`MarkdownCodeBlock`] to understand the
//! public projections. Then read [`MarkdownNode`] and [`MarkdownElementKind`],
//! followed by [`parse_markdown_document`], `OpenCodeBlock::finish`, and
//! `build_section_hierarchy` for the three construction passes.

use std::error::Error;
use std::fmt;
use std::ops::Range;

use lace_source::{BytePosition, SourceFile, SourceID, SourceSpanError, Span};
use pulldown_cmark::{
    Alignment, BlockQuoteKind as PulldownBlockQuoteKind, CodeBlockKind, Event,
    HeadingLevel as PulldownHeadingLevel, LinkType as PulldownLinkType,
    MetadataBlockKind as PulldownMetadataBlockKind, Options, Parser, Tag, TagEnd,
};

/// A parsed Lace Markdown source document.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownDocument {
    source_id: SourceID,
    nodes: Vec<MarkdownNode>,
    root_section: MarkdownSection,
    code_blocks: Vec<MarkdownCodeBlock>,
}

impl MarkdownDocument {
    /// Returns the source file that owns this Markdown document.
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the pre-section Markdown AST root nodes.
    pub fn nodes(&self) -> &[MarkdownNode] {
        &self.nodes
    }

    /// Returns the document-level section hierarchy.
    pub fn root_section(&self) -> &MarkdownSection {
        &self.root_section
    }

    /// Returns Lace code blocks extracted from the Markdown document.
    pub fn code_blocks(&self) -> &[MarkdownCodeBlock] {
        &self.code_blocks
    }
}

/// A section in a Lace Markdown document hierarchy.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownSection {
    heading: Option<MarkdownElement>,
    blocks: Vec<MarkdownNode>,
    child_sections: Vec<MarkdownSection>,
}

impl MarkdownSection {
    /// Returns this section's heading element, if this is not the document root.
    pub fn heading(&self) -> Option<&MarkdownElement> {
        self.heading.as_ref()
    }

    /// Returns non-heading blocks owned directly by this section.
    pub fn blocks(&self) -> &[MarkdownNode] {
        &self.blocks
    }

    /// Returns subsections nested under this section.
    pub fn child_sections(&self) -> &[MarkdownSection] {
        &self.child_sections
    }

    fn document() -> Self {
        Self {
            heading: None,
            blocks: Vec::new(),
            child_sections: Vec::new(),
        }
    }

    fn with_heading(heading: MarkdownElement) -> Self {
        Self {
            heading: Some(heading),
            blocks: Vec::new(),
            child_sections: Vec::new(),
        }
    }

    fn heading_level(&self) -> Option<MarkdownHeadingLevel> {
        let heading = self.heading.as_ref()?;
        let MarkdownElementKind::Heading { level, .. } = heading.kind() else {
            return None;
        };

        Some(*level)
    }
}

/// A Markdown AST node owned by Lace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MarkdownNode {
    /// Text-like Markdown content that does not own child nodes.
    Text(MarkdownText),
    /// A Markdown element that may own child nodes.
    Element(MarkdownElement),
}

/// Text-like Markdown content with a source span.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownText {
    kind: MarkdownTextKind,
    span: Span,
}

impl MarkdownText {
    /// Returns the specific text-like Markdown content.
    pub fn kind(&self) -> &MarkdownTextKind {
        &self.kind
    }

    /// Returns the source span reported for this text-like node.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// Specific text-like Markdown content.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MarkdownTextKind {
    /// Ordinary Markdown text.
    Text { text: String },
    /// Inline code span text.
    Code { text: String },
    /// Inline math text.
    InlineMath { text: String },
    /// Display math text.
    DisplayMath { text: String },
    /// Raw HTML text inside an HTML block.
    HTML { text: String },
    /// Raw inline HTML text.
    InlineHTML { text: String },
    /// Footnote reference label.
    FootnoteReference { label: String },
    /// Soft line break.
    SoftBreak,
    /// Hard line break.
    HardBreak,
    /// GitHub task list marker.
    TaskListMarker { checked: bool },
}

/// A Markdown element with a source span and child nodes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownElement {
    kind: MarkdownElementKind,
    span: Span,
    children: Vec<MarkdownNode>,
}

impl MarkdownElement {
    /// Returns the specific Markdown element kind.
    pub fn kind(&self) -> &MarkdownElementKind {
        &self.kind
    }

    /// Returns the source span reported for this element.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns this element's child Markdown nodes.
    pub fn children(&self) -> &[MarkdownNode] {
        &self.children
    }
}

/// Specific Markdown element kinds owned by Lace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MarkdownElementKind {
    /// A paragraph block.
    Paragraph,
    /// A heading with optional attributes.
    Heading {
        level: MarkdownHeadingLevel,
        id: Option<String>,
        classes: Vec<String>,
        attributes: Vec<MarkdownAttribute>,
    },
    /// A block quote, optionally tagged by GitHub callout syntax.
    BlockQuote {
        kind: Option<MarkdownBlockQuoteKind>,
    },
    /// A code block.
    CodeBlock { kind: MarkdownCodeBlockKind },
    /// A raw HTML block.
    HTMLBlock,
    /// A list block, ordered when `start` is present.
    List { start: Option<u64> },
    /// A list item.
    Item,
    /// A footnote definition.
    FootnoteDefinition { label: String },
    /// A definition list.
    DefinitionList,
    /// A definition list title.
    DefinitionListTitle,
    /// A definition list definition.
    DefinitionListDefinition,
    /// A table with one alignment entry per column.
    Table { alignments: Vec<MarkdownAlignment> },
    /// A table head.
    TableHead,
    /// A table row.
    TableRow,
    /// A table cell.
    TableCell,
    /// Emphasized inline content.
    Emphasis,
    /// Strongly emphasized inline content.
    Strong,
    /// Struck-through inline content.
    Strikethrough,
    /// Superscript inline content.
    Superscript,
    /// Subscript inline content.
    Subscript,
    /// A link element.
    Link {
        link_type: MarkdownLinkType,
        destination: String,
        title: String,
        id: String,
    },
    /// An image element.
    Image {
        link_type: MarkdownLinkType,
        destination: String,
        title: String,
        id: String,
    },
    /// A metadata block.
    MetadataBlock { kind: MarkdownMetadataBlockKind },
    /// A thematic break.
    Rule,
}

/// A Markdown heading level.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum MarkdownHeadingLevel {
    H1,
    H2,
    H3,
    H4,
    H5,
    H6,
}

/// A custom heading attribute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MarkdownAttribute {
    name: String,
    value: Option<String>,
}

impl MarkdownAttribute {
    /// Returns the attribute name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the attribute value, when one was written.
    pub fn value(&self) -> Option<&str> {
        self.value.as_deref()
    }
}

/// A GitHub-style block quote callout kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MarkdownBlockQuoteKind {
    Note,
    Tip,
    Important,
    Warning,
    Caution,
}

/// A Markdown code block kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MarkdownCodeBlockKind {
    /// An indented code block.
    Indented,
    /// A fenced code block with parsed fence info.
    Fenced {
        info: String,
        language: Option<String>,
        metadata: Option<String>,
    },
}

/// A table column alignment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MarkdownAlignment {
    None,
    Left,
    Center,
    Right,
}

/// A Markdown link or image link type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MarkdownLinkType {
    Inline,
    Reference,
    ReferenceUnknown,
    Collapsed,
    CollapsedUnknown,
    Shortcut,
    ShortcutUnknown,
    Autolink,
    Email,
    WikiLink { has_piped_label: bool },
}

/// A Markdown metadata block kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MarkdownMetadataBlockKind {
    YAMLStyle,
    PlusesStyle,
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

    /// Returns the code body text after eliding the default trailing line ending.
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
    let options = markdown_options();
    let mut nodes = Vec::new();
    let mut open_elements = Vec::new();
    let mut code_blocks = Vec::new();
    let mut open_code_block = None;

    for (event, range) in Parser::new_ext(source.text().as_str(), options).into_offset_iter() {
        match event {
            Event::Start(tag) => {
                if let Tag::CodeBlock(kind) = &tag {
                    let (language, metadata) = split_code_block_info(kind);
                    let is_lace_code = language
                        .as_deref()
                        .map(|language| language.eq_ignore_ascii_case("lace"))
                        .unwrap_or(true);

                    open_code_block = Some(OpenCodeBlock {
                        block_range: range.clone(),
                        body_start: None,
                        body_end: None,
                        language,
                        metadata,
                        is_lace_code,
                    });
                }

                let kind = markdown_element_kind_for_tag(&tag);
                let span = span_for_range(source, range)?;

                open_elements.push(OpenMarkdownElement {
                    kind,
                    span,
                    children: Vec::new(),
                });
            }
            Event::End(tag_end) => {
                if tag_end == TagEnd::CodeBlock {
                    let Some(code_block) = open_code_block.take() else {
                        continue;
                    };

                    if code_block.is_lace_code {
                        code_blocks.push(code_block.finish(source)?);
                    }
                }

                let open_element = open_elements
                    .pop()
                    .expect("pulldown-cmark start and end events are balanced");
                let element = MarkdownElement {
                    kind: open_element.kind,
                    span: open_element.span,
                    children: open_element.children,
                };

                push_markdown_node(
                    &mut nodes,
                    &mut open_elements,
                    MarkdownNode::Element(element),
                );
            }
            Event::Text(text) => {
                if let Some(code_block) = open_code_block.as_mut() {
                    if code_block.is_lace_code {
                        code_block.body_start.get_or_insert(range.start);
                        code_block.body_end = Some(range.end);
                    }
                };

                let text = MarkdownText {
                    kind: MarkdownTextKind::Text {
                        text: text.into_string(),
                    },
                    span: span_for_range(source, range)?,
                };

                push_markdown_node(&mut nodes, &mut open_elements, MarkdownNode::Text(text));
            }
            Event::Code(text) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::Code {
                    text: text.into_string(),
                },
            )?,
            Event::InlineMath(text) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::InlineMath {
                    text: text.into_string(),
                },
            )?,
            Event::DisplayMath(text) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::DisplayMath {
                    text: text.into_string(),
                },
            )?,
            Event::Html(text) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::HTML {
                    text: text.into_string(),
                },
            )?,
            Event::InlineHtml(text) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::InlineHTML {
                    text: text.into_string(),
                },
            )?,
            Event::FootnoteReference(label) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::FootnoteReference {
                    label: label.into_string(),
                },
            )?,
            Event::SoftBreak => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::SoftBreak,
            )?,
            Event::HardBreak => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::HardBreak,
            )?,
            Event::Rule => {
                let element = MarkdownElement {
                    kind: MarkdownElementKind::Rule,
                    span: span_for_range(source, range)?,
                    children: Vec::new(),
                };

                push_markdown_node(
                    &mut nodes,
                    &mut open_elements,
                    MarkdownNode::Element(element),
                );
            }
            Event::TaskListMarker(checked) => push_text_node(
                source,
                &mut nodes,
                &mut open_elements,
                range,
                MarkdownTextKind::TaskListMarker { checked },
            )?,
        }
    }

    let root_section = build_section_hierarchy(&nodes);

    Ok(MarkdownDocument {
        source_id: source.id(),
        nodes,
        root_section,
        code_blocks,
    })
}

#[derive(Debug)]
struct OpenMarkdownElement {
    kind: MarkdownElementKind,
    span: Span,
    children: Vec<MarkdownNode>,
}

#[derive(Debug)]
struct OpenCodeBlock {
    block_range: Range<usize>,
    body_start: Option<usize>,
    body_end: Option<usize>,
    language: Option<String>,
    metadata: Option<String>,
    is_lace_code: bool,
}

impl OpenCodeBlock {
    fn finish(self, source: &SourceFile) -> Result<MarkdownCodeBlock, MarkdownParseError> {
        let body_start = self.body_start.unwrap_or(self.block_range.end);
        let body_end = self.body_end.unwrap_or(body_start);
        let body_end = body_end_after_eliding_trailing_line_ending(
            source.text().as_str(),
            body_start,
            body_end,
        );
        let body_text = source.text().as_str()[body_start..body_end].to_owned();
        let block_span = span_for_range(source, self.block_range)?;
        let body_span = span_for_range(source, body_start..body_end)?;

        Ok(MarkdownCodeBlock {
            source_id: source.id(),
            block_span,
            body_span,
            language: self.language,
            metadata: self.metadata,
            body_text,
        })
    }
}

fn markdown_options() -> Options {
    let mut options = Options::empty();
    options.insert(Options::ENABLE_TABLES);
    options.insert(Options::ENABLE_FOOTNOTES);
    options.insert(Options::ENABLE_STRIKETHROUGH);
    options.insert(Options::ENABLE_TASKLISTS);
    options.insert(Options::ENABLE_HEADING_ATTRIBUTES);
    options.insert(Options::ENABLE_YAML_STYLE_METADATA_BLOCKS);
    options.insert(Options::ENABLE_PLUSES_DELIMITED_METADATA_BLOCKS);
    options.insert(Options::ENABLE_MATH);
    options.insert(Options::ENABLE_GFM);
    options.insert(Options::ENABLE_DEFINITION_LIST);
    options.insert(Options::ENABLE_SUPERSCRIPT);
    options.insert(Options::ENABLE_SUBSCRIPT);
    options.insert(Options::ENABLE_WIKILINKS);

    options
}

fn push_markdown_node(
    nodes: &mut Vec<MarkdownNode>,
    open_elements: &mut [OpenMarkdownElement],
    node: MarkdownNode,
) {
    let Some(parent) = open_elements.last_mut() else {
        nodes.push(node);
        return;
    };

    parent.children.push(node);
}

fn push_text_node(
    source: &SourceFile,
    nodes: &mut Vec<MarkdownNode>,
    open_elements: &mut [OpenMarkdownElement],
    range: Range<usize>,
    kind: MarkdownTextKind,
) -> Result<(), MarkdownParseError> {
    let text = MarkdownText {
        kind,
        span: span_for_range(source, range)?,
    };

    push_markdown_node(nodes, open_elements, MarkdownNode::Text(text));

    Ok(())
}

fn build_section_hierarchy(nodes: &[MarkdownNode]) -> MarkdownSection {
    let mut root_section = MarkdownSection::document();

    for node in nodes {
        let Some(heading) = heading_element_for_node(node) else {
            innermost_open_section(&mut root_section)
                .blocks
                .push(node.clone());
            continue;
        };
        let Some(level) = heading_level_for_element(heading) else {
            innermost_open_section(&mut root_section)
                .blocks
                .push(node.clone());
            continue;
        };

        insert_section(
            &mut root_section,
            MarkdownSection::with_heading(heading.clone()),
            level,
        );
    }

    root_section
}

fn heading_element_for_node(node: &MarkdownNode) -> Option<&MarkdownElement> {
    let MarkdownNode::Element(element) = node else {
        return None;
    };
    let MarkdownElementKind::Heading { .. } = element.kind() else {
        return None;
    };

    Some(element)
}

fn heading_level_for_element(element: &MarkdownElement) -> Option<MarkdownHeadingLevel> {
    let MarkdownElementKind::Heading { level, .. } = element.kind() else {
        return None;
    };

    Some(*level)
}

fn insert_section(
    parent: &mut MarkdownSection,
    section: MarkdownSection,
    section_level: MarkdownHeadingLevel,
) {
    let Some(last_child) = parent.child_sections.last_mut() else {
        parent.child_sections.push(section);
        return;
    };
    let Some(last_child_level) = last_child.heading_level() else {
        parent.child_sections.push(section);
        return;
    };

    if last_child_level < section_level {
        insert_section(last_child, section, section_level);
        return;
    }

    parent.child_sections.push(section);
}

fn innermost_open_section(section: &mut MarkdownSection) -> &mut MarkdownSection {
    if section.child_sections.is_empty() {
        return section;
    }

    let last_child_index = section.child_sections.len() - 1;

    innermost_open_section(&mut section.child_sections[last_child_index])
}

fn markdown_element_kind_for_tag(tag: &Tag<'_>) -> MarkdownElementKind {
    match tag {
        Tag::Paragraph => MarkdownElementKind::Paragraph,
        Tag::Heading {
            level,
            id,
            classes,
            attrs,
        } => MarkdownElementKind::Heading {
            level: markdown_heading_level(*level),
            id: id.as_ref().map(|id| id.to_string()),
            classes: classes.iter().map(ToString::to_string).collect(),
            attributes: attrs
                .iter()
                .map(|(name, value)| MarkdownAttribute {
                    name: name.to_string(),
                    value: value.as_ref().map(ToString::to_string),
                })
                .collect(),
        },
        Tag::BlockQuote(kind) => MarkdownElementKind::BlockQuote {
            kind: kind.map(markdown_block_quote_kind),
        },
        Tag::CodeBlock(kind) => MarkdownElementKind::CodeBlock {
            kind: markdown_code_block_kind(kind),
        },
        Tag::HtmlBlock => MarkdownElementKind::HTMLBlock,
        Tag::List(start) => MarkdownElementKind::List { start: *start },
        Tag::Item => MarkdownElementKind::Item,
        Tag::FootnoteDefinition(label) => MarkdownElementKind::FootnoteDefinition {
            label: label.to_string(),
        },
        Tag::DefinitionList => MarkdownElementKind::DefinitionList,
        Tag::DefinitionListTitle => MarkdownElementKind::DefinitionListTitle,
        Tag::DefinitionListDefinition => MarkdownElementKind::DefinitionListDefinition,
        Tag::Table(alignments) => MarkdownElementKind::Table {
            alignments: alignments.iter().copied().map(markdown_alignment).collect(),
        },
        Tag::TableHead => MarkdownElementKind::TableHead,
        Tag::TableRow => MarkdownElementKind::TableRow,
        Tag::TableCell => MarkdownElementKind::TableCell,
        Tag::Emphasis => MarkdownElementKind::Emphasis,
        Tag::Strong => MarkdownElementKind::Strong,
        Tag::Strikethrough => MarkdownElementKind::Strikethrough,
        Tag::Superscript => MarkdownElementKind::Superscript,
        Tag::Subscript => MarkdownElementKind::Subscript,
        Tag::Link {
            link_type,
            dest_url,
            title,
            id,
        } => MarkdownElementKind::Link {
            link_type: markdown_link_type(*link_type),
            destination: dest_url.to_string(),
            title: title.to_string(),
            id: id.to_string(),
        },
        Tag::Image {
            link_type,
            dest_url,
            title,
            id,
        } => MarkdownElementKind::Image {
            link_type: markdown_link_type(*link_type),
            destination: dest_url.to_string(),
            title: title.to_string(),
            id: id.to_string(),
        },
        Tag::MetadataBlock(kind) => MarkdownElementKind::MetadataBlock {
            kind: markdown_metadata_block_kind(*kind),
        },
    }
}

fn markdown_heading_level(level: PulldownHeadingLevel) -> MarkdownHeadingLevel {
    match level {
        PulldownHeadingLevel::H1 => MarkdownHeadingLevel::H1,
        PulldownHeadingLevel::H2 => MarkdownHeadingLevel::H2,
        PulldownHeadingLevel::H3 => MarkdownHeadingLevel::H3,
        PulldownHeadingLevel::H4 => MarkdownHeadingLevel::H4,
        PulldownHeadingLevel::H5 => MarkdownHeadingLevel::H5,
        PulldownHeadingLevel::H6 => MarkdownHeadingLevel::H6,
    }
}

fn markdown_block_quote_kind(kind: PulldownBlockQuoteKind) -> MarkdownBlockQuoteKind {
    match kind {
        PulldownBlockQuoteKind::Note => MarkdownBlockQuoteKind::Note,
        PulldownBlockQuoteKind::Tip => MarkdownBlockQuoteKind::Tip,
        PulldownBlockQuoteKind::Important => MarkdownBlockQuoteKind::Important,
        PulldownBlockQuoteKind::Warning => MarkdownBlockQuoteKind::Warning,
        PulldownBlockQuoteKind::Caution => MarkdownBlockQuoteKind::Caution,
    }
}

fn markdown_code_block_kind(kind: &CodeBlockKind<'_>) -> MarkdownCodeBlockKind {
    match kind {
        CodeBlockKind::Indented => MarkdownCodeBlockKind::Indented,
        CodeBlockKind::Fenced(info) => {
            let info = info.to_string();
            let (language, metadata) = split_fenced_info(&info);

            MarkdownCodeBlockKind::Fenced {
                info,
                language,
                metadata,
            }
        }
    }
}

fn markdown_alignment(alignment: Alignment) -> MarkdownAlignment {
    match alignment {
        Alignment::None => MarkdownAlignment::None,
        Alignment::Left => MarkdownAlignment::Left,
        Alignment::Center => MarkdownAlignment::Center,
        Alignment::Right => MarkdownAlignment::Right,
    }
}

fn markdown_link_type(link_type: PulldownLinkType) -> MarkdownLinkType {
    match link_type {
        PulldownLinkType::Inline => MarkdownLinkType::Inline,
        PulldownLinkType::Reference => MarkdownLinkType::Reference,
        PulldownLinkType::ReferenceUnknown => MarkdownLinkType::ReferenceUnknown,
        PulldownLinkType::Collapsed => MarkdownLinkType::Collapsed,
        PulldownLinkType::CollapsedUnknown => MarkdownLinkType::CollapsedUnknown,
        PulldownLinkType::Shortcut => MarkdownLinkType::Shortcut,
        PulldownLinkType::ShortcutUnknown => MarkdownLinkType::ShortcutUnknown,
        PulldownLinkType::Autolink => MarkdownLinkType::Autolink,
        PulldownLinkType::Email => MarkdownLinkType::Email,
        PulldownLinkType::WikiLink { has_pothole } => MarkdownLinkType::WikiLink {
            has_piped_label: has_pothole,
        },
    }
}

fn markdown_metadata_block_kind(kind: PulldownMetadataBlockKind) -> MarkdownMetadataBlockKind {
    match kind {
        PulldownMetadataBlockKind::YamlStyle => MarkdownMetadataBlockKind::YAMLStyle,
        PulldownMetadataBlockKind::PlusesStyle => MarkdownMetadataBlockKind::PlusesStyle,
    }
}

fn body_end_after_eliding_trailing_line_ending(
    source_text: &str,
    body_start: usize,
    body_end: usize,
) -> usize {
    let body_text = &source_text[body_start..body_end];

    if body_text.ends_with("\r\n") {
        return body_end - 2;
    }

    if body_text.ends_with('\n') || body_text.ends_with('\r') {
        return body_end - 1;
    }

    body_end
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
        assert_eq!(code_block.body_text(), "return 0");
        assert_eq!(
            code_block.block_span(),
            span_for_text(source, "```lace scrap\nreturn 0\n```")
        );
        assert_eq!(code_block.body_span(), span_for_text(source, "return 0"));
    }

    #[test]
    fn treats_unmarked_fenced_and_indented_code_blocks_as_lace() {
        let (source_manager, source_id) = source_file("```\nreturn 1\n```\n\n    return 2\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.code_blocks().len(), 2);
        assert_eq!(document.code_blocks()[0].language(), None);
        assert_eq!(document.code_blocks()[0].metadata(), None);
        assert_eq!(document.code_blocks()[0].body_text(), "return 1");
        assert_eq!(
            document.code_blocks()[0].body_span(),
            span_for_text(source, "return 1")
        );
        assert_eq!(document.code_blocks()[1].language(), None);
        assert_eq!(document.code_blocks()[1].metadata(), None);
        assert_eq!(document.code_blocks()[1].body_text(), "return 2");
        assert_eq!(
            document.code_blocks()[1].body_span(),
            span_for_text(source, "return 2")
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
        assert_eq!(document.code_blocks()[0].body_text(), "return 0");
    }

    #[test]
    fn treats_lace_fence_language_case_insensitively() {
        let (source_manager, source_id) = source_file("```LACE\nreturn 0\n```\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.code_blocks().len(), 1);
        assert_eq!(document.code_blocks()[0].language(), Some("LACE"));
        assert_eq!(document.code_blocks()[0].body_text(), "return 0");
    }

    #[test]
    fn preserves_intentional_blank_line_at_end_of_code_body() {
        let (source_manager, source_id) = source_file("```lace\nreturn 0\n\n```\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.code_blocks().len(), 1);
        assert_eq!(document.code_blocks()[0].body_text(), "return 0\n");
        assert_eq!(
            document.code_blocks()[0].body_span(),
            span_for_text(source, "return 0\n")
        );
    }

    #[test]
    fn body_text_and_span_preserve_crlf_source_text_after_elision() {
        let (source_manager, source_id) =
            source_file("```lace\r\nfirst line\r\nsecond line\r\n```\r\n");
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.code_blocks().len(), 1);
        assert_eq!(
            document.code_blocks()[0].body_text(),
            "first line\r\nsecond line"
        );
        assert_eq!(
            document.code_blocks()[0].body_span(),
            span_for_text(source, "first line\r\nsecond line")
        );
    }

    #[test]
    fn builds_markdown_ast_with_block_and_span_nesting() {
        let (source_manager, source_id) = source_file(
            "# Hello {#intro .lead audience=users}\n\n\
             A *small* [link](https://example.com \"Example\").\n\n\
             > [!NOTE]\n\
             > Callout body\n\n\
             ```lace\n\
             return 0\n\
             ```\n",
        );
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert_eq!(document.nodes().len(), 4);

        let heading = element_node(&document.nodes()[0]);
        let MarkdownElementKind::Heading {
            level,
            id,
            classes,
            attributes,
        } = heading.kind()
        else {
            panic!("first root node should be a heading")
        };
        assert_eq!(*level, MarkdownHeadingLevel::H1);
        assert_eq!(id.as_deref(), Some("intro"));
        assert_eq!(classes, &vec!["lead".to_owned()]);
        assert_eq!(attributes[0].name(), "audience");
        assert_eq!(attributes[0].value(), Some("users"));
        assert_eq!(text_node_text(&heading.children()[0]), "Hello");

        let paragraph = element_node(&document.nodes()[1]);
        assert_eq!(paragraph.kind(), &MarkdownElementKind::Paragraph);
        assert_eq!(text_node_text(&paragraph.children()[0]), "A ");

        let emphasis = element_node(&paragraph.children()[1]);
        assert_eq!(emphasis.kind(), &MarkdownElementKind::Emphasis);
        assert_eq!(text_node_text(&emphasis.children()[0]), "small");

        let link = element_node(&paragraph.children()[3]);
        assert_eq!(
            link.kind(),
            &MarkdownElementKind::Link {
                link_type: MarkdownLinkType::Inline,
                destination: "https://example.com".to_owned(),
                title: "Example".to_owned(),
                id: "".to_owned(),
            }
        );
        assert_eq!(text_node_text(&link.children()[0]), "link");

        let block_quote = element_node(&document.nodes()[2]);
        assert_eq!(
            block_quote.kind(),
            &MarkdownElementKind::BlockQuote {
                kind: Some(MarkdownBlockQuoteKind::Note)
            }
        );

        let code_block = element_node(&document.nodes()[3]);
        assert_eq!(
            code_block.kind(),
            &MarkdownElementKind::CodeBlock {
                kind: MarkdownCodeBlockKind::Fenced {
                    info: "lace".to_owned(),
                    language: Some("lace".to_owned()),
                    metadata: None,
                }
            }
        );
        assert_eq!(text_node_text(&code_block.children()[0]), "return 0\n");
        assert_eq!(document.code_blocks()[0].body_text(), "return 0");
    }

    #[test]
    fn maps_extended_markdown_vocabulary_into_owned_nodes() {
        let (source_manager, source_id) = source_file(
            "---\n\
             title: Example\n\
             ---\n\n\
             | Left | Right |\n\
             | :--- | ---: |\n\
             | a | b |\n\n\
             - [x] done\n\n\
             Term\n\
             : Definition\n\n\
             [^note]: Footnote body\n\n\
             See [^note].\n\n\
             ~~gone~~ ^up^ ~down~ $x$ $$y$$\n\n\
             [[Page|Label]]\n\n\
             ***\n",
        );
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();

        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(
                kind,
                MarkdownElementKind::MetadataBlock {
                    kind: MarkdownMetadataBlockKind::YAMLStyle
                }
            )
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(
                kind,
                MarkdownElementKind::Table { alignments }
                    if alignments == &vec![MarkdownAlignment::Left, MarkdownAlignment::Right]
            )
        }));
        assert!(contains_text_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownTextKind::TaskListMarker { checked: true })
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownElementKind::DefinitionList)
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(
                kind,
                MarkdownElementKind::FootnoteDefinition { label } if label == "note"
            )
        }));
        assert!(contains_text_kind(document.nodes(), |kind| {
            matches!(
                kind,
                MarkdownTextKind::FootnoteReference { label } if label == "note"
            )
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownElementKind::Strikethrough)
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownElementKind::Superscript)
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownElementKind::Subscript)
        }));
        assert!(contains_text_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownTextKind::InlineMath { text } if text == "x")
        }));
        assert!(contains_text_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownTextKind::DisplayMath { text } if text == "y")
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(
                kind,
                MarkdownElementKind::Link {
                    link_type: MarkdownLinkType::WikiLink {
                        has_piped_label: true
                    },
                    destination,
                    ..
                } if destination == "Page"
            )
        }));
        assert!(contains_element_kind(document.nodes(), |kind| {
            matches!(kind, MarkdownElementKind::Rule)
        }));
    }

    #[test]
    fn builds_section_hierarchy_from_top_level_headings() {
        let (source_manager, source_id) = source_file(
            "Document lede.\n\n\
             # Package\n\n\
             Package lede.\n\n\
             ### Skipped Level\n\n\
             Skipped details.\n\n\
             ## Artifact\n\n\
             Artifact details.\n\n\
             ### Module\n\n\
             Module details.\n\n\
             ## Tests\n\n\
             Test details.\n\n\
             # Appendix\n\n\
             Appendix details.\n",
        );
        let source = source_manager.source(source_id).unwrap();

        let document = parse_markdown_document(source).unwrap();
        let root_section = document.root_section();

        assert!(root_section.heading().is_none());
        assert_eq!(root_section.blocks().len(), 1);
        assert_eq!(
            text_node_text(&element_node(&root_section.blocks()[0]).children()[0]),
            "Document lede."
        );
        assert_eq!(root_section.child_sections().len(), 2);

        let package = &root_section.child_sections()[0];
        assert_eq!(section_heading_text(package), "Package");
        assert_eq!(package.blocks().len(), 1);
        assert_eq!(package.child_sections().len(), 3);

        let skipped_level = &package.child_sections()[0];
        assert_eq!(section_heading_text(skipped_level), "Skipped Level");
        assert_eq!(skipped_level.blocks().len(), 1);

        let artifact = &package.child_sections()[1];
        assert_eq!(section_heading_text(artifact), "Artifact");
        assert_eq!(artifact.child_sections().len(), 1);

        let module = &artifact.child_sections()[0];
        assert_eq!(section_heading_text(module), "Module");
        assert_eq!(module.blocks().len(), 1);

        let tests = &package.child_sections()[2];
        assert_eq!(section_heading_text(tests), "Tests");
        assert_eq!(tests.blocks().len(), 1);

        let appendix = &root_section.child_sections()[1];
        assert_eq!(section_heading_text(appendix), "Appendix");
        assert_eq!(appendix.blocks().len(), 1);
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

    fn element_node(node: &MarkdownNode) -> &MarkdownElement {
        let MarkdownNode::Element(element) = node else {
            panic!("expected Markdown element node")
        };

        element
    }

    fn text_node_text(node: &MarkdownNode) -> &str {
        let MarkdownNode::Text(text) = node else {
            panic!("expected Markdown text node")
        };
        let MarkdownTextKind::Text { text } = text.kind() else {
            panic!("expected ordinary Markdown text node")
        };

        text
    }

    fn section_heading_text(section: &MarkdownSection) -> &str {
        let heading = section.heading().expect("section should have a heading");

        text_node_text(&heading.children()[0])
    }

    fn contains_element_kind(
        nodes: &[MarkdownNode],
        matches_kind: impl Fn(&MarkdownElementKind) -> bool + Copy,
    ) -> bool {
        nodes.iter().any(|node| match node {
            MarkdownNode::Text(_) => false,
            MarkdownNode::Element(element) => {
                matches_kind(element.kind())
                    || contains_element_kind(element.children(), matches_kind)
            }
        })
    }

    fn contains_text_kind(
        nodes: &[MarkdownNode],
        matches_kind: impl Fn(&MarkdownTextKind) -> bool + Copy,
    ) -> bool {
        nodes.iter().any(|node| match node {
            MarkdownNode::Text(text) => matches_kind(text.kind()),
            MarkdownNode::Element(element) => contains_text_kind(element.children(), matches_kind),
        })
    }
}
