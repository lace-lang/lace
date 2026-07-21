//! Shared source-to-syntax construction for Lace compiler tests.
//!
//! # Problem and boundary
//!
//! [`SourceID`] is an index local to the
//! [`SourceManager`] that issued it. Parsing compiler components and user
//! modules under separate convenience managers can therefore create equal IDs
//! and spans for unrelated sources. Tests that exercise provenance must keep
//! one caller-owned manager and route every participating plain module through
//! [`parse_plain_module`].
//!
//! This crate is deliberately a front-end-only test boundary. It depends
//! downward on source storage, lexing, literate chunking, and concrete syntax;
//! it neither depends on semantic analysis nor chooses which source is a
//! kernel, prelude, or user module. It cannot grant compiler authority,
//! construct semantic environment inputs, or call a checker. Semantic clients
//! that consume these owned products must keep those role and checker-input
//! decisions visible at their call sites.
//!
//! # Ownership and failure contract
//!
//! A successful [`ParsedPlainModule`] owns every front-end product after source
//! storage: the lexed code block, its chunk classification, and the module CST.
//! Its IDs and spans remain meaningful only with the caller's original
//! `SourceManager`. The operation registers source text before lexing and never
//! rolls registration back, so both success and [`ParsePlainModuleError`]
//! preserve deterministic input order and the exact registered `SourceID`.
//!
//! This helper's plain-module contract excludes literate scrap definitions.
//! Accepting them here would silently parse only the module prefix without
//! performing document-level scrap resolution. Complex literate fixtures
//! instead register and process their sources directly through the same
//! caller-owned manager.
//!
//! # Construction strategy
//!
//! Construction first registers the input in the caller's identity domain,
//! then carries that exact source through lexing, chunking, and module parsing.
//! Successful construction returns all three front-end products together.
//! Rejected input retains both its registered source identity and the native
//! failure from the stage that rejected it. Keeping the manager outside this
//! result also lets a test combine ordinary modules with custom grammar or
//! document-level parsing without introducing a second identity domain.
//!

use std::error::Error;
use std::fmt;

use lace_lex::{lex_code_block, LexError, LexedCodeBlock};
use lace_literate::{chunk_code_block, CodeBlockChunks, TokenRange};
use lace_source::{BytePosition, SourceID, SourceManager, Span};
use lace_syntax::{parse_module_chunk, ModuleSyntax, ParseError};

/// Owned front-end products for one registered plain-module source.
///
/// Every retained span refers to [`Self::source_id`] and therefore to the
/// `SourceManager` passed to [`parse_plain_module`]. The value intentionally
/// does not clone or conceal that manager: callers remain responsible for
/// keeping all compiler-component and user products paired with the one source
/// identity domain they selected.
///
#[derive(Debug, Eq, PartialEq)]
pub struct ParsedPlainModule {
    source_id: SourceID,
    lexed_code_block: LexedCodeBlock,
    chunks: CodeBlockChunks,
    module: ModuleSyntax,
}

impl ParsedPlainModule {
    /// Returns the manager-local identity assigned to the registered source.
    ///
    pub fn source_id(&self) -> SourceID {
        self.source_id
    }

    /// Returns the complete source-backed lexical product.
    ///
    pub fn lexed_code_block(&self) -> &LexedCodeBlock {
        &self.lexed_code_block
    }

    /// Returns the chunk classification paired with the lexed token stream.
    ///
    pub fn chunks(&self) -> &CodeBlockChunks {
        &self.chunks
    }

    /// Returns the concrete syntax parsed from the complete plain module.
    ///
    pub fn module(&self) -> &ModuleSyntax {
        &self.module
    }
}

/// Structured failure while constructing one [`ParsedPlainModule`].
///
/// Every case retains the `SourceID` that was registered before front-end
/// processing began. Lexer and parser cases preserve their native structured
/// errors. The scrap-definition case is owned here because accepting that
/// chunk shape would violate this helper's complete-plain-module contract.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParsePlainModuleError {
    /// Lexing rejected the newly registered source text.
    ///
    Lex {
        /// The exact manager-local identity retained despite the failure.
        ///
        source_id: SourceID,
        /// The structured lexer failure.
        ///
        source: LexError,
    },
    /// Literate scrap definitions require a document-level fixture instead.
    ///
    LiterateScrapDefinitions {
        /// The exact manager-local identity retained despite the failure.
        ///
        source_id: SourceID,
        /// The first definition introducer that violates the plain shape.
        ///
        first_definition_span: Span,
        /// The number of definition chunks found in the source.
        ///
        definition_count: usize,
    },
    /// Parsing rejected the lexically valid complete module.
    ///
    Parse {
        /// The exact manager-local identity retained despite the failure.
        ///
        source_id: SourceID,
        /// The structured parser failure.
        ///
        source: ParseError,
    },
}

impl ParsePlainModuleError {
    /// Returns the identity registered before the failing stage ran.
    ///
    pub fn source_id(&self) -> SourceID {
        match self {
            Self::Lex { source_id, .. }
            | Self::LiterateScrapDefinitions { source_id, .. }
            | Self::Parse { source_id, .. } => *source_id,
        }
    }
}

impl fmt::Display for ParsePlainModuleError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lex { source, .. } => write!(formatter, "failed to lex plain module: {source}"),
            Self::LiterateScrapDefinitions {
                definition_count, ..
            } => {
                let chunk_noun = if *definition_count == 1 {
                    "chunk"
                } else {
                    "chunks"
                };
                write!(
                    formatter,
                    "plain module contains {definition_count} literate scrap definition {chunk_noun}"
                )
            }
            Self::Parse { source, .. } => {
                write!(formatter, "failed to parse plain module: {source}")
            }
        }
    }
}

impl Error for ParsePlainModuleError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Lex { source, .. } => Some(source),
            Self::LiterateScrapDefinitions { .. } => None,
            Self::Parse { source, .. } => Some(source),
        }
    }
}

/// Registers, lexes, chunks, and parses one complete plain module.
///
/// Registration happens first and is never rolled back. Repeated calls with
/// the same manager therefore assign deterministic, distinct source IDs on
/// both success and failure. The returned products own no borrow of `sources`,
/// allowing callers to register the remaining compiler and user inputs before
/// they use all parsed modules together.
///
/// The function returns [`ParsePlainModuleError`] for malformed lexical or
/// syntactic input and for any literate scrap definition. Callers that need
/// Markdown blocks, scrap resolution, or grammar-specific definition parsing
/// should use the lower front-end crates directly with this same manager.
///
pub fn parse_plain_module(
    sources: &mut SourceManager,
    source_name: impl Into<String>,
    source_text: impl Into<String>,
) -> Result<ParsedPlainModule, ParsePlainModuleError> {
    // Registration precedes every fallible phase. This is what makes a failed
    // compiler component occupy the same deterministic identity sequence as a
    // successful one and lets its native diagnostic resolve through `sources`.
    //
    let source_id = sources.add_source(source_name, source_text);
    let source = sources
        .source(source_id)
        .expect("SourceManager must resolve the stable ID it just issued");
    let whole_source_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("a registered source must contain its own complete text range");

    let lexed_code_block = lex_code_block(source, whole_source_span)
        .map_err(|source| ParsePlainModuleError::Lex { source_id, source })?;
    let chunks = chunk_code_block(&lexed_code_block);

    // Chunking is not ceremonial here. A definition introducer partitions the
    // token stream, so parsing only `module_chunk()` would report success while
    // silently abandoning source that needs document-level resolution.
    //
    if let Some(first_definition) = chunks.scrap_definitions().first() {
        let first_definition_span = lexed_code_block.tokens()
            [first_definition.introduction_token_index()]
        .raw_token()
        .span();
        return Err(ParsePlainModuleError::LiterateScrapDefinitions {
            source_id,
            first_definition_span,
            definition_count: chunks.scrap_definitions().len(),
        });
    }

    let module_range = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));
    let module = parse_module_chunk(&lexed_code_block, module_range)
        .map_err(|source| ParsePlainModuleError::Parse { source_id, source })?;

    Ok(ParsedPlainModule {
        source_id,
        lexed_code_block,
        chunks,
        module,
    })
}
