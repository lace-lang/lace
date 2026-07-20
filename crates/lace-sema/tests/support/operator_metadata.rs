//! Shared source construction for black-box operator-metadata contracts.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

/// Adds and parses one complete module while preserving a caller-owned source
/// manager for fixtures that need distinct source identities.
pub fn parse_module(
    sources: &mut SourceManager,
    source_name: impl Into<String>,
    text: &str,
) -> ModuleSyntax {
    let source_id = sources.add_source(source_name, text);
    let source = sources
        .source(source_id)
        .expect("a newly added operator fixture source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete operator fixture should form one source span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span)
        .expect("operator metadata contract source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("operator metadata contract source should parse")
}
