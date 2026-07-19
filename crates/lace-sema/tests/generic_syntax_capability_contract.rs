//! Semantic capability boundaries for newly accepted generic syntax.
//!
//! Explicit generic calls have their own source-to-specialization contract.
//! These tests retain the adjacent boundaries that remain deliberately
//! unsupported: generic applications in type annotations and inference of
//! omitted generic arguments.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn compound_annotation_is_rejected_at_its_semantic_capability_boundary() {
    let module = parse_module("func first(value: Array<3, Int32>) -> Int32 { return 0 }\n");
    let error = check_module(&module).expect_err("specialized types are not checked yet");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "generic applications in type annotations are not implemented yet"
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "generic applications in type annotations remain a later capability"
    );
}

#[test]
fn direct_generic_call_reports_the_inference_capability_boundary() {
    let module = parse_module(
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity(0) }\n",
    );
    let error = check_module(&module).expect_err("generic call inference is not checked yet");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "generic call inference for `identity` is not implemented yet"
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "the generic declaration is valid, but its arguments cannot be inferred yet"
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("generic-capability-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}
