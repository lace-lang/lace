//! Semantic capability boundaries for parsed Boolean and conditional syntax.
//!
//! Syntax later implementation deliberately lands before Boolean elaboration (later implementation) and
//! conditional checking (later implementation). Until those later increments replace this
//! boundary, semantic checking must reject the preserved syntax explicitly;
//! treating `true` or `if` as unresolved names would misrepresent the parser's
//! contract and obscure which compiler capability is actually missing.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn boolean_literals_report_the_boolean_elaboration_boundary() {
    let error = check_module(&parse_module("func truth() -> Unit { return true }\n"))
        .expect_err("Boolean elaboration remains a later capability");
    let [diagnostic] = error.diagnostics() else {
        panic!("one Boolean literal should produce exactly one capability diagnostic");
    };

    assert_eq!(diagnostic.message(), "Boolean literals are not checked yet");
    assert_eq!(
        diagnostic.primary().message(),
        "the parser preserves this literal, but Bool elaboration is not available yet"
    );
}

#[test]
fn statement_conditionals_report_the_conditional_checking_boundary() {
    let error = check_module(&parse_module("func choose() -> Unit { if true {} }\n"))
        .expect_err("conditional checking remains a later capability");
    let [diagnostic] = error.diagnostics() else {
        panic!("one statement conditional should produce exactly one capability diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "conditional statements are not checked yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the parser preserves this conditional, but semantic checking is not available yet"
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("conditional-capability-contract.lace", text);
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
