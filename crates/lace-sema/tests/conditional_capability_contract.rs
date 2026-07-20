//! Semantic capability boundary for parsed conditional syntax.
//!
//! Syntax later implementation deliberately lands before conditional checking (later implementation).
//! Until that later increment replaces this boundary, semantic checking must
//! reject the preserved statement explicitly rather than treating `if` as an
//! unresolved name or allowing partially checked control flow into HIR.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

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
