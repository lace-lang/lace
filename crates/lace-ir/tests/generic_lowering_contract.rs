//! Public contract for the temporary generic HIR-to-LIR capability boundary.
//!
//! Semantic analysis must preserve a well-formed generic declaration. Until
//! generic LIR and explicit monomorphization exist, lowering rejects the outer
//! wrapper once, rather than descending into symbolic types and producing
//! misleading secondary diagnostics or erasing the binder.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn generic_lowering_reports_one_deliberate_monomorphization_diagnostic() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let checked = lace_sema::check_module(&module)
        .expect("generic source should be valid before the LIR capability boundary");
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("generic lowering should wait for the explicit monomorphization path");

    assert_eq!(
        error.diagnostics().len(),
        1,
        "lowering must reject the wrapper without descending into symbolic internals"
    );
    assert_eq!(
        error.diagnostics()[0].message(),
        "generic declaration `identity` cannot be lowered until monomorphization is implemented"
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "generic HIR cannot cross the LIR boundary yet"
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("generic-lowering-contract.lace", text);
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
