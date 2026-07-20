//! Safe semantic boundary for source `while` accepted ahead of checked loops.
//!
//! The parser increment deliberately publishes no HIR loop before generic CFG
//! lowering is ready. Semantic dispatch must therefore reject the whole
//! concrete syntax node with one focused capability diagnostic instead of
//! panicking or checking a partial body whose meaning later phases could
//! misinterpret.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};

#[test]
fn parsed_while_stops_at_one_focused_semantic_capability_boundary() {
    let text = "func wait(condition: Bool) -> Int32 {\n\
                    while condition { missing = also_missing }\n\
                    return 0\n\
                }\n";
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("while-syntax-capability-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the while source should parse before semantic capability checking");
    let error = check_module(&module).expect_err("checked while HIR is deferred to later implementation");

    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported while should own one semantic diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "`while` is not implemented by semantic checking yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this loop cannot be checked or compiled yet"
    );
    let start = text.find("while").unwrap();
    assert_eq!(diagnostic.primary().span().start().offset(), start);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        start + "while".len()
    );
}
