//! Generic-LIR boundary contract for checked immutable local HIR.
//!
//! later implementation establishes local identity, places, and reads in semantic HIR;
//! later implementation owns their value-flow translation. The intermediate compiler
//! must report that missing lowering capability as a structured diagnostic,
//! never panic or silently discard a checked local program.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn checked_local_hir_reaches_a_structured_lowering_boundary() {
    let text = "func main() -> Int { let value = 7\nreturn value }\n";
    let checked = lace_sema::check_module(&parse_module(text))
        .expect("the inferred local should be valid semantic HIR");
    let error = lace_ir::lower_checked_program(&checked)
        .expect_err("immutable local value flow belongs to later implementation");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported lowering boundary should emit one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "immutable local value flow is not lowered yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "generic LIR support for local bindings belongs to later implementation"
    );
    let binding_start = text.find("let value = 7").unwrap();
    assert_eq!(diagnostic.primary().span().start().offset(), binding_start);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        binding_start + "let value = 7".len()
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("local-lowering-boundary-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the local-lowering fixture should parse")
}
