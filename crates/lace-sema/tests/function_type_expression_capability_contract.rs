//! Semantic guardrail for function-type syntax outside a type position.
//!
//! Direct, overloaded, and generic calls all implement external-label matching.
//! Runtime evaluation of a function-type expression remains a separate
//! capability: checking rejects that operation explicitly rather than
//! publishing erased meaning.
//!

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn function_type_expressions_stop_at_the_runtime_value_boundary() {
    let module = parse_module("func main() { Func (in: Int32) -> Unit; }\n");
    let error = check_module(&module)
        .expect_err("a function-type expression cannot produce a runtime value");
    let [diagnostic] = error.diagnostics() else {
        panic!("the runtime-position boundary should emit one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "function-type expressions are only accepted in type positions"
    );
}

/// Parses one ordinary module chunk for capability-boundary checking.
///
fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("function-type-expression-capability.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
