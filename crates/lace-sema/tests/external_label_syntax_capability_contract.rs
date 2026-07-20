//! Semantic guardrails for syntax accepted ahead of external-label matching.
//!
//! The syntax layer preserves labels and function types in source-exact records.
//! The semantic representations exercised here cannot encode labels or function
//! types, so checking rejects them at explicit boundaries. Treating a labeled
//! call as positional, or a function type as an ordinary call, would publish a
//! plausible but incorrect program meaning.
//!

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn declaration_labels_stop_at_the_callable_signature_boundary() {
    assert_single_capability_diagnostic(
        "func classify(in value: Int32) {}\n",
        "external argument labels are not checked yet",
        "the parser preserves this label, but callable signature semantics are not available yet",
    );
}

#[test]
fn call_labels_are_never_silently_treated_as_positional() {
    assert_single_capability_diagnostic(
        "func consume(value: Int32) {}\n\
         func main() { consume(in: 0) }\n",
        "external argument labels are not matched yet",
        "the parser preserves this label, but call matching is not available yet",
    );
}

#[test]
fn function_types_stop_at_the_semantic_type_boundary() {
    assert_single_capability_diagnostic(
        "func apply(callback: Func (in: Int32) -> Unit) {}\n",
        "function types are not checked yet",
        "the parser preserves this function type, but semantic type identity is not available yet",
    );
}

#[test]
fn function_types_stop_at_the_semantic_value_boundary() {
    assert_single_capability_diagnostic(
        "func main() { Func (in: Int32) -> Unit; }\n",
        "function-type values are not checked yet",
        "the parser preserves this function type, but semantic type identity is not available yet",
    );
}

fn assert_single_capability_diagnostic(text: &str, message: &str, primary: &str) {
    let module = parse_module(text);
    let error = check_module(&module).expect_err("the accepted syntax is not semantic yet");
    let [diagnostic] = error.diagnostics() else {
        panic!("the capability boundary should emit one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("external-label-capability.lace", text);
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
