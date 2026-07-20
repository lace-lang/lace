//! Semantic guardrails for source forms that remain beyond runtime checking.
//!
//! Unique direct calls match labels semantically. When written or candidate
//! labels require label-aware viability, overload and generic candidates still
//! stop before candidate-local inference. Runtime evaluation of a function-type
//! expression remains a separate capability. Checking rejects those deferred
//! operations explicitly rather than publishing erased meaning.
//!

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn overloaded_and_generic_calls_share_the_labeled_contract_boundary() {
    for (text, primary_source) in [
        (
            "func select(left value: Int32) -> Int32 { return value }\n\
             func select(right value: Int32) -> Int32 { return value }\n\
             func main() -> Int32 { return select(0) }\n",
            "select",
        ),
        (
            "func identity<T>(using value: T) -> T { return value }\n\
             func main() -> Int32 { return identity<Int32>(0) }\n",
            "identity",
        ),
        (
            "func identity<T>(using value: T) -> T { return value }\n\
             func main() -> Int32 { return identity(0) }\n",
            "identity",
        ),
    ] {
        assert_single_capability_diagnostic(
            text,
            "external argument labels are not matched yet",
            "this callable contract uses external labels, but call matching is not available yet",
            primary_source,
        );
    }
}

#[test]
fn written_labels_cannot_bypass_deferred_candidate_matching() {
    for text in [
        "func select(value: Int32) -> Int32 { return value }\n\
         func select(value: Bool) -> Bool { return value }\n\
         func main() -> Int32 { return select(in: 0) }\n",
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity(in: 0) }\n",
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity<Int32>(in: 0) }\n",
    ] {
        assert_single_capability_diagnostic(
            text,
            "external argument labels are not matched yet",
            "the parser preserves this label, but call matching is not available yet",
            "in",
        );
    }
}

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

/// Requires one deferred semantic surface to emit its focused boundary error.
///
fn assert_single_capability_diagnostic(
    text: &str,
    message: &str,
    primary: &str,
    primary_source: &str,
) {
    let module = parse_module(text);
    let error = check_module(&module).expect_err("the accepted syntax is not semantic yet");
    let [diagnostic] = error.diagnostics() else {
        panic!("the capability boundary should emit one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary);
    let primary_start = text
        .rfind(primary_source)
        .expect("the fixture should contain the expected primary source");
    assert_eq!(diagnostic.primary().span().start().offset(), primary_start);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        primary_start + primary_source.len(),
    );
}

/// Parses one ordinary module chunk for capability-boundary checking.
///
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
