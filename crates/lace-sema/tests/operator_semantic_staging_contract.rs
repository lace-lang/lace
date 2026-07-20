//! Black-box contracts for the syntax-to-semantics operator staging boundary.
//!
//! Operator and precedence syntax reaches the parsed module before the
//! program-owned metadata store, provider closure, and precedence graph exist.
//! Semantic checking must reject that surface explicitly during this bounded
//! stage: a successful result that drops metadata, or that indexes an `infix
//! func` as an ordinary callable without its operator identity, would publish
//! false meaning to later phases. These diagnostics are the temporary honest
//! boundary that the complete metadata subsystem will replace.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn parsed_operator_declarations_and_definitions_cannot_disappear_into_successful_hir() {
    let source = "precedence Arithmetic { associativity: left }\n\
                  infix operator + : Arithmetic\n\
                  infix func +(left: Int32, right: Int32) -> Int32 { return left }\n";
    let error = check_module(&parse_module(source))
        .expect_err("parsed operator surface must not be silently discarded");
    let [precedence, operator, function] = error.diagnostics() else {
        panic!("each unsupported semantic form should receive one diagnostic");
    };

    assert_diagnostic(
        precedence,
        "precedence-group declarations are not semantically implemented yet",
        "semantic checking cannot index this `precedence` declaration",
        source.find("precedence").unwrap(),
        "precedence".len(),
    );
    assert_diagnostic(
        operator,
        "operator declarations are not semantically implemented yet",
        "semantic checking cannot index this `infix operator` declaration",
        source.find("infix operator").unwrap(),
        "infix".len(),
    );
    assert_diagnostic(
        function,
        "operator functions are not semantically implemented yet",
        "semantic checking cannot associate this `infix func` declaration with operator metadata",
        source.find("infix func").unwrap(),
        "infix".len(),
    );
}

#[test]
fn an_infix_interface_requirement_cannot_be_indexed_as_an_ordinary_requirement() {
    let source = "interface Addable\n\
                  {\n\
                      infix func +(left: This, right: This) -> This\n\
                  }\n";
    let error = check_module(&parse_module(source))
        .expect_err("an operator requirement needs operator metadata identity");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported operator requirement should receive one diagnostic");
    };

    assert_diagnostic(
        diagnostic,
        "operator functions are not semantically implemented yet",
        "semantic checking cannot associate this `infix func` requirement with operator metadata",
        source.find("infix func").unwrap(),
        "infix".len(),
    );
}

fn assert_diagnostic(
    diagnostic: &lace_diagnostics::Diagnostic,
    expected_message: &str,
    expected_label: &str,
    expected_start: usize,
    expected_len: usize,
) {
    assert_eq!(diagnostic.message(), expected_message);
    assert_eq!(diagnostic.primary().message(), expected_label);
    assert_eq!(diagnostic.primary().span().start().offset(), expected_start);
    assert_eq!(diagnostic.primary().span().len(), expected_len);
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("operator-semantic-staging-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("operator source should parse")
}
