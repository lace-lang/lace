//! Semantic capability boundaries for newly preserved protocol-first syntax.
//!
//! The CST admits this surface before protocol propositions and conformance
//! evidence exist in HIR. These tests ensure that semantic analysis reports
//! that staged implementation boundary instead of ignoring valid syntax or
//! mistaking an unsupported node for an established invariant.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn interface_and_implementation_declarations_report_their_capability_boundaries() {
    let interface = parse_module("interface Printable { func print(this) }\n");
    let interface_error =
        check_module(&interface).expect_err("protocol propositions are not elaborated yet");
    let [interface_diagnostic] = interface_error.diagnostics() else {
        panic!("one interface declaration should produce one focused diagnostic");
    };
    assert_eq!(
        interface_diagnostic.message(),
        "interface semantic checking is not implemented yet"
    );

    let implementation = parse_module(
        "implement Printable for Int32 {\n\
             func print(this) -> Int32 { return 0 }\n\
         }\n",
    );
    let implementation_error = check_module(&implementation)
        .expect_err("conformance implementations are not elaborated yet");
    let [implementation_diagnostic] = implementation_error.diagnostics() else {
        panic!("one implementation declaration should produce one focused diagnostic");
    };
    assert_eq!(
        implementation_diagnostic.message(),
        "implementation semantic checking is not implemented yet"
    );
    assert_eq!(
        implementation_diagnostic.primary().message(),
        "the implementation and its direct members are indexed, but target and direct-member semantic checking are not available yet"
    );

    let plain_implementation = parse_module("implement Int32 {}\n");
    let plain_implementation_error = check_module(&plain_implementation)
        .expect_err("plain implementation targets are not elaborated yet");
    let [plain_implementation_diagnostic] = plain_implementation_error.diagnostics() else {
        panic!("one plain implementation should produce one focused diagnostic");
    };
    assert_eq!(
        plain_implementation_diagnostic.primary().message(),
        "the implementation and its direct members are indexed, but target and direct-member semantic checking are not available yet"
    );
}

#[test]
fn an_indexed_interface_cannot_enter_a_function_only_signature_query() {
    let module = parse_module(
        "interface Printable { func print(this) }\n\
         func main() -> Int32 { return Printable() }\n",
    );

    let error = check_module(&module)
        .expect_err("an interface constructor is not an ordinary callable generic");
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "interface semantic checking is not implemented yet"
    }));
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "`Printable` is not a directly callable function"
    }));
}

#[test]
fn a_requirement_cannot_shadow_the_synthesized_interface_subject() {
    let module = parse_module(
        "interface Broken {\n\
             func convert<This: Type>(value: This) -> This\n\
         }\n",
    );

    let error = check_module(&module).expect_err("`This` is reserved throughout an interface");
    let [diagnostic] = error.diagnostics() else {
        panic!("reserved `This` should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "interface cannot shadow synthesized `This`"
    );
}

#[test]
fn contextual_some_reports_a_semantic_capability_boundary() {
    let module = parse_module(
        "func inspect(value: some Printable) -> Int32 {\n\
             return 0\n\
         }\n",
    );

    let error = check_module(&module).expect_err("opaque interface types are not checked yet");
    assert!(
        error
            .diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.message()
                == "`some` interface types are not implemented yet")
    );
}

#[test]
fn elided_this_and_where_constraints_are_not_silently_accepted_in_functions() {
    let module = parse_module(
        "func inspect<T: Type>(this) -> Int32\n\
             where T: Printable\n\
         { return 0 }\n",
    );

    let error = check_module(&module)
        .expect_err("neither contextual feature has semantic support in ordinary functions");
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message()
            == "an elided `this` type requires an interface or implementation context"
    }));
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "function `where` constraints are not checked yet"
    }));
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("protocol-capability.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
