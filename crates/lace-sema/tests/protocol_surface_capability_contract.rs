//! Supported and deliberately deferred boundaries of protocol-first syntax.
//!
//! Interfaces and implementation declarations now produce checked protocol
//! and implementation facts. Existential and result-position opaque interface
//! types remain later capabilities. These tests keep that line visible:
//! accepted declarations must pass semantic analysis, while deferred uses must
//! fail at their precise boundary rather than reviving a declaration-wide
//! capability diagnostic.

use lace_literate::TokenRange;
use lace_sema::check_module;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn an_interface_is_checked_without_requiring_a_conformance() {
    let interface = parse_module("interface Printable { func print(this) }\n");
    let checked = check_module(&interface).expect("the protocol signature should be checked");

    assert_eq!(checked.protocols().constructor_count(), 1);
    assert_eq!(checked.protocols().proposition_count(), 0);
    assert_eq!(checked.protocols().witness_count(), 0);
}

#[test]
fn a_conformance_implementation_checks_its_header_requirement_and_body() {
    let implementation = parse_module(
        "interface Printable { func print(this) -> Int32 }\n\
         implement Printable for Int32 {\n\
             func print(this) -> Int32 { return 0 }\n\
         }\n",
    );
    let checked = check_module(&implementation)
        .expect("the exact direct member should complete the conformance template");

    assert_eq!(checked.protocols().constructor_count(), 1);
    assert_eq!(checked.protocols().proposition_count(), 1);
    assert_eq!(checked.declarations().implementation_bindings().len(), 1);
}

#[test]
fn a_plain_implementation_is_a_supported_semantic_root() {
    let implementation = parse_module(
        "implement Int32 {\n\
             func identity(this) -> Int32 { return this }\n\
         }\n",
    );
    let checked = check_module(&implementation)
        .expect("a plain implementation should check without conformance evidence");

    assert_eq!(checked.protocols().constructor_count(), 0);
    assert_eq!(checked.protocols().proposition_count(), 0);
    assert_eq!(checked.declarations().implementation_bindings().len(), 1);
}

#[test]
fn plain_implementation_member_namespaces_reject_duplicate_interfaces() {
    let module = parse_module(
        "implement Int32 {\n\
             interface Shared {}\n\
             interface Shared {}\n\
         }\n",
    );

    let error = check_module(&module)
        .expect_err("every implementation member namespace should be validated");
    let [diagnostic] = error.diagnostics() else {
        panic!("the duplicate nested interfaces should produce one declaration diagnostic")
    };

    assert_eq!(diagnostic.message(), "duplicate declaration `Shared`");
}

#[test]
fn invalid_member_groups_are_quarantined_before_nested_interface_checking() {
    let module = parse_module(
        "implement Int32 {\n\
             interface Shared<T: Missing> {}\n\
             func Shared() -> Int32 { return 0 }\n\
         }\n",
    );

    let error = check_module(&module)
        .expect_err("the mixed member group should fail before its declarations are checked");
    let [diagnostic] = error.diagnostics() else {
        panic!("the declaration collision should suppress the nested annotation cascade")
    };

    assert_eq!(diagnostic.message(), "duplicate declaration `Shared`");
}

#[test]
fn an_implementation_owned_alias_reports_its_capability_boundary() {
    let text = "implement Int32 { alias Broken = Missing }\n";
    let implementation = parse_module(text);

    let error = check_module(&implementation)
        .expect_err("implementation-owned aliases are not checked yet");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported alias should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "alias declarations inside implementations are not checked yet"
    );

    let alias_start = text
        .find("alias")
        .expect("the fixture should contain an alias");
    let alias_range = alias_start..alias_start + "alias".len();
    let primary = diagnostic.primary().span();
    assert!(primary.start().offset() <= alias_range.start);
    assert!(primary.end().offset() >= alias_range.end);
}

#[test]
fn a_checked_interface_cannot_enter_a_function_only_signature_query() {
    let module = parse_module(
        "interface Printable { func print(this) }\n\
         func main() -> Int32 { return Printable() }\n",
    );

    let error = check_module(&module)
        .expect_err("an interface constructor is not an ordinary callable generic");
    let [diagnostic] = error.diagnostics() else {
        panic!("the checked interface should leave only the invalid call diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "`Printable` is not a directly callable function"
    );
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
fn result_position_some_reports_a_semantic_capability_boundary() {
    let module = parse_module(
        "interface Printable {}\n\
         func make_printable() -> some Printable {\n\
             return 0\n\
         }\n",
    );

    let error = check_module(&module).expect_err("opaque result types are not checked yet");
    assert!(error
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "`some` result types are not implemented yet"));
}

#[test]
fn elided_this_is_not_silently_accepted_when_a_generic_where_clause_is_valid() {
    let module = parse_module(
        "interface Printable {}\n\
         func inspect<T: Type>(this) -> Int32\n\
             where T: Printable\n\
         { return 0 }\n",
    );

    let error = check_module(&module)
        .expect_err("an elided this parameter still requires a contextual declaration");
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message()
            == "an elided `this` type requires an interface or implementation context"
    }));
    assert!(!error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "callable `where` constraints are not checked yet"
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
