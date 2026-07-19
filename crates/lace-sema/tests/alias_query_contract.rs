//! Public contracts for transparent alias evaluation and query provenance.
//!
//! Alias declarations bind ordinary expressions to compile-time type values.
//! Their values are semantic facts rather than nominal HIR types: clients see
//! stable alias declaration references and dependency records, while checked
//! function signatures contain the canonical type reached through the alias.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, CheckedTypeTerm, DeclContentKind, DeclOrigin, DeclRef,
    HIRDeclaration, IndexedSyntaxKind, NameLookup, SemanticFact, SemanticQuery,
    SemanticQueryCyclePolicy,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn forward_alias_chains_canonicalize_function_signatures() {
    let module = parse_module(
        "alias PublicNumber = BackingNumber\n\
         func accept(value: PublicNumber) -> PublicNumber\n\
         {\n\
             return 0\n\
         }\n\
         alias BackingNumber = Int32\n",
    );

    let checked = check_module(&module).expect("forward aliases should resolve by identity");
    let public_number = unique_declaration_named(&checked, "PublicNumber");
    let backing_number = unique_declaration_named(&checked, "BackingNumber");
    let accept = unique_declaration_named(&checked, "accept");
    let database = checked.semantic_database();

    let public_content = checked
        .declarations()
        .content(public_number.content())
        .expect("the public alias should have indexed content");
    assert!(matches!(public_content.kind(), DeclContentKind::Alias(_)));
    let public_binding = checked
        .declarations()
        .binding(public_content.binding())
        .expect("the alias content should belong to one logical binding");
    assert_eq!(public_binding.outermost_content(), public_number.content());
    let DeclOrigin::Source(public_syntax_id) = public_binding.origin() else {
        panic!("the public alias should retain its source syntax identity");
    };
    assert_eq!(
        checked
            .declarations()
            .syntax(public_syntax_id)
            .expect("the alias syntax identity should resolve")
            .kind(),
        IndexedSyntaxKind::AliasDeclaration
    );

    let public_query = SemanticQuery::AliasValue(public_number);
    assert_eq!(
        public_query.cycle_policy(),
        SemanticQueryCyclePolicy::Reject
    );
    let public_record = database
        .record(public_query)
        .expect("the public alias should retain a value fact");
    assert_eq!(public_record.query(), public_query);
    assert_eq!(
        public_record.dependencies(),
        &[SemanticQuery::AliasValue(backing_number)]
    );
    assert_type_value(public_record.fact(), checked.types().int32());

    let backing_record = database
        .record(SemanticQuery::AliasValue(backing_number))
        .expect("the later alias should be evaluated on demand");
    assert!(backing_record.dependencies().is_empty());
    assert_type_value(backing_record.fact(), checked.types().int32());

    let signature_record = database
        .record(SemanticQuery::CallableSignature(accept))
        .expect("the function should retain a callable signature fact");
    assert_eq!(
        signature_record.dependencies(),
        &[SemanticQuery::AliasValue(public_number)]
    );
    let SemanticFact::CallableSignature(signature) = signature_record.fact() else {
        panic!("the callable query should preserve its signature");
    };
    assert_eq!(signature.parameter_types(), &[checked.types().int32()]);
    assert_eq!(signature.return_type(), checked.types().int32());

    let Some(HIRDeclaration::Function(function)) = checked.modules()[0].declarations().first()
    else {
        panic!("the checked alias user should remain an ordinary function");
    };
    assert_eq!(
        function.parameters()[0].checked_type(),
        checked.types().int32()
    );
    assert_eq!(function.return_type(), checked.types().int32());
}

#[test]
fn an_unused_alias_is_still_a_semantic_root() {
    let module = parse_module(
        "func main() -> Int32 { return 0 }\n\
         alias Unused = Int32\n",
    );

    let checked = check_module(&module).expect("the unused valid alias should check");
    let unused = unique_declaration_named(&checked, "Unused");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::AliasValue(unused))
        .expect("every alias should be demanded as a program root");

    assert!(record.dependencies().is_empty());
    assert_type_value(record.fact(), checked.types().int32());
}

#[test]
fn recursive_aliases_produce_one_deterministic_closed_path() {
    let module = parse_module(
        "alias First = Second\n\
         alias Second = First\n",
    );

    let error = check_module(&module).expect_err("transparent aliases cannot be recursive");
    let [diagnostic] = error.diagnostics() else {
        panic!("one alias cycle should produce exactly one diagnostic");
    };

    assert_eq!(diagnostic.message(), "recursive alias definition");
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message() == "alias cycle: First -> Second -> First"));
    assert!(!diagnostic.message().contains("unknown"));
}

#[test]
fn a_missing_alias_target_is_not_reported_as_a_cycle() {
    let module = parse_module("alias Result = Missing\n");

    let error = check_module(&module).expect_err("the target should be declared");
    let [diagnostic] = error.diagnostics() else {
        panic!("one missing target should produce exactly one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "unknown name `Missing` in alias value"
    );
    assert!(diagnostic
        .notes()
        .iter()
        .all(|note| !note.message().contains("cycle")));
}

#[test]
fn a_resolved_function_cannot_be_used_as_an_alias_type_value() {
    let module = parse_module(
        "func helper() -> Int32 { return 0 }\n\
         alias Wrong = helper\n",
    );

    let error = check_module(&module).expect_err("a function is not a type value");
    let [diagnostic] = error.diagnostics() else {
        panic!("one category error should produce exactly one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "alias value `helper` does not denote a type"
    );
    assert!(!diagnostic.message().contains("unknown"));
}

#[test]
fn unsupported_alias_expressions_are_rejected_after_parsing() {
    let module = parse_module("alias Number = make_type()\n");

    let error = check_module(&module)
        .expect_err("the first evaluator should reject an unsupported call expression");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported expression should produce exactly one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "alias `Number` uses a compile-time expression the prototype cannot evaluate yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "the initial alias evaluator accepts only identifier expressions"
    );
}

#[test]
fn alias_annotations_wait_for_contextual_compile_time_checking() {
    let module = parse_module("alias Number: Type = Int32\n");

    let error = check_module(&module)
        .expect_err("the first evaluator should reject contextual annotations explicitly");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported annotation should produce exactly one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "alias type annotations are not supported by the prototype evaluator"
    );
}

#[test]
fn transparent_aliases_do_not_hide_duplicate_callable_signatures() {
    let module = parse_module(
        "alias Number = Int32\n\
         func choose(value: Number) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return 1 }\n",
    );

    let error = check_module(&module)
        .expect_err("alias and underlying types should form the same callable signature");
    let [diagnostic] = error.diagnostics() else {
        panic!("one transparent duplicate should produce exactly one diagnostic");
    };

    assert_eq!(diagnostic.message(), "duplicate declaration `choose`");
}

fn assert_type_value(fact: &SemanticFact, expected: CheckedTypeTerm) {
    let SemanticFact::AliasValue(term) = fact else {
        panic!("the alias query should preserve a compile-time term");
    };
    assert_eq!(term, &expected.as_compile_time_term());
    assert_eq!(term.as_type_value(), Some(expected.type_id()));
    assert!(!term.contains_error());
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("alias-query-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module")
}
