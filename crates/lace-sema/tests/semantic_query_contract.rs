//! Public contracts for memoized callable facts in a checked program.
//!
//! A checked program preserves the semantic database that justified its HIR.
//! Clients can therefore inspect one immutable record for each demanded query,
//! including the exact declaration reference used as its key, the facts it
//! depended on, and diagnostics owned by that query.

use lace_literate::TokenRange;
use lace_sema::{check_module, CheckedProgram, DeclRef, NameLookup, SemanticFact, SemanticQuery};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn checked_program_preserves_one_callable_signature_record_per_declaration() {
    let module = parse_module(
        "func zero() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func identity(value: Int32) -> Int32\n\
         {\n\
             return 1\n\
         }\n",
    );

    let checked = check_module(&module).expect("both functions should pass semantic analysis");
    let zero = unique_declaration_named(&checked, "zero");
    let identity = unique_declaration_named(&checked, "identity");
    let database = checked.semantic_database();

    let zero_query = SemanticQuery::CallableSignature(zero);
    let zero_record = database
        .record(zero_query)
        .expect("checking should preserve the `zero` signature query");
    let repeated_zero_record = database
        .record(zero_query)
        .expect("a repeated lookup should find the same memoized query");
    assert!(std::ptr::eq(zero_record, repeated_zero_record));
    assert_eq!(zero_record.query(), zero_query);
    assert!(zero_record.dependencies().is_empty());
    assert!(zero_record.diagnostics().is_empty());

    let SemanticFact::CallableSignature(zero_signature) = zero_record.fact() else {
        panic!("the callable-signature query should preserve a callable-signature fact");
    };
    assert!(zero_signature.parameter_types().is_empty());
    assert_eq!(zero_signature.return_type(), checked.types().int32());

    let identity_query = SemanticQuery::CallableSignature(identity);
    let identity_record = database
        .record(identity_query)
        .expect("checking should preserve the `identity` signature query");
    assert!(!std::ptr::eq(zero_record, identity_record));
    assert_eq!(identity_record.query(), identity_query);
    assert!(identity_record.dependencies().is_empty());
    assert!(identity_record.diagnostics().is_empty());

    let SemanticFact::CallableSignature(identity_signature) = identity_record.fact() else {
        panic!("the callable-signature query should preserve a callable-signature fact");
    };
    assert_eq!(
        identity_signature.parameter_types(),
        &[checked.types().int32()]
    );
    assert_eq!(identity_signature.return_type(), checked.types().int32());
}

#[test]
fn callable_signature_records_use_the_complete_declaration_reference_as_their_key() {
    let module = parse_module(
        "func answer() -> Int32\n\
         {\n\
             return 42\n\
         }\n",
    );

    let checked = check_module(&module).expect("the function should pass semantic analysis");
    let declaration = unique_declaration_named(&checked, "answer");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("checking should preserve the callable-signature query");

    let SemanticQuery::CallableSignature(recorded_declaration) = record.query() else {
        panic!("the record should retain a callable-signature query key");
    };
    assert_eq!(recorded_declaration, declaration);
    assert_eq!(
        recorded_declaration.substitutions(),
        declaration.substitutions(),
        "the query key must retain the declaration's specialization environment"
    );
}

#[test]
fn redeclaration_validation_depends_on_same_scope_signatures_in_indexing_order() {
    let module = parse_module(
        "func before() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func choose() -> Int32\n\
         {\n\
             return 1\n\
         }\n\
         func choose(value: Int32) -> Int32\n\
         {\n\
             return 2\n\
         }\n\
         func after(value: Int32) -> Int32\n\
         {\n\
             return 3\n\
         }\n",
    );

    let checked = check_module(&module).expect("distinct overloads should not be redeclarations");
    let before = unique_declaration_named(&checked, "before");
    let choose = overloaded_declarations_named(&checked, "choose");
    let after = unique_declaration_named(&checked, "after");
    let validation_query = SemanticQuery::RedeclarationValidation(checked.module_scope());
    let validation_record = checked
        .semantic_database()
        .record(validation_query)
        .expect("checking should preserve module-scope redeclaration validation");

    assert_eq!(validation_record.query(), validation_query);
    assert_eq!(
        validation_record.dependencies(),
        &[
            SemanticQuery::CallableSignature(before),
            SemanticQuery::CallableSignature(choose[0]),
            SemanticQuery::CallableSignature(choose[1]),
            SemanticQuery::CallableSignature(after),
        ]
    );
    assert!(
        validation_record.diagnostics().is_empty(),
        "different callable signatures should remain valid overloads"
    );
    assert!(matches!(
        validation_record.fact(),
        SemanticFact::RedeclarationValidation(_)
    ));
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn overloaded_declarations_named(program: &CheckedProgram, name: &str) -> Vec<DeclRef> {
    let NameLookup::Overloaded(overloads) =
        program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to an overload set");
    };

    overloads
        .candidates()
        .iter()
        .map(|candidate| candidate.declaration())
        .collect()
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("semantic-query-contract.lace", text);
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
