//! Public contracts for checked function bodies as semantic query roots.
//!
//! Program checking demands every indexed function body, but a body may depend
//! only on declaration-level knowledge about another function.  In particular,
//! a call requests the callee's signature rather than its checked body.  That
//! dependency boundary lets direct and mutual recursion terminate without
//! forming cycles between checked-function queries.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, DeclRef, HIRDeclaration, HIRFunction, NameLookup, SemanticFact,
    SemanticFactRecord, SemanticQuery,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn program_checking_preserves_one_checked_function_root_for_every_function() {
    let module = parse_module(
        "func first() -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func second(value: Int32) -> Int32\n\
         {\n\
             return 1\n\
         }\n",
    );

    let checked = check_module(&module).expect("both functions should pass semantic analysis");
    let redeclarations = SemanticQuery::RedeclarationValidation(checked.module_scope());

    for name in ["first", "second"] {
        let declaration = unique_declaration_named(&checked, name);
        let query = SemanticQuery::CheckedFunction(declaration.content());
        let record = checked
            .semantic_database()
            .record(query)
            .unwrap_or_else(|| panic!("`{name}` should be demanded as a program root"));
        let repeated_record = checked
            .semantic_database()
            .record(query)
            .expect("a repeated observation should find the memoized body query");

        assert!(std::ptr::eq(record, repeated_record));
        assert_eq!(record.query(), query);
        assert_eq!(
            record.dependencies(),
            &[
                redeclarations,
                SemanticQuery::CallableSignature(declaration),
            ],
            "a body root should establish scope validity before reading its own signature"
        );
        assert!(record.diagnostics().is_empty());

        let SemanticFact::CheckedFunction(Some(queried_function)) = record.fact() else {
            panic!("a valid function root should preserve checked HIR");
        };
        assert_eq!(queried_function.declaration(), declaration);
        assert_eq!(queried_function.name(), name);
        assert_eq!(checked_function_named(&checked, name), queried_function);
    }
}

#[test]
fn one_unspecialized_inner_query_owns_a_generic_body_and_depends_on_its_signature() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let checked = check_module(&module).expect("identity should check under rigid T");
    let outer = unique_declaration_named(&checked, "identity");
    let [HIRDeclaration::Generic(generic)] = checked.modules()[0].declarations() else {
        panic!("identity should have an explicit generic wrapper");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain one inner function");
    };
    let inner = function.declaration();
    let query = SemanticQuery::CheckedFunction(inner.content());
    let record = checked
        .semantic_database()
        .record(query)
        .expect("program checking should demand the unspecialized inner body once");

    assert_eq!(
        record.dependencies(),
        &[
            SemanticQuery::RedeclarationValidation(checked.module_scope()),
            SemanticQuery::GenericSignature(outer),
            SemanticQuery::CallableSignature(inner),
        ],
        "a generic body should consume the telescope and the separate inner callable signature"
    );
    assert!(std::ptr::eq(
        record,
        checked.semantic_database().record(query).unwrap()
    ));
    let SemanticFact::CheckedFunction(Some(queried_function)) = record.fact() else {
        panic!("the one inner body query should retain checked function HIR");
    };
    assert_eq!(queried_function, function);

    assert!(
        checked
            .semantic_database()
            .record(SemanticQuery::CheckedFunction(outer.content()))
            .is_none(),
        "the generic wrapper is not a second body-checking root"
    );
    let callable_record = checked
        .semantic_database()
        .record(SemanticQuery::CallableSignature(inner))
        .expect("the inner callable should retain its own signature fact");
    assert_eq!(
        callable_record.dependencies(),
        &[SemanticQuery::GenericSignature(outer)],
        "checking the inner callable should first establish its enclosing telescope",
    );
    // `CheckedFunction` accepts only `DeclContentID`, not a substituted
    // `DeclRef`; the public query shape therefore excludes per-specialization
    // body checks in addition to the concrete observations above.
}

#[test]
fn poisoned_parameter_references_do_not_create_return_mismatch_cascades() {
    for text in [
        "func ordinary(value: Missing) -> Int32 { return value }\n",
        "func generic<T: Missing>() -> Int32 { return T }\n",
        "func generic<T>(value: Missing) -> T { return value }\n",
        "func generic<T>(value: T) -> Missing { return value }\n",
    ] {
        let module = parse_module(text);
        let error = check_module(&module).expect_err("Missing should remain the only root error");

        assert_eq!(error.diagnostics().len(), 1, "source: {text}");
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Missing`");
        assert_eq!(
            error.diagnostics()[0].primary().span().start().offset(),
            text.find("Missing").unwrap()
        );
    }
}

#[test]
fn a_forward_call_depends_on_the_callee_signature_but_not_its_body() {
    let module = parse_module(
        "func caller() -> Int32\n\
         {\n\
             return later()\n\
         }\n\
         func later() -> Int32\n\
         {\n\
             return 42\n\
         }\n",
    );

    let checked = check_module(&module).expect("a call may target a later declaration");
    let caller = unique_declaration_named(&checked, "caller");
    let later = unique_declaration_named(&checked, "later");
    let caller_record = checked_function_record(&checked, "caller");

    assert_eq!(
        caller_record.dependencies(),
        &[
            SemanticQuery::RedeclarationValidation(checked.module_scope()),
            SemanticQuery::CallableSignature(caller),
            SemanticQuery::CallableSignature(later),
        ]
    );
    assert!(!caller_record
        .dependencies()
        .contains(&SemanticQuery::CheckedFunction(later.content())));
}

#[test]
fn mutually_recursive_bodies_depend_only_on_each_others_signatures() {
    let module = parse_module(
        "func even() -> Int32\n\
         {\n\
             return odd()\n\
         }\n\
         func odd() -> Int32\n\
         {\n\
             return even()\n\
         }\n",
    );

    let checked = check_module(&module).expect("mutually recursive functions should check");
    let even = unique_declaration_named(&checked, "even");
    let odd = unique_declaration_named(&checked, "odd");
    let redeclarations = SemanticQuery::RedeclarationValidation(checked.module_scope());
    let even_record = checked_function_record(&checked, "even");
    let odd_record = checked_function_record(&checked, "odd");

    assert_eq!(
        even_record.dependencies(),
        &[
            redeclarations,
            SemanticQuery::CallableSignature(even),
            SemanticQuery::CallableSignature(odd),
        ]
    );
    assert_eq!(
        odd_record.dependencies(),
        &[
            redeclarations,
            SemanticQuery::CallableSignature(odd),
            SemanticQuery::CallableSignature(even),
        ]
    );
    assert!(!even_record
        .dependencies()
        .contains(&SemanticQuery::CheckedFunction(odd.content())));
    assert!(!odd_record
        .dependencies()
        .contains(&SemanticQuery::CheckedFunction(even.content())));
}

#[test]
fn direct_recursion_deduplicates_its_own_signature_dependency() {
    let module = parse_module(
        "func recurse() -> Int32\n\
         {\n\
             return recurse()\n\
         }\n",
    );

    let checked = check_module(&module).expect("a directly recursive function should check");
    let recurse = unique_declaration_named(&checked, "recurse");
    let record = checked_function_record(&checked, "recurse");

    assert_eq!(
        record.dependencies(),
        &[
            SemanticQuery::RedeclarationValidation(checked.module_scope()),
            SemanticQuery::CallableSignature(recurse),
        ],
        "the recursive call should reuse the body's existing signature dependency"
    );
    assert!(!record
        .dependencies()
        .contains(&SemanticQuery::CheckedFunction(recurse.content())));
}

fn checked_function_record<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program SemanticFactRecord {
    let function = checked_function_named(program, name);
    let query = SemanticQuery::CheckedFunction(function.declaration().content());

    program
        .semantic_database()
        .record(query)
        .unwrap_or_else(|| panic!("checking should preserve the `{name}` body query"))
}

fn checked_function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .find_map(|declaration| checked_function_in_declaration(declaration, expected_name))
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn checked_function_in_declaration<'program>(
    declaration: &'program HIRDeclaration,
    expected_name: &str,
) -> Option<&'program HIRFunction> {
    match declaration {
        HIRDeclaration::Function(function) if function.name() == expected_name => Some(function),
        HIRDeclaration::Function(_) => None,
        HIRDeclaration::Generic(generic) => {
            checked_function_in_declaration(generic.inner_declaration(), expected_name)
        }
    }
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
    let source_id = sources.add_source("checked-function-query-contract.lace", text);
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
