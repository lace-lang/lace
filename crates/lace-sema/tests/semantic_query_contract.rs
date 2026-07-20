//! Public contracts for memoized callable facts in a checked program.
//!
//! A checked program preserves the semantic database that justified its HIR.
//! Clients can therefore inspect one immutable record for each demanded query,
//! including the exact declaration reference used as its key, the facts it
//! depended on, and diagnostics owned by that query.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, DeclRef, HIRDeclaration, HIRExpression, HIRStatement, NameLookup,
    SemanticFact, SemanticQuery, TypeConvertibilityWitness,
};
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
    assert!(zero_signature.parameters().is_empty());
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
        identity_signature.parameters()[0].checked_type(),
        checked.types().int32()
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
fn generic_telescope_and_inner_callable_are_separate_semantic_facts() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let checked = check_module(&module).expect("identity should check under its rigid parameter");
    let outer = unique_declaration_named(&checked, "identity");
    let [HIRDeclaration::Generic(generic)] = checked.modules()[0].declarations() else {
        panic!("identity should retain one generic HIR wrapper");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("identity's generic wrapper should contain its function body");
    };
    let inner = function.declaration();
    let database = checked.semantic_database();

    let generic_query = SemanticQuery::GenericSignature(outer);
    let generic_record = database
        .record(generic_query)
        .expect("checking should preserve the generic telescope fact");
    assert!(
        generic_record.dependencies().is_empty(),
        "checking a telescope must not demand the wrapped callable"
    );
    assert!(generic_record.diagnostics().is_empty());
    let SemanticFact::GenericSignature(generic_signature) = generic_record.fact() else {
        panic!("the outer query should retain generic-signature knowledge");
    };
    assert_eq!(generic_signature.declaration(), outer);
    assert_eq!(generic_signature.inner_declaration(), inner);
    assert_eq!(generic_signature.parameters().len(), 1);

    let callable_query = SemanticQuery::CallableSignature(inner);
    let callable_record = database
        .record(callable_query)
        .expect("the wrapped function should retain a separate callable fact");
    assert_eq!(callable_record.dependencies(), &[generic_query]);
    assert!(callable_record.diagnostics().is_empty());
    let SemanticFact::CallableSignature(callable_signature) = callable_record.fact() else {
        panic!("the inner query should retain callable-signature knowledge");
    };
    let symbolic_type = generic_signature.parameters()[0]
        .type_term()
        .expect("T should denote one rigid type");
    assert_eq!(
        callable_signature.parameters()[0].checked_type(),
        symbolic_type
    );
    assert_eq!(callable_signature.return_type(), symbolic_type);
}

#[test]
fn specialized_callable_signature_instantiates_one_parametric_body() {
    let module = parse_module(
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return identity<Int32>(0) }\n",
    );
    let checked = check_module(&module).expect("the explicit generic call should check");
    let identity = unique_declaration_named(&checked, "identity");
    let [HIRDeclaration::Generic(generic), HIRDeclaration::Function(main)] =
        checked.modules()[0].declarations()
    else {
        panic!("the module should retain generic identity followed by ordinary main");
    };
    let HIRDeclaration::Function(parametric_identity) = generic.inner_declaration() else {
        panic!("identity's generic wrapper should retain its one parametric body");
    };
    let [HIRStatement::Return(return_statement)] = main.body().statements() else {
        panic!("main should contain one return statement");
    };
    let HIRExpression::Call(call) = identity_coercion_operand(return_statement.expression()) else {
        panic!("main should return the explicitly specialized call");
    };
    let specialized = call.callee();
    let database = checked.semantic_database();

    assert_eq!(
        specialized.content(),
        parametric_identity.declaration().content(),
        "specialization selects the existing inner function content",
    );
    assert_ne!(
        specialized,
        parametric_identity.declaration(),
        "the call must retain its non-empty substitution environment",
    );

    let specialized_signature_query = SemanticQuery::CallableSignature(specialized);
    let specialized_signature_record = database
        .record(specialized_signature_query)
        .expect("checking the call should instantiate its callable signature");
    assert_eq!(
        specialized_signature_record.dependencies(),
        &[
            SemanticQuery::GenericSignature(identity),
            SemanticQuery::CallableSignature(parametric_identity.declaration()),
        ],
        "signature instantiation should consume the telescope and callable template, not its body",
    );
    let SemanticFact::CallableSignature(signature) = specialized_signature_record.fact() else {
        panic!("the specialized query should retain callable-signature knowledge");
    };
    assert_eq!(
        signature.parameters()[0].checked_type(),
        checked.types().int32()
    );
    assert_eq!(signature.return_type(), checked.types().int32());

    let parametric_body_query =
        SemanticQuery::CheckedFunction(parametric_identity.declaration().content());
    let body_from_template_content = database
        .record(parametric_body_query)
        .expect("program checking should retain the parametric body root");
    let body_from_specialized_content = database
        .record(SemanticQuery::CheckedFunction(specialized.content()))
        .expect("the specialized reference should resolve to that same content-keyed body root");
    assert!(std::ptr::eq(
        body_from_template_content,
        body_from_specialized_content,
    ));
    let SemanticFact::CheckedFunction(Some(queried_body)) = body_from_template_content.fact()
    else {
        panic!("the single body query should retain checked parametric HIR");
    };
    assert_eq!(queried_body, parametric_identity);
    assert_eq!(
        queried_body.declaration(),
        parametric_identity.declaration(),
        "body checking must not rewrite the parametric HIR for one specialization",
    );
    // The `CheckedFunction` query key accepts only `DeclContentID`. A
    // substitution-specific body query is therefore unrepresentable; the two
    // observations above reach the same memo through the shared inner content.
}

#[test]
fn a_cold_signature_query_inside_one_statement_restores_later_statement_inference() {
    let module = parse_module(
        "func identity<T>(value: T) -> T { return value }\n\
         func main() -> Int32 {\n\
             let _ = identity<Int32>(0)\n\
             return identity<Int32>(1)\n\
         }\n",
    );
    let checked = check_module(&module).expect("both statement islands should close");
    let identity = unique_declaration_named(&checked, "identity");
    let main = unique_declaration_named(&checked, "main");
    let [HIRDeclaration::Generic(generic), HIRDeclaration::Function(main_hir)] =
        checked.modules()[0].declarations()
    else {
        panic!("the module should retain identity followed by main");
    };
    let HIRDeclaration::Function(parametric_identity) = generic.inner_declaration() else {
        panic!("identity's generic wrapper should retain its one parametric body");
    };
    let [HIRStatement::Binding(wildcard), HIRStatement::Return(return_statement)] =
        main_hir.body().statements()
    else {
        panic!("main should retain both source statements");
    };
    assert!(wildcard.pattern().introduced_local().is_none());
    let HIRExpression::Call(first_call) = wildcard.initializer() else {
        panic!("the first statement should contain the specialized call");
    };
    let HIRExpression::Call(second_call) = identity_coercion_operand(return_statement.expression())
    else {
        panic!("the later statement should reuse the specialized call signature");
    };
    assert_eq!(first_call.callee(), second_call.callee());

    let specialized_query = SemanticQuery::CallableSignature(first_call.callee());
    let main_record = checked
        .semantic_database()
        .record(SemanticQuery::CheckedFunction(main.content()))
        .expect("main should retain its checked-function query");
    assert_eq!(
        main_record
            .dependencies()
            .iter()
            .filter(|dependency| **dependency == specialized_query)
            .count(),
        1,
        "the cold first demand and cached second demand form one dependency edge",
    );
    let specialized_record = checked
        .semantic_database()
        .record(specialized_query)
        .expect("the first statement should create the specialized signature fact");
    assert_eq!(
        specialized_record.dependencies(),
        &[
            SemanticQuery::GenericSignature(identity),
            SemanticQuery::CallableSignature(parametric_identity.declaration()),
        ]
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
    let SemanticFact::RedeclarationValidation(validation) = validation_record.fact() else {
        unreachable!("the fact kind was checked above")
    };
    assert!(validation.duplicate_contents().is_empty());
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn identity_coercion_operand(expression: &HIRExpression) -> &HIRExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("contextual checking should preserve explicit convertibility evidence");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("an unchanged contextual type should retain identity evidence");
    };

    assert_eq!(coercion.witness().source_type(), identity.type_term());
    assert_eq!(coercion.witness().destination_type(), identity.type_term());
    assert_eq!(coercion.checked_type(), identity.type_term());

    let operand = coercion.operand();
    assert_eq!(operand.checked_type(), identity.type_term());
    operand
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
