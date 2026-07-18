//! Public contracts for indexed and checked generic declaration telescopes.
//!
//! Generic declarations expose a wrapper distinct from their inner callable,
//! while every compile-time binder remains one ordinary declaration with a
//! checked declared type. These tests exercise that architecture through the
//! public checked-program and semantic-query APIs.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeTerm, DeclContentKind, DeclOrigin, DeclRef,
    IndexedSyntaxKind, NameLookup, SemanticFact, SemanticQuery, TypeData,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn source_generic_function_has_one_binding_with_generic_outer_and_function_inner() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let checked = check_module(&module).expect("a generic signature should check");
    let generic_declaration = unique_declaration_named(&checked, "identity");
    let declarations = checked.declarations();
    let generic_content = declarations
        .content(generic_declaration.content())
        .expect("lookup should return indexed generic content");
    let DeclContentKind::Generic(generic) = generic_content.kind() else {
        panic!("lookup should expose the outer generic layer");
    };
    let binding = declarations
        .binding(generic_content.binding())
        .expect("the generic content should retain its logical binding");

    assert_eq!(binding.name(), "identity");
    assert_eq!(binding.outermost_content(), generic_declaration.content());
    assert_eq!(generic.parameters().len(), 1);

    let inner_content = declarations
        .content(generic.inner_content())
        .expect("the generic layer should navigate to its inner content");
    assert_eq!(inner_content.binding(), generic_content.binding());
    assert_eq!(
        inner_content.outer_content(),
        Some(generic_declaration.content())
    );
    assert!(matches!(inner_content.kind(), DeclContentKind::Function(_)));

    let parameter_binding = declarations
        .binding(generic.parameters()[0])
        .expect("the generic parameter should have stable binding identity");
    let parameter_content = declarations
        .content(parameter_binding.outermost_content())
        .expect("the generic parameter should have stable content identity");
    let DeclContentKind::GenericParameter(parameter) = parameter_content.kind() else {
        panic!("type and value binders should share generic-parameter content");
    };
    assert_eq!(parameter.generic_content(), generic_declaration.content());
    assert_eq!(parameter.ordinal(), 0);
    assert_eq!(parameter.annotation_scope(), checked.module_scope());
    assert_eq!(parameter_content.outer_content(), None);

    let DeclOrigin::Syntax(parameter_syntax_id) = parameter_content.origin() else {
        panic!("a source parameter should retain a source syntax origin");
    };
    let parameter_syntax = declarations
        .syntax(parameter_syntax_id)
        .expect("the parameter syntax identity should resolve");
    assert_eq!(parameter_syntax.kind(), IndexedSyntaxKind::GenericParameter);
    assert_eq!(
        parameter_syntax.origin().span(),
        parameter_binding.declaration_span().unwrap()
    );

    assert!(
        checked.modules()[0].functions().is_empty(),
        "generic HIR and body checking belong to the next semantic layer"
    );
}

#[test]
fn typed_parameters_form_one_ordered_dependent_telescope() {
    let module =
        parse_module("func dependent<T: Type, N: Int, V: T>(value: T) -> T { return value }\n");
    let checked = check_module(&module).expect("the dependent signature should check");
    let generic_declaration = unique_declaration_named(&checked, "dependent");
    let signature = generic_signature(&checked, generic_declaration);
    let [type_parameter, integer_parameter, dependent_value] = signature.parameters() else {
        panic!("the signature should retain all three generic parameters");
    };

    assert_eq!(
        type_parameter.declared_type(),
        checked.types().type_classifier()
    );
    assert_eq!(integer_parameter.declared_type(), checked.types().int());
    assert!(matches!(
        type_parameter.term(),
        CompileTimeTerm::RigidParameter(declaration)
            if declaration == type_parameter.declaration()
    ));
    assert!(matches!(
        integer_parameter.term(),
        CompileTimeTerm::RigidParameter(declaration)
            if declaration == integer_parameter.declaration()
    ));

    let symbolic_type = type_parameter
        .type_term()
        .expect("a parameter declared as Type should itself denote a type");
    assert_eq!(dependent_value.declared_type(), symbolic_type);
    assert!(integer_parameter.type_term().is_none());
    assert!(dependent_value.type_term().is_none());
    assert_eq!(
        checked.types().data(symbolic_type.type_id()),
        Some(TypeData::RigidParameterType(type_parameter.declaration()))
    );
    assert_eq!(format!("{}", checked.types().display(symbolic_type)), "T");

    assert_eq!(
        signature.callable_signature().parameter_types(),
        &[symbolic_type]
    );
    assert_eq!(signature.callable_signature().return_type(), symbolic_type);

    let outer_content = checked
        .declarations()
        .content(signature.declaration().content())
        .expect("the generic declaration should resolve");
    let inner_content = checked
        .declarations()
        .content(signature.inner_function().content())
        .expect("the inner function should resolve deliberately");
    assert_eq!(outer_content.binding(), inner_content.binding());
}

#[test]
fn omitted_annotation_elaborates_to_type_without_merging_parameter_identity() {
    let module = parse_module(
        "func implicit<T>(value: T) -> T { return value }\n\
         func explicit<U: Type>(value: U) -> U { return value }\n",
    );
    let checked = check_module(&module).expect("both generic signatures should check");
    let implicit = generic_signature(&checked, unique_declaration_named(&checked, "implicit"));
    let explicit = generic_signature(&checked, unique_declaration_named(&checked, "explicit"));
    let implicit_parameter = &implicit.parameters()[0];
    let explicit_parameter = &explicit.parameters()[0];

    assert_eq!(
        implicit_parameter.declared_type(),
        checked.types().type_classifier()
    );
    assert_eq!(
        explicit_parameter.declared_type(),
        checked.types().type_classifier()
    );
    assert_ne!(
        implicit_parameter.declaration(),
        explicit_parameter.declaration()
    );
    assert_ne!(
        implicit_parameter.type_term(),
        explicit_parameter.type_term(),
        "distinct rigid binders must not collapse merely because their declared types agree"
    );
}

#[test]
fn generic_annotation_lookup_is_independent_of_module_source_order() {
    for text in [
        "func sized<N: Count>() -> Int32 { return 0 }\nalias Count = Int\n",
        "alias Count = Int\nfunc sized<N: Count>() -> Int32 { return 0 }\n",
    ] {
        let module = parse_module(text);
        let checked = check_module(&module).expect("a later alias should be visible");
        let generic = unique_declaration_named(&checked, "sized");
        let count = unique_declaration_named(&checked, "Count");
        let query = SemanticQuery::GenericSignature(generic);
        let record = checked
            .semantic_database()
            .record(query)
            .expect("the generic signature should be memoized");
        let signature = generic_signature(&checked, generic);

        assert_eq!(
            signature.parameters()[0].declared_type(),
            checked.types().int()
        );
        assert_eq!(record.query(), query);
        assert_eq!(record.dependencies(), &[SemanticQuery::AliasValue(count)]);
        assert!(record.diagnostics().is_empty());
        assert!(std::ptr::eq(
            record,
            checked.semantic_database().record(query).unwrap()
        ));
    }
}

#[test]
fn redeclaration_comparison_is_alpha_equivalent_across_generic_parameter_names() {
    let module = parse_module(
        "func same<T>(value: T) -> T { return value }\n\
         func same<U>(value: U) -> U { return value }\n",
    );
    let error = check_module(&module)
        .expect_err("renaming a generic parameter must not create a distinct overload");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "duplicate declaration `same`"
    );
    assert_eq!(error.diagnostics()[0].secondary_labels().len(), 1);
}

#[test]
fn telescope_rejects_self_later_duplicate_and_value_as_type_references() {
    let self_reference = "func bad<T: T>() -> Int32 { return 0 }\n";
    assert_single_telescope_error(
        self_reference,
        "generic parameter `T` cannot use itself in its declared type",
        self_reference.find(": T").unwrap() + 2,
        self_reference.find("<T").unwrap() + 1,
    );

    let later_reference = "func bad<T: U, U: Type>() -> Int32 { return 0 }\n";
    assert_single_telescope_error(
        later_reference,
        "generic parameter `T` cannot refer to later parameter `U` in its declared type",
        later_reference.find(": U").unwrap() + 2,
        later_reference.find("U: Type").unwrap(),
    );

    let duplicate = "func bad<T: Type, T: Type>() -> Int32 { return 0 }\n";
    assert_single_telescope_error(
        duplicate,
        "duplicate generic parameter `T`",
        duplicate.match_indices("T: Type").nth(1).unwrap().0,
        duplicate.find("T: Type").unwrap(),
    );

    let value_as_type = "func bad<N: Int, V: N>() -> Int32 { return 0 }\n";
    assert_single_telescope_error(
        value_as_type,
        "generic parameter `N` does not denote a type",
        value_as_type.find("V: N").unwrap() + 3,
        value_as_type.find("N: Int").unwrap(),
    );
}

#[test]
fn telescope_names_do_not_fall_through_to_same_named_outer_declarations() {
    let text = "alias U = Type\nfunc bad<T: U, U: Type>() -> Int32 { return 0 }\n";

    assert_single_telescope_error(
        text,
        "generic parameter `T` cannot refer to later parameter `U` in its declared type",
        text.find(": U").unwrap() + 2,
        text.find("U: Type").unwrap(),
    );
}

#[test]
fn poisoned_earlier_parameter_does_not_cascade_into_a_category_error() {
    let text = "func bad<T: Mystery, U: T>() -> Int32 { return 0 }\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("the unknown type should poison T");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(error.diagnostics()[0].message(), "unknown type `Mystery`");
    assert_eq!(
        error.diagnostics()[0].primary().span().start().offset(),
        text.find("Mystery").unwrap()
    );
}

#[test]
fn generic_parameter_identities_cannot_resolve_in_another_program_owner() {
    let first_module = parse_module("func first<T>(value: T) -> T { return value }\n");
    let second_module = parse_module("func second<U>(value: U) -> U { return value }\n");
    let first = check_module(&first_module).expect("the first generic should check");
    let second = check_module(&second_module).expect("the second generic should check");
    let second_signature = generic_signature(&second, unique_declaration_named(&second, "second"));
    let foreign_parameter = &second_signature.parameters()[0];
    let foreign_content = foreign_parameter.declaration().content();
    let foreign_binding = second
        .declarations()
        .content(foreign_content)
        .unwrap()
        .binding();

    assert!(first.declarations().content(foreign_content).is_none());
    assert!(first.declarations().binding(foreign_binding).is_none());
    assert!(
        first
            .types()
            .project_type_term(foreign_parameter.term())
            .is_err(),
        "a rigid term from another program must not project through this store"
    );
}

fn generic_signature(
    program: &CheckedProgram,
    declaration: DeclRef,
) -> &lace_sema::GenericSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::GenericSignature(declaration))
        .expect("checking should preserve a generic-signature query");
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        panic!("the query should retain a generic-signature fact");
    };

    signature
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

fn assert_single_telescope_error(
    text: &str,
    message: &str,
    primary_offset: usize,
    secondary_offset: usize,
) {
    let module = parse_module(text);
    let error = check_module(&module).expect_err("the invalid telescope should be rejected");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(error.diagnostics()[0].message(), message);
    assert_eq!(error.diagnostics()[0].primary().span().len(), 1);
    assert_eq!(
        error.diagnostics()[0].primary().span().start().offset(),
        primary_offset
    );
    assert_eq!(error.diagnostics()[0].secondary_labels().len(), 1);
    assert_eq!(error.diagnostics()[0].secondary_labels()[0].span().len(), 1);
    assert_eq!(
        error.diagnostics()[0].secondary_labels()[0]
            .span()
            .start()
            .offset(),
        secondary_offset
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("generic-declaration-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}
