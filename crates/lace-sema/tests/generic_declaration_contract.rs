//! Public contracts for indexed and checked generic declaration telescopes.
//!
//! Generic declarations expose a wrapper distinct from their inner callable,
//! while every compile-time binder remains one ordinary declaration with a
//! checked declared type. These tests exercise that architecture through the
//! public checked-program and semantic-query APIs.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_module_with_scraps, CheckedProgram, CompileTimeTerm, DeclContentKind,
    DeclOrigin, DeclRef, HIRDeclaration, HIRExpression, HIRStatement, IndexedSyntaxKind,
    NameLookup, SemanticFact, SemanticQuery, TypeConvertibilityWitness, TypeData,
};
use lace_source::BytePosition;
use lace_syntax::{
    DeclarationSyntax, ModuleSyntax, ParsedStatementScrapReference, StatementSyntax,
};

#[test]
fn source_generic_function_has_one_binding_with_generic_outer_and_function_inner() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("a generic signature should check");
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

    assert_eq!(binding.name().text(), Some("identity"));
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

    let DeclOrigin::Source(parameter_syntax_id) = parameter_binding.origin() else {
        panic!("a source parameter should retain a source syntax origin");
    };
    let parameter_syntax = declarations
        .syntax(parameter_syntax_id)
        .expect("the parameter syntax identity should resolve");
    assert_eq!(parameter_syntax.kind(), IndexedSyntaxKind::GenericParameter);
    assert_eq!(
        parameter_syntax.origin().span(),
        declarations
            .declaration_span_for_binding(parameter_content.binding())
            .unwrap()
    );

    let [HIRDeclaration::Generic(hir_generic)] = checked.primary_hir_module().declarations() else {
        panic!("checked HIR should preserve the outer generic declaration");
    };
    assert_eq!(hir_generic.declaration(), generic_declaration);

    let [hir_type_parameter] = hir_generic.parameters() else {
        panic!("checked HIR should preserve the generic parameter");
    };
    let signature = generic_signature(&checked, generic_declaration);
    assert_eq!(
        hir_type_parameter.declaration(),
        signature.parameters()[0].declaration()
    );
    assert_eq!(hir_type_parameter.term(), signature.parameters()[0].term());
    assert_eq!(
        hir_type_parameter.type_term(),
        signature.parameters()[0].type_term()
    );
    assert_eq!(
        hir_type_parameter.declared_type(),
        checked.types().type_classifier()
    );

    let HIRDeclaration::Function(function) = hir_generic.inner_declaration() else {
        panic!("the generic wrapper should contain its inner function declaration");
    };
    assert_eq!(function.declaration(), signature.inner_declaration());

    let [value_parameter] = function.parameters() else {
        panic!("identity should retain its runtime parameter");
    };
    let parameter_content = declarations
        .content(value_parameter.declaration().content())
        .expect("the HIR runtime parameter should have indexed content identity");
    let parameter_binding = declarations
        .binding(parameter_content.binding())
        .expect("the HIR runtime parameter should have stable binding identity");
    assert_eq!(parameter_binding.name().text(), Some("value"));

    let [HIRStatement::Return(return_statement)] = function.body().statements() else {
        panic!("identity should contain one checked return statement");
    };
    let HIRExpression::ParameterReference(returned_parameter) =
        identity_coercion_operand(return_statement.expression())
    else {
        panic!("identity should return a checked parameter-reference expression");
    };
    assert_eq!(
        returned_parameter.declaration(),
        value_parameter.declaration(),
        "the body reference and parameter declaration must share stable identity"
    );

    let symbolic_type = signature.parameters()[0]
        .type_term()
        .expect("T should denote one symbolic type");
    assert_eq!(value_parameter.checked_type(), symbolic_type);
    assert_eq!(returned_parameter.checked_type(), symbolic_type);
    assert_eq!(function.return_type(), symbolic_type);
}

#[test]
fn mixed_type_and_value_parameters_survive_in_hir_and_value_binders_are_expressions() {
    let module = parse_module("func select<T, N: Int, V: T>(value: T) -> Int { return N }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("the mixed generic body should check once");
    let declaration = unique_declaration_named(&checked, "select");
    let signature = generic_signature(&checked, declaration);
    let [HIRDeclaration::Generic(generic)] = checked.primary_hir_module().declarations() else {
        panic!("select should remain an explicit generic HIR declaration");
    };
    let [type_parameter, integer_parameter, dependent_value] = generic.parameters() else {
        panic!("the HIR wrapper should preserve the complete ordered telescope");
    };

    assert_eq!(
        type_parameter.declaration(),
        signature.parameters()[0].declaration()
    );
    assert_eq!(
        integer_parameter.declaration(),
        signature.parameters()[1].declaration()
    );
    assert_eq!(
        dependent_value.declaration(),
        signature.parameters()[2].declaration()
    );
    assert_eq!(
        type_parameter.declared_type(),
        checked.types().type_classifier()
    );
    assert_eq!(integer_parameter.declared_type(), checked.types().int());
    assert_eq!(
        dependent_value.declared_type(),
        type_parameter
            .type_term()
            .expect("the leading type parameter should denote T")
    );

    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain the checked function body");
    };
    let [HIRStatement::Return(return_statement)] = function.body().statements() else {
        panic!("select should contain one return statement");
    };
    let HIRExpression::ParameterReference(returned_parameter) =
        identity_coercion_operand(return_statement.expression())
    else {
        panic!("a generic value parameter should be a checked parameter reference");
    };
    assert_eq!(
        returned_parameter.declaration(),
        integer_parameter.declaration()
    );
    assert_eq!(returned_parameter.checked_type(), checked.types().int());
}

#[test]
fn a_type_valued_generic_parameter_is_also_an_ordinary_body_expression() {
    let module = parse_module("func selected_type<T>() -> Type { return T }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("T is a compile-time value of type Type");
    let [HIRDeclaration::Generic(generic)] = checked.primary_hir_module().declarations() else {
        panic!("selected_type should remain generic HIR");
    };
    let [type_parameter] = generic.parameters() else {
        panic!("selected_type should retain T");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain its inner function");
    };
    let [HIRStatement::Return(return_statement)] = function.body().statements() else {
        panic!("selected_type should contain one return statement");
    };
    let HIRExpression::ParameterReference(reference) =
        identity_coercion_operand(return_statement.expression())
    else {
        panic!("T should be represented as a parameter value, not type-only syntax");
    };

    assert_eq!(reference.declaration(), type_parameter.declaration());
    assert_eq!(reference.checked_type(), checked.types().type_classifier());
    assert_eq!(function.return_type(), checked.types().type_classifier());
}

#[test]
fn an_invalid_generic_body_is_diagnosed_without_waiting_for_specialization() {
    let text = "func invalid<T>() -> T { return 0 }\n";
    let module = parse_module(text);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("an integer literal cannot inhabit every possible rigid T");

    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "expected `T`, found integer literal"
    );
    assert_eq!(
        error.diagnostics()[0].primary().span().start().offset(),
        text.rfind('0').unwrap()
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "expression has the wrong type"
    );
}

#[test]
fn hir_dump_exposes_the_generic_wrapper_binder_and_symbolic_parameter_reference() {
    let module = parse_module("func identity<T>(value: T) -> T { return value }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("identity should check parametrically");

    assert_eq!(
        lace_sema::dump_hir_program(&checked),
        concat!(
            "module\n",
            "  generic identity<T: Type>\n",
            "    function identity(value: T) -> T\n",
            "      block\n",
            "        return\n",
            "          coercion identity : T\n",
            "            parameter value : T\n",
        )
    );
}

#[test]
fn an_ordinary_runtime_parameter_shadows_a_module_function_in_body_lookup() {
    let module = parse_module(
        "func value() -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    );
    let checked = check_module(module.kernel_input(), module.module())
        .expect("the body-local parameter should resolve");
    let [HIRDeclaration::Function(_), HIRDeclaration::Function(choose)] =
        checked.primary_hir_module().declarations()
    else {
        panic!("ordinary declarations should remain in source order");
    };
    let [parameter] = choose.parameters() else {
        panic!("choose should retain its runtime parameter");
    };
    let [HIRStatement::Return(return_statement)] = choose.body().statements() else {
        panic!("choose should contain one return statement");
    };
    let HIRExpression::ParameterReference(reference) =
        identity_coercion_operand(return_statement.expression())
    else {
        panic!("the body-local name should resolve as a parameter reference");
    };

    assert_eq!(reference.declaration(), parameter.declaration());
    assert_ne!(
        reference.declaration(),
        unique_declaration_named(&checked, "value"),
        "body lookup must stop at the inner runtime-parameter scope"
    );
}

#[test]
fn hir_module_preserves_mixed_declaration_kinds_in_source_order() {
    let module = parse_module(
        "func before() -> Int32 { return 0 }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func after() -> Int32 { return 1 }\n",
    );
    let checked = check_module(module.kernel_input(), module.module())
        .expect("all three declarations should check");
    let [HIRDeclaration::Function(before), HIRDeclaration::Generic(identity), HIRDeclaration::Function(after)] =
        checked.primary_hir_module().declarations()
    else {
        panic!("HIR should preserve the heterogeneous source declaration sequence");
    };

    assert_eq!(before.name(), "before");
    assert_eq!(identity.name(), "identity");
    assert_eq!(after.name(), "after");
    assert!(matches!(
        identity.inner_declaration(),
        HIRDeclaration::Function(_)
    ));
}

#[test]
fn scrap_defined_generic_body_uses_the_enclosing_parameter_environment() {
    let parsed = parse_module_with_statement_scrap(
        "func identity<T>(value: T) -> T\n\
         {\n\
             <<identity body>>\n\
         }\n\
         <<identity body>>=\n\
             return value\n",
    );
    let checked = check_module_with_scraps(
        parsed.environment.kernel_input(),
        0,
        &parsed.module,
        &[],
        &parsed.statement_scraps,
    )
    .expect("the scrap definition should inherit identity's body environment");
    let [HIRDeclaration::Generic(generic)] = checked.primary_hir_module().declarations() else {
        panic!("identity should remain an explicit generic declaration");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("identity's generic wrapper should contain its function");
    };
    let [parameter] = function.parameters() else {
        panic!("identity should retain its runtime parameter");
    };
    let [HIRStatement::ScrapReference(reference)] = function.body().statements() else {
        panic!("the function body should preserve its scrap reference");
    };
    let [definition] = reference.definition_bodies() else {
        panic!("the scrap reference should resolve to one definition");
    };
    let [HIRStatement::Return(return_statement)] = definition.statements() else {
        panic!("the scrap definition should contain one checked return");
    };
    let HIRExpression::ParameterReference(returned_parameter) =
        identity_coercion_operand(return_statement.expression())
    else {
        panic!("the scrap body should resolve value through the enclosing function scope");
    };

    assert_eq!(returned_parameter.declaration(), parameter.declaration());
    assert_eq!(returned_parameter.checked_type(), function.return_type());
    assert_eq!(
        returned_parameter.checked_type(),
        generic.parameters()[0]
            .type_term()
            .expect("T should remain a symbolic type inside the scrap definition")
    );
}

#[test]
fn typed_parameters_form_one_ordered_dependent_telescope() {
    let module =
        parse_module("func dependent<T: Type, N: Int, V: T>(value: T) -> T { return value }\n");
    let checked = check_module(module.kernel_input(), module.module())
        .expect("the dependent signature should check");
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

    let callable_signature = callable_signature(&checked, signature.inner_declaration());
    assert_eq!(
        callable_signature.parameters()[0].checked_type(),
        symbolic_type
    );
    assert_eq!(callable_signature.return_type(), symbolic_type);

    let outer_content = checked
        .declarations()
        .content(signature.declaration().content())
        .expect("the generic declaration should resolve");
    let inner_content = checked
        .declarations()
        .content(signature.inner_declaration().content())
        .expect("the inner function should resolve deliberately");
    assert_eq!(outer_content.binding(), inner_content.binding());
}

#[test]
fn omitted_annotation_elaborates_to_type_without_merging_parameter_identity() {
    let module = parse_module(
        "func implicit<T>(value: T) -> T { return value }\n\
         func explicit<U: Type>(value: U) -> U { return value }\n",
    );
    let checked = check_module(module.kernel_input(), module.module())
        .expect("both generic signatures should check");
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
        let checked = check_module(module.kernel_input(), module.module())
            .expect("a later alias should be visible");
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
    let error = check_module(module.kernel_input(), module.module())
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
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the unknown type should poison T");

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
    let first = check_module(first_module.kernel_input(), first_module.module())
        .expect("the first generic should check");
    let second = check_module(second_module.kernel_input(), second_module.module())
        .expect("the second generic should check");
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

fn callable_signature(
    program: &CheckedProgram,
    declaration: DeclRef,
) -> &lace_sema::CallableSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("checking should preserve a callable-signature query");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("the query should retain a callable-signature fact");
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

fn assert_single_telescope_error(
    text: &str,
    message: &str,
    primary_offset: usize,
    secondary_offset: usize,
) {
    let module = parse_module(text);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the invalid telescope should be rejected");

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

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}

struct ParsedModuleWithStatementScrap {
    environment: StandardKernelEnvironment,
    module: ModuleSyntax,
    statement_scraps: Vec<ParsedStatementScrapReference>,
}

fn parse_module_with_statement_scrap(text: &str) -> ParsedModuleWithStatementScrap {
    let mut environment = StandardKernelEnvironment::new();
    let sources = environment.sources_mut();
    let source_id = sources.add_source("generic-statement-scrap-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the statement scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .expect("test source should have a module chunk"),
    )
    .expect("test source should parse as a module");
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("test source should contain one function");
    };
    let [StatementSyntax::ScrapReference(reference)] = function.body().statements() else {
        panic!("the function should contain one statement scrap reference");
    };
    let statement_scrap = lace_syntax::parse_resolved_statement_scrap_reference(
        std::slice::from_ref(&lexed),
        &graph,
        0,
        reference,
    )
    .expect("the statement scrap definition should parse");

    ParsedModuleWithStatementScrap {
        environment,
        module,
        statement_scraps: vec![statement_scrap],
    }
}
