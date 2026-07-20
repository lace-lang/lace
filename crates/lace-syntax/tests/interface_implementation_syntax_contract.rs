//! Public CST contracts for the protocol-first declaration surface.
//!
//! Interface requirements and implementation members look similar in source,
//! but they promise different things: a requirement preserves a bodyless
//! callable signature, while an implementation contains complete nested
//! declarations.  These tests keep that distinction observable at the public
//! syntax boundary.  They also protect the contextual spellings used by this
//! surface without turning those spellings into globally reserved tokens.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, InterfaceRequirementSyntax, ModuleSyntax,
    WhereConstraintSyntax,
};

#[test]
fn generic_interface_preserves_constraints_and_bodyless_requirements() {
    let module = parse_module(
        "interface Collection<Element: Type>\n\
             where Element: Printable, Element: Serializable\n\
         {\n\
             func contains<Candidate: Type>(this, value: Candidate) -> Bool\n\
                 where Candidate: Comparable\n\
             func count(this) -> Int;\n\
         }\n",
    );
    let interface = only_interface(&module);

    assert_contextual_token(interface.interface_token(), "interface");
    assert_eq!(interface.name().text(), "Collection");
    assert_eq!(
        interface.span().start(),
        interface.interface_token().span().start()
    );
    assert_eq!(
        interface.span().end(),
        interface.body().right_brace().span().end()
    );
    let generic_parameters = interface
        .generic_parameters()
        .expect("Collection should preserve its generic telescope");
    assert_eq!(generic_parameters.parameters().len(), 1);
    assert_eq!(generic_parameters.parameters()[0].name().text(), "Element");
    assert_identifier(
        generic_parameters.parameters()[0]
            .annotation()
            .expect("Element should retain its written kind")
            .expression(),
        "Type",
    );

    let where_clause = interface
        .where_clause()
        .expect("the interface should preserve its where clause");
    assert_contextual_token(where_clause.where_token(), "where");
    assert_eq!(where_clause.constraints().len(), 2);
    assert_eq!(where_clause.comma_tokens().len(), 1);
    assert_eq!(
        where_clause.span().start(),
        where_clause.where_token().span().start()
    );
    assert_eq!(
        where_clause.span().end(),
        where_clause.constraints()[1].span().end(),
        "the where-clause span ends at its final constraint",
    );
    assert_conformance_constraint(&where_clause.constraints()[0], "Element", "Printable");
    assert_conformance_constraint(&where_clause.constraints()[1], "Element", "Serializable");

    assert_eq!(interface.body().left_brace().text(), "{");
    assert_eq!(interface.body().right_brace().text(), "}");
    assert_eq!(
        interface.body().span().start(),
        interface.body().left_brace().span().start(),
    );
    assert_eq!(
        interface.body().span().end(),
        interface.body().right_brace().span().end(),
    );
    let [InterfaceRequirementSyntax::Function(contains), InterfaceRequirementSyntax::Function(count)] =
        interface.body().requirements()
    else {
        panic!("Collection should contain exactly two callable requirements");
    };

    let contains_signature = contains.signature();
    assert_contextual_token(contains_signature.func_token(), "func");
    assert_eq!(contains_signature.name().text(), "contains");
    assert_eq!(
        contains_signature
            .generic_parameters()
            .expect("contains should retain its generic parameter")
            .parameters()[0]
            .name()
            .text(),
        "Candidate",
    );
    let [this_parameter, value_parameter] = contains_signature.parameters().parameters() else {
        panic!("contains should preserve both parameters");
    };
    assert_eq!(this_parameter.internal_name().text(), "this");
    assert!(this_parameter.annotation().is_none());
    assert!(this_parameter.colon().is_none());
    assert!(this_parameter.type_expression().is_none());
    assert!(this_parameter.has_elided_this_annotation());
    assert!(!value_parameter.has_elided_this_annotation());
    assert_identifier(
        value_parameter
            .type_expression()
            .expect("ordinary parameters retain explicit annotations"),
        "Candidate",
    );
    let requirement_where = contains_signature
        .where_clause()
        .expect("a requirement signature may carry its own constraints");
    assert_conformance_constraint(
        &requirement_where.constraints()[0],
        "Candidate",
        "Comparable",
    );
    assert!(contains.terminator().semicolon().is_none());
    assert_eq!(contains.span(), contains_signature.span());

    assert_eq!(count.signature().name().text(), "count");
    let count_semicolon = count
        .terminator()
        .semicolon()
        .expect("count should retain its explicit terminator");
    assert_eq!(count.span().end(), count_semicolon.span().end());
}

#[test]
fn interface_without_written_parameters_can_constrain_synthesized_this() {
    let module = parse_module(
        "interface I where This: J\n\
         {\n\
             func combine(this, other: This) -> Bool\n\
         }\n",
    );
    let interface = only_interface(&module);

    assert!(
        interface.generic_parameters().is_none(),
        "the CST preserves the absence of a written generic telescope",
    );
    let where_clause = interface
        .where_clause()
        .expect("synthesized `This` gives every interface a generic context");
    let [constraint] = where_clause.constraints() else {
        panic!("I should retain its `This` conformance constraint");
    };
    assert_conformance_constraint(constraint, "This", "J");

    let [InterfaceRequirementSyntax::Function(combine)] = interface.body().requirements() else {
        panic!("I should contain its callable requirement");
    };
    assert_identifier(
        combine.signature().parameters().parameters()[1]
            .type_expression()
            .expect("the explicit subject type should be preserved"),
        "This",
    );
}

#[test]
fn ordinary_function_exposes_the_shared_signature_and_where_clause() {
    let module = parse_module(
        "func render<T: Type>(value: T) -> String\n\
             where T: Printable, T: Debuggable\n\
         { return \"rendered\" }\n",
    );
    let function = only_function(&module);

    assert_eq!(function.signature().name().text(), "render");
    assert_eq!(function.name().text(), "render");
    assert_eq!(function.parameters().parameters().len(), 1);
    assert_identifier(
        function
            .return_type()
            .expect("render should retain its result type")
            .type_expression(),
        "String",
    );
    let where_clause = function
        .where_clause()
        .expect("the forwarding accessor should expose signature constraints");
    assert_eq!(where_clause.constraints().len(), 2);
    assert_conformance_constraint(&where_clause.constraints()[0], "T", "Printable");
    assert_conformance_constraint(&where_clause.constraints()[1], "T", "Debuggable");
    assert_eq!(function.body().statements().len(), 1);
}

#[test]
fn generic_plain_implementation_contains_full_function_definitions() {
    let module = parse_module(
        "implement<N: Int, Element: Type> Array<N, Element>\n\
             where Element: Comparable\n\
         {\n\
             func sorted(this) -> Array<N, Element> { return this }\n\
         }\n",
    );
    let implementation = only_implementation(&module);

    assert_contextual_token(implementation.implement_token(), "implement");
    assert_eq!(
        implementation.span().start(),
        implementation.implement_token().span().start(),
    );
    assert_eq!(
        implementation.span().end(),
        implementation.body().right_brace().span().end(),
    );
    assert!(implementation.conformance().is_none());
    assert_eq!(
        implementation
            .generic_parameters()
            .expect("the implementation should retain its generic telescope")
            .parameters()
            .len(),
        2,
    );
    let ExpressionSyntax::GenericApplication(implemented_type) = implementation.implemented_type()
    else {
        panic!("the implemented type should use ordinary generic-application syntax");
    };
    assert_identifier(implemented_type.base(), "Array");
    assert_eq!(implemented_type.arguments().len(), 2);
    assert_conformance_constraint(
        &implementation
            .where_clause()
            .expect("the implementation should retain its where clause")
            .constraints()[0],
        "Element",
        "Comparable",
    );

    let [DeclarationSyntax::Function(sorted)] = implementation.body().declarations() else {
        panic!("the implementation body should contain one full function declaration");
    };
    assert_eq!(sorted.name().text(), "sorted");
    assert!(sorted.parameters().parameters()[0].has_elided_this_annotation());
    assert_eq!(sorted.body().statements().len(), 1);
}

#[test]
fn generic_conformance_implementation_keeps_interface_and_for_together() {
    let module = parse_module(
        "implement<Element: Type> Traits.Printable<Element> for Box<Element>\n\
             where Element: Printable\n\
         {\n\
             func description(this) -> String { return \"box\" }\n\
         }\n",
    );
    let implementation = only_implementation(&module);
    let conformance = implementation
        .conformance()
        .expect("the interface expression and `for` token form one conformance prefix");

    assert_contextual_token(conformance.for_token(), "for");
    assert_eq!(
        conformance.span().start(),
        conformance.interface_expression().span().start(),
    );
    assert_eq!(
        conformance.span().end(),
        conformance.for_token().span().end()
    );
    let ExpressionSyntax::GenericApplication(interface_application) =
        conformance.interface_expression()
    else {
        panic!("the interface should retain its ordinary postfix expression");
    };
    let ExpressionSyntax::MemberAccess(printable) = interface_application.base() else {
        panic!("the generic interface base should retain qualification");
    };
    assert_eq!(printable.member().text(), "Printable");
    assert_identifier(&interface_application.arguments()[0], "Element");

    let ExpressionSyntax::GenericApplication(implemented_type) = implementation.implemented_type()
    else {
        panic!("the concrete type should retain its generic application");
    };
    assert_identifier(implemented_type.base(), "Box");
    let [DeclarationSyntax::Function(description)] = implementation.body().declarations() else {
        panic!("the conformance body should contain one full definition");
    };
    assert_eq!(description.body().statements().len(), 1);
}

#[test]
fn some_prefix_owns_a_complete_postfix_operand_but_remains_contextual() {
    let module = parse_module(
        "alias PrintableElement = some Traits.Collection<Int32>.Element\n\
         alias unchanged = some\n\
         alias after = Int32\n",
    );
    let [DeclarationSyntax::Alias(prefixed), DeclarationSyntax::Alias(unchanged), DeclarationSyntax::Alias(after)] =
        module.declarations()
    else {
        panic!("the module should contain all three aliases");
    };

    let ExpressionSyntax::Some(some) = prefixed.value() else {
        panic!("some followed by an operand should form a prefix expression");
    };
    assert_contextual_token(some.some_token(), "some");
    assert_eq!(some.span().start(), some.some_token().span().start());
    assert_eq!(some.span().end(), some.operand().span().end());
    let ExpressionSyntax::MemberAccess(element) = some.operand() else {
        panic!("some should own the operand's entire postfix chain");
    };
    assert_eq!(element.member().text(), "Element");
    let ExpressionSyntax::GenericApplication(collection) = element.base() else {
        panic!("generic application should bind inside the some operand");
    };
    let ExpressionSyntax::MemberAccess(collection_name) = collection.base() else {
        panic!("qualified lookup should bind inside the generic application");
    };
    assert_eq!(collection_name.member().text(), "Collection");

    let ExpressionSyntax::Identifier(identifier) = unchanged.value() else {
        panic!("a lone some should remain an ordinary identifier");
    };
    assert_contextual_token(identifier.name(), "some");
    assert_identifier(after.value(), "Int32");
}

#[test]
fn any_prefix_owns_its_operand_complete_postfix_chain() {
    let module = parse_module("alias PrintableElement = any Traits.Collection<Int32>.Element\n");
    let [DeclarationSyntax::Alias(prefixed)] = module.declarations() else {
        panic!("the module should contain the existential alias");
    };

    let ExpressionSyntax::Any(any) = prefixed.value() else {
        panic!("any followed by an operand should form a prefix expression");
    };
    assert_contextual_token(any.any_token(), "any");
    assert_eq!(any.span().start(), any.any_token().span().start());
    assert_eq!(any.span().end(), any.operand().span().end());
    let ExpressionSyntax::MemberAccess(element) = any.operand() else {
        panic!("any should own the operand's entire postfix chain");
    };
    assert_eq!(element.member().text(), "Element");
    let ExpressionSyntax::GenericApplication(collection) = element.base() else {
        panic!("generic application should bind inside the any operand");
    };
    let ExpressionSyntax::MemberAccess(collection_name) = collection.base() else {
        panic!("qualified lookup should bind inside the generic application");
    };
    assert_eq!(collection_name.member().text(), "Collection");
}

#[test]
fn lone_any_remains_an_ordinary_identifier() {
    let module = parse_module(
        "alias unchanged = any\n\
         alias after = Int32\n",
    );
    let [DeclarationSyntax::Alias(unchanged), DeclarationSyntax::Alias(after)] =
        module.declarations()
    else {
        panic!("the module should contain both aliases");
    };

    let ExpressionSyntax::Identifier(identifier) = unchanged.value() else {
        panic!("a lone any should remain an ordinary identifier");
    };
    assert_contextual_token(identifier.name(), "any");
    assert_identifier(after.value(), "Int32");
}

#[test]
fn elided_this_context_is_deferred_but_other_missing_annotations_are_malformed() {
    let module = parse_module("func inspect(this) { return }\n");
    let parameter = &only_function(&module).parameters().parameters()[0];

    assert!(parameter.has_elided_this_annotation());
    assert_contextual_token(parameter.internal_name(), "this");

    assert_parse_error_at("func omitted(value) {}\n", ")");
    assert_ordinary_parameter_requires_an_annotation(
        "interface Required { func apply(value) -> Int32 }\n",
    );
}

#[test]
fn function_bodies_and_interface_requirement_terminators_do_not_interchange() {
    assert_parse_error_at("func declaration(value: Int32);\n", ";");
    assert_parse_error_at_last("interface Defaulted { func value(this) {} }\n", "{");
    assert_parse_error_at_last(
        "interface Broken { func first(this) func second(this) }\n",
        "func",
    );
}

#[test]
fn malformed_implementation_and_where_headers_report_the_unexpected_source() {
    assert_parse_error_at("implement Printable Point {}\n", "Point");
    assert_parse_error_at("implement Printable for {}\n", "{");
    assert_parse_error_at(
        "implement<T: Type> Box<T> where T Printable {}\n",
        "Printable",
    );
    assert_parse_error_at("interface I where This Printable {}\n", "Printable");
}

fn only_interface(module: &ModuleSyntax) -> &lace_syntax::InterfaceDeclarationSyntax {
    let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
        panic!("the module should contain one interface declaration");
    };

    interface
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function declaration");
    };

    function
}

fn only_implementation(module: &ModuleSyntax) -> &lace_syntax::ImplementationDeclarationSyntax {
    let [DeclarationSyntax::Implementation(implementation)] = module.declarations() else {
        panic!("the module should contain one implementation declaration");
    };

    implementation
}

fn assert_conformance_constraint(
    constraint: &WhereConstraintSyntax,
    expected_subject: &str,
    expected_interface: &str,
) {
    match constraint {
        WhereConstraintSyntax::Conformance(conformance) => {
            assert_identifier(conformance.subject(), expected_subject);
            assert_eq!(conformance.colon().text(), ":");
            assert_identifier(conformance.interface_expression(), expected_interface);
        }
    }
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };

    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_contextual_token(token: &lace_syntax::SyntaxToken, expected_text: &str) {
    assert_eq!(token.kind(), &TokenKind::Identifier);
    assert_eq!(token.text(), expected_text);
}

fn assert_parse_error_at(text: &str, unexpected: &str) {
    assert_parse_error_at_offset(
        text,
        unexpected,
        text.find(unexpected)
            .expect("the unexpected spelling should occur in the test source"),
    );
}

fn assert_parse_error_at_last(text: &str, unexpected: &str) {
    assert_parse_error_at_offset(
        text,
        unexpected,
        text.rfind(unexpected)
            .expect("the unexpected spelling should occur in the test source"),
    );
}

fn assert_parse_error_at_offset(text: &str, unexpected: &str, expected_start: usize) {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("malformed-protocol-surface.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let error = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect_err("the malformed syntax should be rejected");

    assert_eq!(
        error.diagnostic().primary().span().start().offset(),
        expected_start
    );
    assert_eq!(
        error.diagnostic().primary().span().end().offset(),
        expected_start + unexpected.len()
    );
}

fn assert_ordinary_parameter_requires_an_annotation(text: &str) {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("missing-parameter-annotation.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let error = lace_syntax::parse_module_chunk(
        &lexed,
        chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len())),
    )
    .expect_err("an ordinary parameter without a type annotation should be rejected");
    let diagnostic = error.diagnostic();

    assert_eq!(diagnostic.message(), "expected `:` after parameter name");
    assert_eq!(
        diagnostic.primary().message(),
        "only the contextual `this` parameter may omit its annotation"
    );
    assert!(!diagnostic.message().contains("elided `this`"));
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("protocol-surface-contract.lace", text);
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
