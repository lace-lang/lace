//! Public CST contracts for declaration-backed operator syntax.
//!
//! An operator declaration contributes source metadata, while an operator
//! function remains an ordinary callable declaration with a written fixity
//! modifier and symbolic name. The parser preserves that distinction: the
//! operator and precedence-group declarations have dedicated CST nodes, but
//! operator definitions and interface requirements continue to share
//! `FunctionSignatureSyntax`.
//!
//! Precedence clauses record grammar, not graph meaning. Relation keywords and
//! associativity values are typed syntax, while referenced group names remain
//! exact source tokens for later semantic lookup. Repeated relation clauses,
//! repeated names, forward references, and unknown names consequently all
//! survive parsing without source-order or graph validation.

use lace_lex::{LexemeKind, TokenKind};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, InterfaceRequirementSyntax, ModuleSyntax, ParseError,
    PrecedenceAssociativitySyntax, PrecedenceGroupClauseSyntax, WhereConstraintSyntax,
};

#[test]
fn infix_operator_declaration_preserves_exact_head_group_and_terminator() {
    let text = "infix operator ** : ExponentiationPrecedence;\n";
    let module = parse_module(text);
    let operator = only_operator_declaration(&module);

    assert_identifier_token(operator.infix_token(), "infix");
    assert_identifier_token(operator.operator_token(), "operator");
    assert_token(operator.symbol(), TokenKind::Operator, "**");
    assert_token(operator.colon(), TokenKind::Colon, ":");
    assert_identifier_token(operator.precedence_group_name(), "ExponentiationPrecedence");
    let semicolon = operator
        .terminator()
        .semicolon()
        .expect("the explicit declaration terminator should be preserved");
    assert_token(semicolon, TokenKind::Semicolon, ";");

    assert_span(
        operator.span(),
        text.find("infix").unwrap(),
        text.find(';').unwrap() + 1,
    );
    assert_eq!(
        operator.span().start(),
        operator.infix_token().span().start()
    );
    assert_eq!(operator.span().end(), semicolon.span().end());
}

#[test]
fn precedence_group_preserves_typed_clauses_relation_lists_and_exact_braces() {
    let text = "precedence ArithmeticPrecedence\n\
                {\n\
                    higher_than: ComparisonPrecedence, OrderingPrecedence;\n\
                    lower_than: MultiplicationPrecedence\n\
                    higher_than: ComparisonPrecedence, ComparisonPrecedence\n\
                    associativity: left;\n\
                }\n";
    let module = parse_module(text);
    let precedence = only_precedence_group(&module);

    assert_identifier_token(precedence.precedence_token(), "precedence");
    assert_identifier_token(precedence.name(), "ArithmeticPrecedence");
    assert_token(precedence.body().left_brace(), TokenKind::LeftBrace, "{");
    assert_token(precedence.body().right_brace(), TokenKind::RightBrace, "}");
    assert_eq!(
        precedence.span().start(),
        precedence.precedence_token().span().start()
    );
    assert_eq!(
        precedence.span().end(),
        precedence.body().right_brace().span().end()
    );
    assert_eq!(
        precedence.body().span().start(),
        precedence.body().left_brace().span().start()
    );
    assert_eq!(
        precedence.body().span().end(),
        precedence.body().right_brace().span().end()
    );

    let [PrecedenceGroupClauseSyntax::HigherThan(first_higher), PrecedenceGroupClauseSyntax::LowerThan(lower), PrecedenceGroupClauseSyntax::HigherThan(second_higher), PrecedenceGroupClauseSyntax::Associativity(associativity)] =
        precedence.body().clauses()
    else {
        panic!("the body should preserve four typed clauses in source order");
    };

    assert_relation_clause(
        first_higher,
        "higher_than",
        &["ComparisonPrecedence", "OrderingPrecedence"],
    );
    assert_eq!(first_higher.comma_tokens().len(), 1);
    assert_eq!(
        first_higher
            .terminator()
            .semicolon()
            .expect("the first clause should retain its semicolon")
            .text(),
        ";"
    );
    assert_eq!(
        first_higher.span().end(),
        first_higher.terminator().semicolon().unwrap().span().end()
    );

    assert_relation_clause(lower, "lower_than", &["MultiplicationPrecedence"]);
    assert!(lower.terminator().semicolon().is_none());

    assert_relation_clause(
        second_higher,
        "higher_than",
        &["ComparisonPrecedence", "ComparisonPrecedence"],
    );
    assert_eq!(second_higher.comma_tokens().len(), 1);
    assert!(second_higher.terminator().semicolon().is_none());

    assert_identifier_token(associativity.associativity_token(), "associativity");
    assert_token(associativity.colon(), TokenKind::Colon, ":");
    let PrecedenceAssociativitySyntax::Left(left) = associativity.value() else {
        panic!("the associativity value should be typed as `left`");
    };
    assert_identifier_token(left, "left");
    assert_eq!(
        associativity
            .terminator()
            .semicolon()
            .expect("the associativity clause should retain its semicolon")
            .text(),
        ";"
    );
    assert_eq!(
        associativity.span().end(),
        associativity.terminator().semicolon().unwrap().span().end()
    );
}

#[test]
fn semicolons_separate_precedence_clauses_written_on_one_line() {
    let module =
        parse_module("precedence P { higher_than: A; lower_than: B; associativity: left }\n");
    let precedence = only_precedence_group(&module);
    let [PrecedenceGroupClauseSyntax::HigherThan(higher), PrecedenceGroupClauseSyntax::LowerThan(lower), PrecedenceGroupClauseSyntax::Associativity(associativity)] =
        precedence.body().clauses()
    else {
        panic!("semicolons should preserve three same-line clauses");
    };

    assert_eq!(higher.group_names()[0].text(), "A");
    assert!(higher.terminator().semicolon().is_some());
    assert_eq!(lower.group_names()[0].text(), "B");
    assert!(lower.terminator().semicolon().is_some());
    assert!(matches!(
        associativity.value(),
        PrecedenceAssociativitySyntax::Left(_)
    ));
    assert!(associativity.terminator().semicolon().is_none());
}

#[test]
fn same_line_precedence_clauses_require_a_semicolon_between_them() {
    let text = "precedence P { higher_than: A lower_than: B }\n";
    let error = parse_module_result(text)
        .expect_err("a same-line clause boundary must be written explicitly");
    let unexpected = "lower_than";
    let start = text.find(unexpected).unwrap();

    assert_eq!(
        error.diagnostic().message(),
        "expected precedence-clause terminator"
    );
    assert_eq!(
        error.diagnostic().primary().message(),
        "expected `;`, a line break, or the precedence group's closing brace"
    );
    assert_span(
        error.diagnostic().primary().span(),
        start,
        start + unexpected.len(),
    );
}

#[test]
fn all_associativity_spellings_have_distinct_typed_values() {
    let module = parse_module(
        "precedence Left { associativity: left }\n\
         precedence Right { associativity: right }\n\
         precedence None { associativity: none }\n",
    );
    let [DeclarationSyntax::PrecedenceGroup(left), DeclarationSyntax::PrecedenceGroup(right), DeclarationSyntax::PrecedenceGroup(none)] =
        module.declarations()
    else {
        panic!("the module should contain the three precedence groups");
    };

    let [PrecedenceGroupClauseSyntax::Associativity(left_clause)] = left.body().clauses() else {
        panic!("Left should contain one associativity clause");
    };
    let [PrecedenceGroupClauseSyntax::Associativity(right_clause)] = right.body().clauses() else {
        panic!("Right should contain one associativity clause");
    };
    let [PrecedenceGroupClauseSyntax::Associativity(none_clause)] = none.body().clauses() else {
        panic!("None should contain one associativity clause");
    };

    assert!(matches!(
        left_clause.value(),
        PrecedenceAssociativitySyntax::Left(token) if token.text() == "left"
    ));
    assert!(matches!(
        right_clause.value(),
        PrecedenceAssociativitySyntax::Right(token) if token.text() == "right"
    ));
    assert!(matches!(
        none_clause.value(),
        PrecedenceAssociativitySyntax::None(token) if token.text() == "none"
    ));
}

#[test]
fn declaration_parser_preserves_forward_and_unknown_precedence_names() {
    let module = parse_module(
        "infix operator ** : DeclaredLater\n\
         precedence First\n\
         {\n\
             higher_than: DeclaredLater, NotDeclaredHere\n\
         }\n\
         precedence DeclaredLater { associativity: right }\n",
    );
    let [DeclarationSyntax::Operator(operator), DeclarationSyntax::PrecedenceGroup(first), DeclarationSyntax::PrecedenceGroup(later)] =
        module.declarations()
    else {
        panic!("the module should preserve all three declarations in source order");
    };

    assert_eq!(operator.precedence_group_name().text(), "DeclaredLater");
    assert!(operator.terminator().semicolon().is_none());
    let [PrecedenceGroupClauseSyntax::HigherThan(relation)] = first.body().clauses() else {
        panic!("First should retain its higher-than relation");
    };
    assert_eq!(
        relation
            .group_names()
            .iter()
            .map(|name| name.text())
            .collect::<Vec<_>>(),
        ["DeclaredLater", "NotDeclaredHere"]
    );
    assert_eq!(later.name().text(), "DeclaredLater");
}

#[test]
fn generic_operator_definition_uses_the_shared_function_signature() {
    let text = "infix func +<T: Addable>(left: T, right: T) -> T\n\
                where T: Comparable\n\
                { return left }\n";
    let module = parse_module(text);
    let function = only_function(&module);
    let signature = function.signature();

    let fixity_modifier = signature
        .fixity_modifier()
        .expect("the operator function should preserve its written fixity modifier");
    assert_identifier_token(fixity_modifier, "infix");
    assert_token(signature.func_token(), TokenKind::Identifier, "func");
    assert_token(signature.name(), TokenKind::Operator, "+");
    assert_eq!(signature.parameters().parameters().len(), 2);
    assert_eq!(
        signature
            .return_type()
            .unwrap()
            .type_expression()
            .span()
            .len(),
        1
    );
    assert!(signature.where_clause().is_some());

    let generic_parameters = signature
        .generic_parameters()
        .expect("the generic operator should retain its parameter clause");
    assert_eq!(generic_parameters.parameters()[0].name().text(), "T");

    // Maximal munch gives the lexer one `+<` token. The operator name and
    // generic opener must retain adjacent fragments of that exact source
    // token instead of manufacturing either spelling.
    let name = signature.name();
    let left_angle = generic_parameters.left_angle();
    assert_eq!(name.token_index(), left_angle.token_index());
    assert_eq!(name.origin().fragment_start(), 0);
    assert_eq!(name.origin().fragment_end(), 1);
    assert_eq!(left_angle.origin().fragment_start(), 1);
    assert_eq!(left_angle.origin().fragment_end(), 2);
    assert_eq!(name.span().end(), left_angle.span().start());
}

#[test]
fn a_generic_application_before_a_where_colon_remains_the_constraint_subject() {
    let text =
        "infix func +<T>(left: T, right: T) -> T where Container<T>: Comparable { return left }\n";
    let module = parse_module(text);
    let where_clause = only_function(&module)
        .signature()
        .where_clause()
        .expect("the generic operator should retain its where clause");
    let [WhereConstraintSyntax::Conformance(constraint)] = where_clause.constraints() else {
        panic!("the where clause should retain one conformance constraint");
    };
    let ExpressionSyntax::GenericApplication(subject) = constraint.subject() else {
        panic!("the constraint subject should remain a generic application");
    };

    assert_identifier(subject.base(), "Container");
    let [argument] = subject.arguments() else {
        panic!("Container should retain its T argument");
    };
    assert_identifier(argument, "T");
    assert_token(constraint.colon(), TokenKind::Colon, ":");
    assert_identifier(constraint.interface_expression(), "Comparable");
}

#[test]
fn generic_operator_requirement_reuses_the_same_signature_and_terminator_rules() {
    let module = parse_module(
        "interface Combinable\n\
         {\n\
             infix func **<T: Type>(left: T, right: T) -> T;\n\
         }\n",
    );
    let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
        panic!("the module should contain one interface");
    };
    let [InterfaceRequirementSyntax::Function(requirement)] = interface.body().requirements()
    else {
        panic!("the interface should contain one operator-function requirement");
    };
    let signature = requirement.signature();

    assert_identifier_token(signature.fixity_modifier().unwrap(), "infix");
    assert_token(signature.name(), TokenKind::Operator, "**");
    assert_eq!(
        signature.generic_parameters().unwrap().parameters().len(),
        1
    );
    assert_eq!(signature.parameters().parameters().len(), 2);
    assert_eq!(
        requirement
            .terminator()
            .semicolon()
            .expect("the requirement should preserve its semicolon")
            .text(),
        ";"
    );
}

#[test]
fn nested_generic_closers_remain_contextual_inside_operator_signatures() {
    let text = "infix func **<T: Type>(left: Outer<Inner<T>>, right: T) -> T\n\
                { return right }\n";
    let (module, lexed) = parse_module_with_lexed_source(text);
    let function = only_function(&module);
    let left_parameter_type = function.parameters().parameters()[0]
        .type_expression()
        .expect("the left operand should preserve its nested generic type");
    let ExpressionSyntax::GenericApplication(outer) = left_parameter_type else {
        panic!("the left operand type should be the outer generic application");
    };
    let [ExpressionSyntax::GenericApplication(inner)] = outer.arguments() else {
        panic!("the outer type should retain the inner generic application");
    };

    let raw_closer = lexed
        .tokens()
        .iter()
        .find(|token| lexed.lexeme_info(token.raw_token()).text() == ">>")
        .expect("the lexer should retain one maximal-munch nested closer");
    assert!(matches!(
        lexed.lexeme_info(raw_closer.raw_token()).kind(),
        LexemeKind::Token(TokenKind::Operator)
    ));
    assert_eq!(
        inner.right_angle().token_index(),
        outer.right_angle().token_index()
    );
    assert_eq!(inner.right_angle().origin().fragment_start(), 0);
    assert_eq!(inner.right_angle().origin().fragment_end(), 1);
    assert_eq!(outer.right_angle().origin().fragment_start(), 1);
    assert_eq!(outer.right_angle().origin().fragment_end(), 2);
}

#[test]
fn contextual_operator_words_remain_identifiers_outside_exact_declaration_heads() {
    let module = parse_module(
        "func infix(operator: precedence) -> associativity { return operator }\n\
         alias higher_than = lower_than\n\
         alias left = right\n\
         alias none = operator\n",
    );
    let [DeclarationSyntax::Function(function), DeclarationSyntax::Alias(relation), DeclarationSyntax::Alias(association), DeclarationSyntax::Alias(none)] =
        module.declarations()
    else {
        panic!("the contextual spellings should remain ordinary declarations");
    };

    assert!(function.signature().fixity_modifier().is_none());
    assert_identifier_token(function.name(), "infix");
    let parameter = &function.parameters().parameters()[0];
    assert_identifier_token(parameter.internal_name(), "operator");
    assert_identifier(parameter.type_expression().unwrap(), "precedence");
    assert_identifier(
        function.return_type().unwrap().type_expression(),
        "associativity",
    );
    assert_identifier_token(relation.name(), "higher_than");
    assert_identifier(relation.value(), "lower_than");
    assert_identifier_token(association.name(), "left");
    assert_identifier(association.value(), "right");
    assert_identifier_token(none.name(), "none");
    assert_identifier(none.value(), "operator");
}

#[test]
fn malformed_operator_and_precedence_heads_report_the_unexpected_token() {
    for (text, unexpected) in [
        ("infix declaration ** : P\n", "declaration"),
        ("infix operator named : P\n", "named"),
        ("infix operator ** P\n", "P"),
        ("infix operator ** : {\n", "{"),
        ("infix func named(left: Int32, right: Int32) {}\n", "named"),
        ("precedence { }\n", "{"),
        ("precedence Group higher_than: Other\n", "higher_than"),
    ] {
        assert_parse_error_at(text, unexpected);
    }
}

#[test]
fn malformed_precedence_clauses_report_the_unexpected_token() {
    for (text, unexpected) in [
        ("precedence P { higher_than Other }\n", "Other"),
        ("precedence P { higher_than: , Other }\n", ","),
        ("precedence P { higher_than: Other, }\n", "}"),
        ("precedence P { lower_than: }\n", "}"),
        ("precedence P { associativity left }\n", "left"),
        ("precedence P { associativity: diagonal }\n", "diagonal"),
        ("precedence P { relation: Other }\n", "relation"),
    ] {
        assert_parse_error_at(text, unexpected);
    }
}

#[test]
fn prefix_and_postfix_operator_declarations_receive_focused_diagnostics() {
    for (text, fixity) in [
        ("prefix operator -\n", "prefix"),
        ("postfix operator !\n", "postfix"),
    ] {
        let error = parse_module_result(text)
            .expect_err("the selected declaration subset accepts only infix operators");
        let diagnostic = error.diagnostic();
        assert_eq!(
            diagnostic.message(),
            format!("{fixity} operator declarations are not implemented yet")
        );
        assert_eq!(
            diagnostic.primary().message(),
            format!("this declaration has {fixity} fixity")
        );
        let start = text.find(fixity).unwrap();
        assert_span(diagnostic.primary().span(), start, start + fixity.len());
    }
}

#[test]
fn prefix_and_postfix_operator_functions_receive_focused_diagnostics() {
    for (text, fixity) in [
        (
            "prefix func -(value: Int32) -> Int32 { return value }\n",
            "prefix",
        ),
        (
            "postfix func !(value: Int32) -> Int32 { return value }\n",
            "postfix",
        ),
    ] {
        let error = parse_module_result(text)
            .expect_err("the selected callable subset accepts only infix operator functions");
        let diagnostic = error.diagnostic();
        assert_eq!(
            diagnostic.message(),
            format!("{fixity} operator functions are not implemented yet")
        );
        assert_eq!(
            diagnostic.primary().message(),
            format!("this function has {fixity} fixity")
        );
        let start = text.find(fixity).unwrap();
        assert_span(diagnostic.primary().span(), start, start + fixity.len());
    }
}

fn only_operator_declaration(
    module: &ModuleSyntax,
) -> &lace_syntax::InfixOperatorDeclarationSyntax {
    let [DeclarationSyntax::Operator(operator)] = module.declarations() else {
        panic!("the module should contain one operator declaration");
    };

    operator
}

fn only_precedence_group(module: &ModuleSyntax) -> &lace_syntax::PrecedenceGroupDeclarationSyntax {
    let [DeclarationSyntax::PrecedenceGroup(precedence)] = module.declarations() else {
        panic!("the module should contain one precedence-group declaration");
    };

    precedence
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function declaration");
    };

    function
}

fn assert_relation_clause(
    clause: &lace_syntax::PrecedenceRelationClauseSyntax,
    expected_relation: &str,
    expected_group_names: &[&str],
) {
    assert_identifier_token(clause.relation_token(), expected_relation);
    assert_token(clause.colon(), TokenKind::Colon, ":");
    assert_eq!(
        clause
            .group_names()
            .iter()
            .map(|name| name.text())
            .collect::<Vec<_>>(),
        expected_group_names
    );
    assert_eq!(
        clause.comma_tokens().len() + 1,
        clause.group_names().len(),
        "a nonempty relation list should retain every separator"
    );
    for comma in clause.comma_tokens() {
        assert_token(comma, TokenKind::Comma, ",");
    }
    assert_eq!(
        clause.span().start(),
        clause.relation_token().span().start()
    );
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };

    assert_identifier_token(identifier.name(), expected_name);
}

fn assert_identifier_token(token: &lace_syntax::SyntaxToken, expected_text: &str) {
    assert_token(token, TokenKind::Identifier, expected_text);
}

fn assert_token(token: &lace_syntax::SyntaxToken, expected_kind: TokenKind, expected_text: &str) {
    assert_eq!(token.kind(), &expected_kind);
    assert_eq!(token.text(), expected_text);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn assert_parse_error_at(text: &str, unexpected: &str) {
    let error =
        parse_module_result(text).expect_err("the malformed declaration should be rejected");
    let expected_start = text
        .find(unexpected)
        .expect("the unexpected spelling should occur in the test source");

    assert_span(
        error.diagnostic().primary().span(),
        expected_start,
        expected_start + unexpected.len(),
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the operator declaration syntax should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    parse_module_with_lexed_source_result(text).map(|(module, _lexed)| module)
}

fn parse_module_with_lexed_source(text: &str) -> (ModuleSyntax, lace_lex::LexedCodeBlock) {
    parse_module_with_lexed_source_result(text)
        .expect("the operator declaration syntax should parse")
}

fn parse_module_with_lexed_source_result(
    text: &str,
) -> Result<(ModuleSyntax, lace_lex::LexedCodeBlock), ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("operator-declaration-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)?;

    Ok((module, lexed))
}
