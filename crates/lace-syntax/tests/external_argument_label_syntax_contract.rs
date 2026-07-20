//! Public CST contracts for external argument labels and function types.
//!
//! Labels occupy a source-only word namespace that is distinct from ordinary
//! bindings and expressions. A declaration parameter therefore preserves its
//! optional external label separately from its internal name, while a call or
//! function-type parameter keeps its label, colon, and expression together in
//! one source-exact record. These tests exercise that representation before
//! semantic checking matches arguments to callable parameter ordinals.
//!
//! `Func` is deliberately a semi-keyword. A trivia gap before `(` selects
//! function-type syntax; adjacency leaves `Func(...)` as an ordinary call.
//!

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_declaration_scrap_reference, parse_resolved_statement_scrap_reference,
    CallExpressionSyntax, DeclarationSyntax, ExpressionSyntax, FunctionDeclarationSyntax,
    ModuleSyntax, ParseError, StatementSyntax,
};

#[test]
fn declaration_parameters_separate_external_labels_from_internal_bindings() {
    let text = "func classify(\
                in value: Int32, \
                true flag: Bool, \
                not predicate: Bool, \
                equal equal: Int32, \
                positional: Int32, \
                to this) {}\n";
    let module = parse_module(text);
    let parameters = only_function(&module).parameters();
    let [in_parameter, true_parameter, not_parameter, equal_parameter, positional, receiver] =
        parameters.parameters()
    else {
        panic!("classify should retain its six declaration parameters");
    };

    assert_eq!(parameters.comma_tokens().len(), 5);
    assert_parameter(in_parameter, Some("in"), "value", Some("Int32"));
    assert_parameter(true_parameter, Some("true"), "flag", Some("Bool"));
    assert_parameter(not_parameter, Some("not"), "predicate", Some("Bool"));
    assert_parameter(equal_parameter, Some("equal"), "equal", Some("Int32"));
    assert_parameter(positional, None, "positional", Some("Int32"));
    assert_parameter(receiver, Some("to"), "this", None);
    assert!(
        receiver.has_elided_this_annotation(),
        "receiver classification follows the internal `this` name, not its external `to` label"
    );

    let in_start = text.find("in value").unwrap();
    let in_end = text[in_start..].find("Int32").unwrap() + in_start + "Int32".len();
    assert_span(in_parameter.span(), in_start, in_end);
    let receiver_start = text.find("to this").unwrap();
    assert_span(
        receiver.span(),
        receiver_start,
        receiver_start + "to this".len(),
    );
}

#[test]
fn call_arguments_keep_labels_colons_and_nested_expressions_in_one_record() {
    let text = "func use(value: Int32, flag: Bool)\n\
                {\n\
                    classify(in: nested(true: true), true: true, not: flag, equal: value, value)\n\
                }\n";
    let module = parse_module(text);
    let [StatementSyntax::Expression(statement)] = only_function(&module).body().statements()
    else {
        panic!("use should contain one call expression statement");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("the statement should retain the outer classify call");
    };
    let [in_argument, true_argument, not_argument, equal_argument, positional] = call.arguments()
    else {
        panic!("classify should retain all five written argument records");
    };

    assert_argument_label(in_argument, Some("in"));
    assert_argument_label(true_argument, Some("true"));
    assert_argument_label(not_argument, Some("not"));
    assert_argument_label(equal_argument, Some("equal"));
    assert_argument_label(positional, None);

    let ExpressionSyntax::Call(nested) = in_argument.expression() else {
        panic!("the first argument value should retain its nested call");
    };
    let [nested_true] = nested.arguments() else {
        panic!("the nested call should retain its one labeled argument");
    };
    assert_argument_label(nested_true, Some("true"));
    assert_boolean(nested_true.expression(), true);
    assert_boolean(true_argument.expression(), true);
    assert_identifier(not_argument.expression(), "flag");
    assert_identifier(equal_argument.expression(), "value");
    assert_identifier(positional.expression(), "value");

    let argument_start = text.find("in: nested").unwrap();
    let argument_end = text[argument_start..].find(')').unwrap() + argument_start + 1;
    assert_span(in_argument.span(), argument_start, argument_end);
    let clause = in_argument
        .label_clause()
        .expect("the labeled argument should expose its complete label clause");
    assert_span(clause.span(), argument_start, argument_start + "in:".len());
}

#[test]
fn label_lookahead_does_not_reclassify_single_names_or_unlabeled_values() {
    let module = parse_module(
        "func truth(value: Bool) -> Bool { return truth(true) }\n\
         func classify(true flag: Bool) -> Bool { return truth(value: flag) }\n",
    );
    let [DeclarationSyntax::Function(truth), DeclarationSyntax::Function(classify)] =
        module.declarations()
    else {
        panic!("the module should contain both test functions");
    };

    let [truth_parameter] = truth.parameters().parameters() else {
        panic!("truth should retain one parameter");
    };
    assert_parameter(truth_parameter, None, "value", Some("Bool"));
    let truth_call = only_return_call(truth);
    let [literal_argument] = truth_call.arguments() else {
        panic!("truth(true) should retain one positional argument");
    };
    assert_argument_label(literal_argument, None);
    assert_boolean(literal_argument.expression(), true);

    let [classify_parameter] = classify.parameters().parameters() else {
        panic!("classify should retain one parameter");
    };
    assert_parameter(classify_parameter, Some("true"), "flag", Some("Bool"));
    let classify_call = only_return_call(classify);
    let [labeled_argument] = classify_call.arguments() else {
        panic!("truth(value: flag) should retain one labeled argument");
    };
    assert_argument_label(labeled_argument, Some("value"));
    assert_identifier(labeled_argument.expression(), "flag");
}

#[test]
fn a_reserved_literal_word_remains_invalid_as_a_single_internal_name() {
    let text = "func invalid(true: Bool) {}\n";
    let error = parse_module_result(text)
        .expect_err("the one-name form introduces an internal binding, not a label");
    let diagnostic = error.diagnostic();
    let start = text.find("true").unwrap();

    assert_eq!(
        diagnostic.message(),
        "built-in literal `true` cannot be used as the parameter name"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "choose a name other than the reserved Boolean literal"
    );
    assert_span(diagnostic.primary().span(), start, start + "true".len());
}

#[test]
fn function_types_preserve_labeled_and_unlabeled_parameter_clauses() {
    let text =
        "alias Classifier = Func (in: Int32, true: Bool, not: Bool, equal: Int32, Bool) -> Unit\n";
    let module = parse_module(text);
    let ExpressionSyntax::FunctionType(function_type) = only_alias_value(&module) else {
        panic!("trivia-separated `Func (` should form a function type");
    };

    assert_token(function_type.func_token(), TokenKind::Identifier, "Func");
    assert_token(function_type.arrow(), TokenKind::Arrow, "->");
    assert_identifier(function_type.result_type(), "Unit");
    let parameters = function_type.parameters();
    assert_token(
        parameters.left_parenthesis(),
        TokenKind::LeftParenthesis,
        "(",
    );
    assert_token(
        parameters.right_parenthesis(),
        TokenKind::RightParenthesis,
        ")",
    );
    assert_eq!(parameters.comma_tokens().len(), 4);
    let [in_parameter, true_parameter, not_parameter, equal_parameter, positional] =
        parameters.parameters()
    else {
        panic!("the function type should retain all five parameter clauses");
    };

    assert_function_type_parameter(in_parameter, Some("in"), "Int32");
    assert_function_type_parameter(true_parameter, Some("true"), "Bool");
    assert_function_type_parameter(not_parameter, Some("not"), "Bool");
    assert_function_type_parameter(equal_parameter, Some("equal"), "Int32");
    assert_function_type_parameter(positional, None, "Bool");

    let function_start = text.find("Func").unwrap();
    let function_end = text.rfind("Unit").unwrap() + "Unit".len();
    assert_span(function_type.span(), function_start, function_end);
    assert!(
        function_type.func_token().span().end().offset()
            < parameters.left_parenthesis().span().start().offset(),
        "the CST should retain the trivia gap that selected function-type syntax"
    );
}

#[test]
fn empty_and_nested_function_types_keep_each_parameter_boundary() {
    let module =
        parse_module("alias Mapper = Func (Func () -> Int32) -> Func (in: Int32) -> Unit\n");
    let ExpressionSyntax::FunctionType(outer) = only_alias_value(&module) else {
        panic!("Mapper should retain its outer function type");
    };
    let [input] = outer.parameters().parameters() else {
        panic!("the outer function type should retain one input");
    };
    let ExpressionSyntax::FunctionType(input) = input.type_expression() else {
        panic!("the outer input should remain a nested function type");
    };
    assert!(input.parameters().parameters().is_empty());
    assert_identifier(input.result_type(), "Int32");

    let ExpressionSyntax::FunctionType(result) = outer.result_type() else {
        panic!("the outer result should remain a nested function type");
    };
    let [in_parameter] = result.parameters().parameters() else {
        panic!("the nested result should retain one labeled parameter");
    };
    assert_function_type_parameter(in_parameter, Some("in"), "Int32");
    assert_identifier(result.result_type(), "Unit");
}

#[test]
fn function_type_generic_arguments_leave_the_outer_closing_angle_unconsumed() {
    let module = parse_module(
        "func select<T: Type>() -> Unit {}\n\
         func main() { select<Func (in: Int32) -> Unit>() }\n",
    );
    let [_, DeclarationSyntax::Function(main)] = module.declarations() else {
        panic!("the module should retain the generic declaration and main");
    };
    let [StatementSyntax::Expression(statement)] = main.body().statements() else {
        panic!("main should retain one generic call");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("the statement should retain its outer call");
    };
    let ExpressionSyntax::GenericApplication(application) = call.callee() else {
        panic!("the call callee should retain explicit generic arguments");
    };
    let [ExpressionSyntax::FunctionType(function_type)] = application.arguments() else {
        panic!("the specialization should retain one function-type argument");
    };

    assert_identifier(function_type.result_type(), "Unit");
    assert_eq!(application.right_angle().text(), ">");
    assert!(call.arguments().is_empty());
}

#[test]
fn nested_result_application_and_outer_argument_split_adjacent_closers() {
    let module = parse_module(
        "func select<T: Type>() -> Unit {}\n\
         func main() { select<Func () -> Inner<Int32>>() }\n",
    );
    let [_, DeclarationSyntax::Function(main)] = module.declarations() else {
        panic!("the module should retain the generic declaration and main");
    };
    let [StatementSyntax::Expression(statement)] = main.body().statements() else {
        panic!("main should retain one generic call");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("the statement should retain its outer call");
    };
    let ExpressionSyntax::GenericApplication(outer) = call.callee() else {
        panic!("the call should retain its explicit generic argument");
    };
    let [ExpressionSyntax::FunctionType(function_type)] = outer.arguments() else {
        panic!("the outer application should retain one function-type argument");
    };
    let ExpressionSyntax::GenericApplication(result) = function_type.result_type() else {
        panic!("the function result should retain Inner<Int32>");
    };

    assert_eq!(result.right_angle().text(), ">");
    assert_eq!(outer.right_angle().text(), ">");
    assert_eq!(
        result.right_angle().span().end(),
        outer.right_angle().span().start()
    );
}

#[test]
fn trivia_distinguishes_function_types_from_calls_through_a_value_named_func() {
    let module = parse_module(
        "alias FunctionType = Func (Int32) -> Unit\n\
         alias OrdinaryCall = Func(Int32)\n",
    );
    let [DeclarationSyntax::Alias(function_type_alias), DeclarationSyntax::Alias(call_alias)] =
        module.declarations()
    else {
        panic!("the module should contain both aliases");
    };

    assert!(matches!(
        function_type_alias.value(),
        ExpressionSyntax::FunctionType(_)
    ));
    let ExpressionSyntax::Call(call) = call_alias.value() else {
        panic!("adjacent `Func(` should remain an ordinary call expression");
    };
    assert_identifier(call.callee(), "Func");
    let [argument] = call.arguments() else {
        panic!("Func(Int32) should retain its positional call argument");
    };
    assert_argument_label(argument, None);
    assert_identifier(argument.expression(), "Int32");
    assert_eq!(
        call.callee().span().end(),
        call.left_parenthesis().span().start(),
        "the ordinary call spelling should be source-adjacent"
    );
}

#[test]
fn underscore_is_rejected_in_each_external_label_position() {
    assert_invalid_label(
        "func invalid(_ value: Int32) {}\n",
        "`_` cannot be used as an external argument label",
        "omit the external label by writing only the internal parameter name",
    );
    assert_invalid_label(
        "func invalid() { consume(_: 1) }\n",
        "`_` cannot be used as an external argument label",
        "an unlabeled argument is written without a label and colon",
    );
    assert_invalid_label(
        "alias Invalid = Func (_: Int32) -> Unit\n",
        "`_` cannot be used as a function-type parameter label",
        "an unlabeled function-type parameter is written as only its type",
    );
}

#[test]
fn malformed_function_types_receive_part_specific_diagnostics() {
    assert_parse_error(
        "alias Invalid = Func (Int32)\n",
        ")",
        1,
        0,
        "expected `->` in function type",
        "expected `->` in function type here",
    );
    assert_parse_error(
        "alias Invalid = Func (in:) -> Unit\n",
        ")",
        0,
        1,
        "expected a function-type parameter type",
        "this parameter has no type expression",
    );
    assert_parse_error(
        "alias Invalid = Func (Int32) ->\n",
        "->",
        2,
        0,
        "expected a result type after `->`",
        "this function type has no result type",
    );
}

#[test]
fn declaration_scraps_preserve_parameter_label_source_identity() {
    let texts = [
        "<<labeled declarations>>\n",
        "<<labeled declarations>>=\nfunc classify(in value: Int32) {}\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [DeclarationSyntax::ScrapReference(reference)] = module.declarations() else {
        panic!("the module should retain its declaration scrap reference");
    };
    let parsed = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the labeled declaration definition should parse");
    let [definition] = parsed.definition_modules() else {
        panic!("the scrap should have one definition module");
    };
    let function = only_function(definition.body());
    let [parameter] = function.parameters().parameters() else {
        panic!("the scrap-defined function should retain its parameter");
    };

    assert_eq!(parameter.span().source_id(), lexed[1].span().source_id());
    assert_eq!(
        parameter
            .external_label()
            .expect("the parameter should retain its label")
            .span()
            .source_id(),
        lexed[1].span().source_id()
    );
    assert_eq!(
        parameter.internal_name().span().source_id(),
        lexed[1].span().source_id()
    );
}

#[test]
fn statement_scraps_preserve_call_label_and_value_source_identity() {
    let texts = [
        "func main(value: Int32) { <<labeled call>>\n}\n",
        "<<labeled call>>=\nclassify(in: value)\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("main should retain its statement scrap reference");
    };
    let parsed = parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the labeled call definition should parse");
    let [definition] = parsed.definition_bodies() else {
        panic!("the scrap should have one statement definition");
    };
    let [StatementSyntax::Expression(statement)] = definition.body().statements() else {
        panic!("the definition should retain its call expression statement");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("the statement should retain the classify call");
    };
    let [argument] = call.arguments() else {
        panic!("the classify call should retain one argument record");
    };
    let label_clause = argument
        .label_clause()
        .expect("the statement-scrap call should retain its label clause");

    for span in [
        argument.span(),
        label_clause.span(),
        label_clause.label().span(),
        label_clause.colon().span(),
        argument.expression().span(),
    ] {
        assert_eq!(span.source_id(), lexed[1].span().source_id());
    }
}

fn assert_parameter(
    parameter: &lace_syntax::ParameterSyntax,
    external_label: Option<&str>,
    internal_name: &str,
    type_name: Option<&str>,
) {
    assert_eq!(
        parameter
            .external_label()
            .map(lace_syntax::SyntaxToken::text),
        external_label
    );
    assert_eq!(parameter.internal_name().text(), internal_name);
    match type_name {
        Some(type_name) => assert_identifier(
            parameter
                .type_expression()
                .expect("the parameter should retain its written type"),
            type_name,
        ),
        None => assert!(parameter.type_expression().is_none()),
    }
}

fn assert_argument_label(argument: &lace_syntax::CallArgumentSyntax, expected: Option<&str>) {
    assert_eq!(
        argument
            .external_label()
            .map(lace_syntax::SyntaxToken::text),
        expected
    );
    assert_eq!(argument.colon().is_some(), expected.is_some());
    assert_eq!(argument.label_clause().is_some(), expected.is_some());
}

fn assert_function_type_parameter(
    parameter: &lace_syntax::FunctionTypeParameterSyntax,
    expected_label: Option<&str>,
    expected_type: &str,
) {
    assert_eq!(
        parameter
            .external_label()
            .map(lace_syntax::SyntaxToken::text),
        expected_label
    );
    assert_eq!(parameter.colon().is_some(), expected_label.is_some());
    assert_eq!(parameter.label_clause().is_some(), expected_label.is_some());
    assert_identifier(parameter.type_expression(), expected_type);
}

fn assert_identifier(expression: &ExpressionSyntax, expected: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named `{expected}`");
    };
    assert_eq!(identifier.name().text(), expected);
}

fn assert_boolean(expression: &ExpressionSyntax, expected: bool) {
    let ExpressionSyntax::BooleanLiteral(literal) = expression else {
        panic!("expected a Boolean literal expression");
    };
    assert_eq!(literal.value(), expected);
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn assert_invalid_label(text: &str, message: &str, primary: &str) {
    let error = parse_module_result(text).expect_err("the wildcard spelling cannot be a label");
    let diagnostic = error.diagnostic();
    let start = text.find('_').unwrap();

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary);
    assert_span(diagnostic.primary().span(), start, start + 1);
}

fn assert_parse_error(
    text: &str,
    anchor: &str,
    offset: usize,
    length: usize,
    message: &str,
    primary: &str,
) {
    let error = parse_module_result(text).expect_err("the malformed function type should fail");
    let diagnostic = error.diagnostic();
    let position = text.find(anchor).unwrap() + offset;

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary);
    assert_span(diagnostic.primary().span(), position, position + length);
}

fn only_function(module: &ModuleSyntax) -> &FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the test module should contain one function declaration");
    };
    function
}

fn only_alias_value(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the test module should contain one alias declaration");
    };
    alias.value()
}

fn only_return_call(function: &FunctionDeclarationSyntax) -> &CallExpressionSyntax {
    let [StatementSyntax::Return(return_statement)] = function.body().statements() else {
        panic!("the test function should contain one return statement");
    };
    let Some(ExpressionSyntax::Call(call)) = return_statement.expression() else {
        panic!("the return statement should retain a call expression");
    };
    call
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the external-label syntax fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let lexed = lex_code("external-argument-label-syntax-contract.lace", text);
    let chunks = chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk)
}

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("external-label-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let whole_file_span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the whole test source should form one valid span");
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed.iter().map(chunk_code_block).collect::<Vec<_>>();
    let graph = resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(lexed, chunks)| DocumentCodeBlock::new(lexed, chunks)),
    )
    .expect("the external-label scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the reference block should contain a module chunk"),
    )
    .expect("the reference module should parse");
    (lexed, graph, module)
}

fn lex_code(name: &str, text: &str) -> LexedCodeBlock {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source(name, text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex")
}
