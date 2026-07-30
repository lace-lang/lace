//! Public CST contracts for parameter-passing mode syntax.
//!
//! Value passing is represented by the absence of a source marker. The
//! non-default `inout` mode instead has one exact keyword token in declaration
//! parameters, function-type parameters, and call arguments. Keeping that
//! token separate from the neighboring type or value expression lets semantic
//! checking compare callable modes while retaining the precise source location
//! needed for missing, unexpected, and incompatible-mode diagnostics.
//!
//! External labels occupy the position before a passing mode. These tests
//! protect that ordering and ensure that `inout` remains an ordinary
//! identifier-shaped label when followed immediately by `:`.

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, ModuleSyntax, ParseError, PassingModeSyntax,
    StatementSyntax,
};

#[test]
fn declaration_parameters_preserve_explicit_inout_and_implicit_value_modes() {
    let text = "func exchange(left: inout Int32, with right: Int32) {}\n";
    let module = parse_module(text);
    let [left, right] = only_function(&module).parameters().parameters() else {
        panic!("exchange should retain both declaration parameters");
    };

    let left_mode = left
        .passing_mode()
        .expect("the first parameter should retain its explicit mode");
    assert_inout_mode(left_mode, text.find("inout").unwrap());
    assert_identifier(
        left.type_expression()
            .expect("the inout parameter should retain its data type"),
        "Int32",
    );
    assert!(
        right.passing_mode().is_none(),
        "absence of a marker should represent value passing"
    );
    assert_identifier(
        right
            .type_expression()
            .expect("the value parameter should retain its data type"),
        "Int32",
    );
}

#[test]
fn function_types_preserve_modes_independently_of_external_labels() {
    let text = "alias Exchange = Func (inout Int32, with: inout Int32, result: Int32) -> Unit\n";
    let module = parse_module(text);
    let ExpressionSyntax::FunctionType(function_type) = only_alias_value(&module) else {
        panic!("Exchange should retain its function type");
    };
    let [positional, labeled, value] = function_type.parameters().parameters() else {
        panic!("the function type should retain all three parameter slots");
    };

    assert_eq!(positional.external_label(), None);
    assert_inout_mode(
        positional
            .passing_mode()
            .expect("the positional slot should retain `inout`"),
        text.find("inout").unwrap(),
    );
    assert_eq!(
        labeled.external_label().map(lace_syntax::SyntaxToken::text),
        Some("with")
    );
    let labeled_mode_start = text.rfind("inout").unwrap();
    assert_inout_mode(
        labeled
            .passing_mode()
            .expect("the labeled slot should retain `inout`"),
        labeled_mode_start,
    );
    assert_eq!(
        value.external_label().map(lace_syntax::SyntaxToken::text),
        Some("result")
    );
    assert!(
        value.passing_mode().is_none(),
        "the labeled value slot should have no explicit mode"
    );
}

#[test]
fn call_arguments_keep_labels_modes_and_operands_as_distinct_source_parts() {
    let text = "func use(left: Int32, right: Int32)\n\
                {\n\
                    exchange(inout left, with: inout right)\n\
                }\n";
    let module = parse_module(text);
    let [StatementSyntax::Expression(statement)] = only_function(&module).body().statements()
    else {
        panic!("use should contain one expression statement");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("the statement should retain the exchange call");
    };
    let [positional, labeled] = call.arguments() else {
        panic!("exchange should retain both arguments");
    };

    assert_eq!(positional.external_label(), None);
    let positional_mode_start = text.find("inout left").unwrap();
    assert_inout_mode(
        positional
            .passing_mode()
            .expect("the positional argument should retain `inout`"),
        positional_mode_start,
    );
    assert_identifier(positional.expression(), "left");

    assert_eq!(
        labeled.external_label().map(lace_syntax::SyntaxToken::text),
        Some("with")
    );
    let labeled_mode_start = text.find("inout right").unwrap();
    assert_inout_mode(
        labeled
            .passing_mode()
            .expect("the labeled argument should retain `inout`"),
        labeled_mode_start,
    );
    assert_identifier(labeled.expression(), "right");

    let labeled_start = text.find("with: inout").unwrap();
    let labeled_end = labeled_mode_start + "inout right".len();
    assert_span(labeled.span(), labeled_start, labeled_end);
}

#[test]
fn inout_remains_available_as_an_external_label() {
    let text = "func relay(inout value: Int32)\n\
                {\n\
                    consume(inout: value)\n\
                }\n\
                alias Relay = Func (inout: Int32) -> Unit\n";
    let module = parse_module(text);
    let [DeclarationSyntax::Function(relay), DeclarationSyntax::Alias(alias)] =
        module.declarations()
    else {
        panic!("the module should retain the relay function and type alias");
    };

    let [parameter] = relay.parameters().parameters() else {
        panic!("relay should retain its declaration parameter");
    };
    assert_eq!(
        parameter
            .external_label()
            .map(lace_syntax::SyntaxToken::text),
        Some("inout")
    );
    assert!(parameter.passing_mode().is_none());

    let [StatementSyntax::Expression(statement)] = relay.body().statements() else {
        panic!("relay should contain one call");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("relay should retain its call expression");
    };
    let [argument] = call.arguments() else {
        panic!("consume should retain its labeled argument");
    };
    assert_eq!(
        argument
            .external_label()
            .map(lace_syntax::SyntaxToken::text),
        Some("inout")
    );
    assert!(argument.passing_mode().is_none());

    let ExpressionSyntax::FunctionType(function_type) = alias.value() else {
        panic!("Relay should retain its function type");
    };
    let [type_parameter] = function_type.parameters().parameters() else {
        panic!("Relay should retain one function-type parameter");
    };
    assert_eq!(
        type_parameter
            .external_label()
            .map(lace_syntax::SyntaxToken::text),
        Some("inout")
    );
    assert!(type_parameter.passing_mode().is_none());
}

#[test]
fn a_mode_without_an_operand_receives_a_position_specific_diagnostic() {
    assert_missing_mode_operand(
        "func invalid(value: inout) {}\n",
        "expected a parameter type after `inout`",
        "this passing mode has no parameter type",
    );
    assert_missing_mode_operand(
        "alias Invalid = Func (inout) -> Unit\n",
        "expected a function-type parameter type after `inout`",
        "this passing mode has no function-type parameter type",
    );
    assert_missing_mode_operand(
        "func invalid() { consume(inout) }\n",
        "expected an argument expression after `inout`",
        "this passing mode has no argument expression",
    );
}

fn assert_inout_mode(mode: &PassingModeSyntax, expected_start: usize) {
    let PassingModeSyntax::Inout(keyword) = mode;
    assert_eq!(keyword.kind(), &TokenKind::Identifier);
    assert_eq!(keyword.text(), "inout");
    assert_span(mode.span(), expected_start, expected_start + "inout".len());
    assert_eq!(mode.keyword(), keyword);
}

fn assert_missing_mode_operand(text: &str, message: &str, primary: &str) {
    let error = parse_module_result(text).expect_err("a passing mode requires an operand");
    let diagnostic = error.diagnostic();
    let right_parenthesis = text.find("inout)").unwrap() + "inout".len();

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary);
    assert_span(
        diagnostic.primary().span(),
        right_parenthesis,
        right_parenthesis + 1,
    );
}

fn assert_identifier(expression: &ExpressionSyntax, expected: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named `{expected}`");
    };
    assert_eq!(identifier.name().text(), expected);
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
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

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the parameter-passing mode fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let lexed = lex_code("parameter-passing-mode-syntax-contract.lace", text);
    let chunks = chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk)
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
