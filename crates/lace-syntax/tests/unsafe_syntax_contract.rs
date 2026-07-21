//! Public CST contracts for unsafe callable syntax.
//!
//! `unsafe` describes a callable effect in a declaration or function type and
//! authorizes one exact call in expression position. All three uses remain
//! source-faithful: their contextual token and complete span survive parsing,
//! while an unsafe call owns the one [`CallExpressionSyntax`] it authorizes.
//!
//! The word remains an ordinary identifier outside those shapes. In
//! particular, adjacency keeps `unsafe()` as a call through a value named
//! `unsafe`, label position classifies `unsafe:` before expression grammar, and
//! a line break prevents a bare identifier statement from consuming the next
//! statement's call.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, InterfaceRequirementSyntax, ModuleSyntax, ParseError,
    StatementSyntax,
};

#[test]
fn unsafe_function_definitions_preserve_the_modifier_and_complete_span() {
    let text = "unsafe func inspect(value: Int32) -> Unit { unsafe release(value) }\n";
    let module = parse_module(text);
    let function = only_function(&module);
    let unsafe_token = function
        .signature()
        .unsafe_token()
        .expect("the signature should retain its unsafe modifier");

    assert_token(unsafe_token, TokenKind::Identifier, "unsafe");
    assert_token(function.func_token(), TokenKind::Identifier, "func");
    assert_span(unsafe_token.span(), 0, "unsafe".len());
    assert_span(function.signature().span(), 0, text.find(" {").unwrap());
    assert_span(function.span(), 0, text.trim_end().len());
}

#[test]
fn unsafe_interface_requirements_use_the_shared_function_signature() {
    let text = "interface Resource { unsafe func release(this) -> Unit; }\n";
    let module = parse_module(text);
    let [DeclarationSyntax::Interface(interface)] = module.declarations() else {
        panic!("the module should contain one interface");
    };
    let [InterfaceRequirementSyntax::Function(requirement)] = interface.body().requirements()
    else {
        panic!("the interface should contain one function requirement");
    };
    let unsafe_token = requirement
        .signature()
        .unsafe_token()
        .expect("the shared signature should retain the unsafe modifier");

    assert_token(unsafe_token, TokenKind::Identifier, "unsafe");
    assert_eq!(requirement.signature().func_token().text(), "func");
    assert_span(
        requirement.span(),
        text.find("unsafe func").unwrap(),
        text.find(';').unwrap() + 1,
    );
}

#[test]
fn safe_function_signatures_have_no_unsafe_token() {
    let module = parse_module("func ordinary() -> Unit {}\n");

    assert!(only_function(&module).signature().unsafe_token().is_none());
}

#[test]
fn unsafe_function_types_preserve_the_effect_between_parameters_and_arrow() {
    let text = "alias Callback = Func (in: Int32) unsafe -> Unit\n";
    let module = parse_module(text);
    let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
        panic!("the module should contain one alias");
    };
    let ExpressionSyntax::FunctionType(function_type) = alias.value() else {
        panic!("the alias should preserve one function type");
    };
    let unsafe_token = function_type
        .unsafe_token()
        .expect("the function type should retain its unsafe effect");

    assert_token(unsafe_token, TokenKind::Identifier, "unsafe");
    assert!(function_type.parameters().span().end() < unsafe_token.span().start());
    assert!(unsafe_token.span().end() < function_type.arrow().span().start());
    assert_span(
        function_type.span(),
        text.find("Func").unwrap(),
        text.rfind("Unit").unwrap() + "Unit".len(),
    );
}

#[test]
fn unsafe_call_expressions_wrap_the_exact_authorized_call() {
    let text = "func inspect(value: Int32) { return unsafe C.release<Int32>(value) }\n";
    let module = parse_module(text);
    let ExpressionSyntax::UnsafeCall(unsafe_call) = only_return_expression(&module) else {
        panic!("the return operand should preserve one unsafe call expression");
    };
    let call = unsafe_call.call();

    assert_token(unsafe_call.unsafe_token(), TokenKind::Identifier, "unsafe");
    assert_eq!(call.arguments().len(), 1);
    let ExpressionSyntax::GenericApplication(application) = call.callee() else {
        panic!("the authorized callee should retain its generic application");
    };
    let ExpressionSyntax::MemberAccess(member) = application.base() else {
        panic!("the generic application should retain its qualified base");
    };
    assert_eq!(member.member().text(), "release");

    let start = text.find("unsafe C").unwrap();
    let end = text.rfind(')').unwrap() + 1;
    assert_span(unsafe_call.span(), start, end);
    assert_span(call.span(), text.find("C.release").unwrap(), end);
}

#[test]
fn an_unsafe_marker_inside_an_argument_does_not_authorize_the_outer_call() {
    let module = parse_module("func wrap(value: Int32) { outer(unsafe inner(value)) }\n");
    let [StatementSyntax::Expression(statement)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain one expression statement");
    };
    let ExpressionSyntax::Call(outer) = statement.expression() else {
        panic!("the statement should retain the unmarked outer call");
    };
    let [argument] = outer.arguments() else {
        panic!("the outer call should retain one argument");
    };
    let ExpressionSyntax::UnsafeCall(inner) = argument.expression() else {
        panic!("the argument should retain the exact marked inner call");
    };

    let ExpressionSyntax::Identifier(callee) = inner.call().callee() else {
        panic!("the authorized inner call should retain its named callee");
    };
    assert_eq!(callee.name().text(), "inner");
}

#[test]
fn adjacency_keeps_unsafe_as_an_ordinary_identifier_callee() {
    let module = parse_module("func invoke() { unsafe() }\n");
    let [StatementSyntax::Expression(statement)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain one expression statement");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("adjacent parentheses should form an ordinary call");
    };
    let ExpressionSyntax::Identifier(callee) = call.callee() else {
        panic!("the ordinary call should retain its identifier callee");
    };

    assert_eq!(callee.name().text(), "unsafe");
}

#[test]
fn unsafe_remains_an_external_label_and_an_unrelated_identifier() {
    let text = "alias unsafe = Int32\n\
                func apply(unsafe value: Int32) { consume(unsafe: value) }\n";
    let module = parse_module(text);
    let [DeclarationSyntax::Alias(alias), DeclarationSyntax::Function(function)] =
        module.declarations()
    else {
        panic!("the module should contain an alias and a function");
    };

    assert_eq!(alias.name().text(), "unsafe");
    assert_eq!(
        function.parameters().parameters()[0]
            .external_label()
            .expect("the parameter should retain its external label")
            .text(),
        "unsafe"
    );
    let [StatementSyntax::Expression(statement)] = function.body().statements() else {
        panic!("the function should contain one call statement");
    };
    let ExpressionSyntax::Call(call) = statement.expression() else {
        panic!("the statement should remain an ordinary call");
    };
    assert_eq!(
        call.arguments()[0]
            .external_label()
            .expect("the argument should retain its external label")
            .text(),
        "unsafe"
    );
}

#[test]
fn a_line_break_prevents_a_bare_unsafe_identifier_from_claiming_the_next_call() {
    let module = parse_module("func two_statements() { unsafe\nnext() }\n");
    let [StatementSyntax::Expression(first), StatementSyntax::Expression(second)] =
        only_function(&module).body().statements()
    else {
        panic!("the line break should separate two expression statements");
    };

    let ExpressionSyntax::Identifier(identifier) = first.expression() else {
        panic!("the first statement should remain the bare identifier");
    };
    assert_eq!(identifier.name().text(), "unsafe");
    assert!(matches!(second.expression(), ExpressionSyntax::Call(_)));
}

#[test]
fn malformed_unsafe_forms_receive_focused_diagnostics() {
    let cases = [
        (
            "unsafe operation() -> Unit {}\n",
            "expected `func` after `unsafe`",
            "this unsafe declaration has no `func` introducer",
            "operation",
        ),
        (
            "func malformed() { unsafe value }\n",
            "expected a call after `unsafe`",
            "this expression is not a call",
            "value",
        ),
        (
            "alias Callback = Func () unsafe unsafe -> Unit\n",
            "duplicate `unsafe` effect in function type",
            "the unsafe effect was already written before this token",
            "unsafe",
        ),
    ];

    for (text, message, label, anchor) in cases {
        let error = parse_module_result(text).expect_err("the malformed form should not parse");
        assert_eq!(error.diagnostic().message(), message);
        assert_eq!(error.diagnostic().primary().message(), label);
        let occurrence = if message.starts_with("duplicate") {
            1
        } else {
            0
        };
        assert_span_matches(
            error.diagnostic().primary().span(),
            text,
            anchor,
            occurrence,
        );
    }
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the test module should contain one function");
    };
    function
}

fn only_return_expression(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [StatementSyntax::Return(statement)] = only_function(module).body().statements() else {
        panic!("the test function should contain one return statement");
    };
    statement
        .expression()
        .expect("the return statement should contain an expression")
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn assert_span_matches(span: Span, text: &str, needle: &str, occurrence: usize) {
    let (start, _) = text
        .match_indices(needle)
        .nth(occurrence)
        .unwrap_or_else(|| panic!("expected occurrence {occurrence} of `{needle}` in `{text}`"));
    assert_span(span, start, start + needle.len());
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the unsafe syntax contract should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("unsafe-syntax-contract.lace", text);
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
}
