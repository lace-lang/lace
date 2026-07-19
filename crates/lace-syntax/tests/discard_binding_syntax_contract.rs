//! Public syntax contracts for wildcard discards and empty array literals.
//!
//! An unannotated `let _ =` binding is an explicit discard: it preserves the
//! binding punctuation but introduces no name that could supply type context.
//! Its initializer still uses the ordinary expression grammar. These tests
//! constrain that CST boundary before semantic checking decides whether the
//! initializer can synthesize a type.

use lace_lex::TokenKind;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    DeclarationSyntax, DiscardBindingStatementSyntax, EmptyArrayLiteralExpressionSyntax,
    ExpressionSyntax, ModuleSyntax, StatementSyntax, StatementTerminatorSyntax,
};

#[test]
fn discard_binding_preserves_its_tokens_span_and_implicit_terminator() {
    let text = "func discard() { let _ = 7\n}\n";
    let module = parse_module(text);
    let statement = only_statement(&module);
    let StatementSyntax::DiscardBinding(binding) = statement else {
        panic!("the function should contain one wildcard discard binding");
    };
    let binding: &DiscardBindingStatementSyntax = binding;
    let ExpressionSyntax::IntegerLiteral(initializer) = binding.initializer() else {
        panic!("the discard initializer should remain an integer literal");
    };

    assert_token(binding.let_token(), TokenKind::Identifier, "let");
    assert_token(binding.wildcard(), TokenKind::Wildcard, "_");
    assert_token(binding.equals(), TokenKind::Equals, "=");
    assert_token(initializer.token(), TokenKind::IntegerLiteral, "7");
    assert!(matches!(
        binding.terminator(),
        StatementTerminatorSyntax::Implicit
    ));

    let statement_start = text
        .find("let _")
        .expect("the fixture should contain `let _`");
    let wildcard_start = text.find('_').expect("the fixture should contain `_`");
    let equals_start = text.find('=').expect("the fixture should contain `=`");
    let initializer_start = text.find('7').expect("the fixture should contain `7`");
    assert_span(
        binding.let_token().span(),
        statement_start,
        statement_start + 3,
    );
    assert_span(
        binding.wildcard().span(),
        wildcard_start,
        wildcard_start + 1,
    );
    assert_span(binding.equals().span(), equals_start, equals_start + 1);
    assert_span(
        initializer.token().span(),
        initializer_start,
        initializer_start + 1,
    );
    assert_span(binding.span(), statement_start, initializer_start + 1);
    assert_eq!(statement.span(), binding.span());
}

#[test]
fn empty_array_discard_preserves_both_brackets_and_explicit_terminator() {
    let text = "func discard() { let _ = [ /* intentionally empty */ ]; return 0 }\n";
    let module = parse_module(text);
    let function = only_function(&module);
    let [StatementSyntax::DiscardBinding(binding), StatementSyntax::Return(_)] =
        function.body().statements()
    else {
        panic!("the discard and following return should remain separate statements");
    };
    let ExpressionSyntax::EmptyArrayLiteral(array) = binding.initializer() else {
        panic!("the discard initializer should remain an empty array literal");
    };
    let array: &EmptyArrayLiteralExpressionSyntax = array;

    assert_token(array.left_bracket(), TokenKind::LeftBracket, "[");
    assert_token(array.right_bracket(), TokenKind::RightBracket, "]");
    let left_bracket = text
        .find('[')
        .expect("the fixture should contain a left bracket");
    let right_bracket = text.find(']').expect("the fixture should contain `]`");
    assert_span(array.left_bracket().span(), left_bracket, left_bracket + 1);
    assert_span(
        array.right_bracket().span(),
        right_bracket,
        right_bracket + 1,
    );
    assert_span(array.span(), left_bracket, right_bracket + 1);

    let semicolon = binding
        .terminator()
        .semicolon()
        .expect("the discard should preserve its explicit semicolon");
    assert_token(semicolon, TokenKind::Semicolon, ";");
    let statement_start = text
        .find("let _")
        .expect("the fixture should contain `let _`");
    let semicolon_start = text.find(';').expect("the fixture should contain `;`");
    assert_span(semicolon.span(), semicolon_start, semicolon_start + 1);
    assert_span(binding.span(), statement_start, semicolon_start + 1);
}

#[test]
fn empty_array_literal_uses_the_ordinary_call_argument_expression_grammar() {
    let module = parse_module("func discard() { let _ = consume([])\n}\n");
    let StatementSyntax::DiscardBinding(binding) = only_statement(&module) else {
        panic!("the function should contain one wildcard discard binding");
    };
    let ExpressionSyntax::Call(call) = binding.initializer() else {
        panic!("the discard initializer should remain a call expression");
    };
    let [ExpressionSyntax::EmptyArrayLiteral(array)] = call.arguments() else {
        panic!("the call should receive one ordinary empty-array expression");
    };
    let array: &EmptyArrayLiteralExpressionSyntax = array;

    assert_eq!(array.left_bracket().text(), "[");
    assert_eq!(array.right_bracket().text(), "]");
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function declaration");
    };

    function
}

fn only_statement(module: &ModuleSyntax) -> &StatementSyntax {
    let function = only_function(module);
    let [statement] = function.body().statements() else {
        panic!("the function should contain one statement");
    };

    statement
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: lace_source::Span, start: usize, end: usize) {
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.end().offset(), end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("discard-binding-syntax-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("the discard-binding fixture should parse as a module")
}
