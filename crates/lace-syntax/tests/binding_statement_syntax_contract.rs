//! Public CST contracts for Lace's simple binding-statement grammar.
//!
//! A simple binding pattern contains one identifier or wildcard and may carry
//! a whole-pattern type ascription. Parsing retains those choices exactly; it
//! does not decide whether a pattern introduces a local or discards a value.
//! The initializer remains an ordinary expression, and the statement records
//! whether its terminator was explicit or implicit.
//!

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_statement_scrap_reference, BindingIntroducerSyntax, BindingPatternKindSyntax,
    BindingStatementSyntax, DeclarationSyntax, EmptyArrayLiteralExpressionSyntax, ExpressionSyntax,
    ModuleSyntax, ParseError, StatementSyntax, StatementTerminatorSyntax,
};

#[test]
fn unannotated_identifier_and_wildcard_bindings_preserve_source_structure() {
    let text = "func bind() { let value = 7;\nlet _ = 8\n}\n";
    let module = parse_module(text);
    let [StatementSyntax::Binding(named), StatementSyntax::Binding(wildcard)] =
        only_function(&module).body().statements()
    else {
        panic!("the function should contain two binding statements");
    };

    let BindingIntroducerSyntax::Let(named_introducer) = named.introducer() else {
        panic!("the first statement should retain its immutable introducer");
    };
    assert_token(named_introducer, TokenKind::Identifier, "let");
    let BindingPatternKindSyntax::Identifier(name) = named.pattern().kind() else {
        panic!("the first pattern should retain its identifier");
    };
    assert_token(name, TokenKind::Identifier, "value");
    assert!(named.pattern().type_ascription().is_none());
    assert_token(named.equals(), TokenKind::Equals, "=");
    assert!(matches!(
        named.initializer(),
        ExpressionSyntax::IntegerLiteral(literal) if literal.token().text() == "7"
    ));
    let semicolon = named
        .terminator()
        .semicolon()
        .expect("the named binding should retain its explicit semicolon");
    assert_token(semicolon, TokenKind::Semicolon, ";");

    let named_start = text.find("let value").unwrap();
    let name_start = text.find("value").unwrap();
    let named_semicolon = text.find(';').unwrap();
    assert_span(named.introducer().span(), named_start, named_start + 3);
    assert_span(name.span(), name_start, name_start + "value".len());
    assert_span(
        named.pattern().span(),
        name_start,
        name_start + "value".len(),
    );
    assert_span(named.span(), named_start, named_semicolon + 1);

    let BindingPatternKindSyntax::Wildcard(wildcard_token) = wildcard.pattern().kind() else {
        panic!("the second pattern should retain its wildcard");
    };
    assert_token(wildcard_token, TokenKind::Wildcard, "_");
    assert!(wildcard.pattern().type_ascription().is_none());
    assert!(matches!(
        wildcard.terminator(),
        StatementTerminatorSyntax::Implicit
    ));
    let wildcard_start = text.find("let _").unwrap();
    let initializer_start = text.rfind('8').unwrap();
    assert_span(wildcard.span(), wildcard_start, initializer_start + 1);
    assert_eq!(
        wildcard.span(),
        StatementSyntax::Binding(wildcard.clone()).span()
    );
}

#[test]
fn annotated_identifier_and_wildcard_bindings_preserve_whole_pattern_ascriptions() {
    let text = "func bind() { let value: Int32 = 7\nlet _: Unit = ();\n}\n";
    let module = parse_module(text);
    let [StatementSyntax::Binding(named), StatementSyntax::Binding(wildcard)] =
        only_function(&module).body().statements()
    else {
        panic!("the function should contain both annotated binding forms");
    };

    assert_binding_ascription(named, "value", "Int32");
    assert!(matches!(
        named.terminator(),
        StatementTerminatorSyntax::Implicit
    ));
    let named_pattern_start = text.find("value:").unwrap();
    let named_type_end = text.find("Int32").unwrap() + "Int32".len();
    assert_span(named.pattern().span(), named_pattern_start, named_type_end);

    assert_binding_ascription(wildcard, "_", "Unit");
    assert!(wildcard.terminator().semicolon().is_some());
    let wildcard_pattern_start = text.find("_: Unit").unwrap();
    let wildcard_type_end = text.find("Unit").unwrap() + "Unit".len();
    assert_span(
        wildcard.pattern().span(),
        wildcard_pattern_start,
        wildcard_type_end,
    );
}

#[test]
fn resolved_statement_scrap_definitions_parse_all_simple_binding_forms() {
    let texts = [
        "func main() { <<binding forms>>\n}\n",
        "<<binding forms>>+=\nlet value = 1\nlet typed: Int32 = 2\n",
        "<<binding forms>>+=\nlet _ = 3\nlet _: Int32 = 4\n",
    ];
    let (lexed_code_blocks, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain its statement scrap reference");
    };
    let parsed = parse_resolved_statement_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
        .expect("all simple binding forms should parse in a resolved definition");
    let [first_definition, second_definition] = parsed.definition_bodies() else {
        panic!("the two appending definitions should retain definition order");
    };
    let [StatementSyntax::Binding(named), StatementSyntax::Binding(typed)] =
        first_definition.body().statements()
    else {
        panic!("the first definition should retain its named bindings");
    };
    let [StatementSyntax::Binding(wildcard), StatementSyntax::Binding(typed_wildcard)] =
        second_definition.body().statements()
    else {
        panic!("the second definition should retain its wildcard bindings");
    };

    assert!(matches!(
        named.pattern().kind(),
        BindingPatternKindSyntax::Identifier(token) if token.text() == "value"
    ));
    assert_binding_ascription(typed, "typed", "Int32");
    assert!(matches!(
        wildcard.pattern().kind(),
        BindingPatternKindSyntax::Wildcard(token) if token.text() == "_"
    ));
    assert_binding_ascription(typed_wildcard, "_", "Int32");
    assert_eq!(
        named.span().source_id(),
        lexed_code_blocks[1].span().source_id(),
        "definition syntax should retain the definition code block's source identity"
    );
    for token in [
        typed.introducer().token(),
        typed
            .pattern()
            .kind()
            .leaf_token()
            .expect("a simple typed binding has one leaf token"),
        typed
            .pattern()
            .type_ascription()
            .expect("typed binding should retain its ascription")
            .colon(),
        typed.equals(),
    ] {
        assert_eq!(
            token.span().source_id(),
            lexed_code_blocks[1].span().source_id()
        );
    }
    assert_eq!(
        wildcard.span().source_id(),
        lexed_code_blocks[2].span().source_id(),
        "the later definition should retain its distinct source identity"
    );
}

#[test]
fn empty_array_binding_preserves_literal_tokens_and_statement_terminator() {
    let text = "func discard() { let _ = [ /* intentionally empty */ ]; return 0 }\n";
    let module = parse_module(text);
    let [StatementSyntax::Binding(binding), StatementSyntax::Return(_)] =
        only_function(&module).body().statements()
    else {
        panic!("the binding and following return should remain separate statements");
    };
    let ExpressionSyntax::EmptyArrayLiteral(array) = binding.initializer() else {
        panic!("the initializer should remain an empty array literal");
    };
    let array: &EmptyArrayLiteralExpressionSyntax = array;

    assert_token(array.left_bracket(), TokenKind::LeftBracket, "[");
    assert_token(array.right_bracket(), TokenKind::RightBracket, "]");
    let left_bracket = text.find('[').unwrap();
    let right_bracket = text.find(']').unwrap();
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
        .expect("the binding should preserve its explicit semicolon");
    let statement_start = text.find("let _").unwrap();
    let semicolon_start = text.find(';').unwrap();
    assert_span(semicolon.span(), semicolon_start, semicolon_start + 1);
    assert_span(binding.span(), statement_start, semicolon_start + 1);
}

#[test]
fn binding_initializer_uses_the_ordinary_call_argument_expression_grammar() {
    let module = parse_module("func discard() { let _ = consume([])\n}\n");
    let [StatementSyntax::Binding(binding)] = only_function(&module).body().statements() else {
        panic!("the function should contain one wildcard binding");
    };
    let ExpressionSyntax::Call(call) = binding.initializer() else {
        panic!("the initializer should remain a call expression");
    };
    let [argument] = call.arguments() else {
        panic!("the call should receive one ordinary empty-array expression");
    };
    let ExpressionSyntax::EmptyArrayLiteral(array) = argument.expression() else {
        panic!("the call should receive one ordinary empty-array expression");
    };

    assert_eq!(array.left_bracket().text(), "[");
    assert_eq!(array.right_bracket().text(), "]");
}

#[test]
fn malformed_binding_parts_receive_focused_diagnostics() {
    assert_parse_error(
        "func malformed() { let 0 = 1\n}\n",
        "0",
        "expected a binding pattern",
        "expected an identifier, `_`, or tuple pattern",
    );
    assert_parse_error(
        "func malformed() { let [value] = 1\n}\n",
        "[",
        "expected a binding pattern",
        "expected an identifier, `_`, or tuple pattern",
    );
    assert_parse_error(
        "func malformed() { let value 1\n}\n",
        "1",
        "expected binding-pattern punctuation",
        "expected `:`, `=`, `,`, or `)` after this binding pattern",
    );
    assert_parse_error(
        "func malformed() { let value\n}\n",
        "}",
        "expected binding-pattern punctuation",
        "expected `:`, `=`, `,`, or `)` after this binding pattern",
    );
    assert_parse_error(
        "func malformed() { let value: = 1\n}\n",
        ":",
        "expected a type expression after `:`",
        "this binding-pattern ascription has no type expression",
    );
    assert_parse_error(
        "func malformed() { let value: Int32\n}\n",
        "}",
        "expected `=` after binding pattern",
        "expected `=` after binding pattern here",
    );
    assert_parse_error(
        "func malformed() { let value = }\n",
        "=",
        "expected a binding initializer",
        "this `=` has no initializer expression",
    );
}

#[test]
fn contextual_spellings_remain_legal_binding_names() {
    let module =
        parse_module("func bind() { let let = 1\nvar var = 2\nlet var = 3\nvar let = 4\n}\n");
    let [StatementSyntax::Binding(let_let), StatementSyntax::Binding(var_var), StatementSyntax::Binding(let_var), StatementSyntax::Binding(var_let)] =
        only_function(&module).body().statements()
    else {
        panic!("the function should retain all contextual binding names");
    };

    assert_binding_introducer_and_name(let_let, false, "let");
    assert_binding_introducer_and_name(var_var, true, "var");
    assert_binding_introducer_and_name(let_var, false, "var");
    assert_binding_introducer_and_name(var_let, true, "let");
}

#[test]
fn binding_introducers_remain_ordinary_identifiers_in_expression_shapes() {
    let module = parse_module("func calls() { let()\nvar()\n}\n");
    let [StatementSyntax::Expression(let_call), StatementSyntax::Expression(var_call)] =
        only_function(&module).body().statements()
    else {
        panic!("call-shaped contextual spellings should remain expression statements");
    };

    for (statement, expected_name) in [(let_call, "let"), (var_call, "var")] {
        let ExpressionSyntax::Call(call) = statement.expression() else {
            panic!("the contextual spelling should remain an ordinary call expression");
        };
        assert!(matches!(
            call.callee(),
            ExpressionSyntax::Identifier(identifier) if identifier.name().text() == expected_name
        ));
        assert!(call.arguments().is_empty());
    }
}

#[test]
fn malformed_resolved_binding_definitions_retain_reference_context() {
    let texts = [
        "func main() { <<binding forms>>\n}\n",
        "<<binding forms>>=\nlet value: = 1\n",
    ];
    let (lexed_code_blocks, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("the function should contain its statement scrap reference");
    };
    let error = parse_resolved_statement_scrap_reference(&lexed_code_blocks, &graph, 0, reference)
        .expect_err("the malformed definition binding should be rejected");
    let diagnostic = error.diagnostic();

    assert_eq!(diagnostic.message(), "expected a type expression after `:`");
    assert_eq!(
        diagnostic.primary().span().source_id(),
        lexed_code_blocks[1].span().source_id()
    );
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert_eq!(
        diagnostic.secondary_labels()[0].message(),
        "scrap reference `binding forms` is parsed as statements here"
    );
    assert!(diagnostic.notes().iter().any(|note| {
        note.message() == "while parsing definition of statement scrap `binding forms`"
    }));
}

fn assert_binding_ascription(binding: &BindingStatementSyntax, atom: &str, type_name: &str) {
    assert_eq!(
        binding
            .pattern()
            .kind()
            .leaf_token()
            .expect("the helper receives a leaf binding")
            .text(),
        atom
    );
    let ascription = binding
        .pattern()
        .type_ascription()
        .expect("the pattern should retain its type ascription");
    assert_token(ascription.colon(), TokenKind::Colon, ":");
    assert!(matches!(
        ascription.type_expression(),
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == type_name
    ));
    assert_eq!(
        ascription.span(),
        Span::new(
            ascription.colon().span().source_id(),
            ascription.colon().span().start(),
            ascription.type_expression().span().end(),
        )
        .unwrap()
    );
}

fn assert_binding_introducer_and_name(
    binding: &BindingStatementSyntax,
    mutable: bool,
    expected_name: &str,
) {
    assert_eq!(
        matches!(binding.introducer(), BindingIntroducerSyntax::Var(_)),
        mutable
    );
    assert!(matches!(
        binding.pattern().kind(),
        BindingPatternKindSyntax::Identifier(token) if token.text() == expected_name
    ));
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function declaration");
    };

    function
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, start: usize, end: usize) {
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.end().offset(), end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the binding-statement fixture should parse as a module")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("binding-statement-syntax-contract.lace", text);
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
}

fn assert_parse_error(text: &str, unexpected: &str, message: &str, label: &str) {
    let error = parse_module_result(text).expect_err("the malformed binding should be rejected");
    let diagnostic = error.diagnostic();
    let binding_start = text.find("let ").unwrap();
    let unexpected_start = binding_start + text[binding_start..].find(unexpected).unwrap();

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), label);
    assert_span(
        diagnostic.primary().span(),
        unexpected_start,
        unexpected_start + unexpected.len(),
    );
}

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed_code_blocks = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("binding-scrap-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the whole test source should form one valid span");
            lace_lex::lex_code_block(source, span).expect("test source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed_code_blocks
        .iter()
        .map(chunk_code_block)
        .collect::<Vec<_>>();
    let graph = resolve_scraps_in_document(
        lexed_code_blocks
            .iter()
            .zip(&chunks)
            .map(|(lexed, chunks)| DocumentCodeBlock::new(lexed, chunks)),
    )
    .expect("the statement scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed_code_blocks[0],
        chunks[0]
            .module_chunk()
            .expect("the reference block should contain a module chunk"),
    )
    .expect("the reference module should parse");

    (lexed_code_blocks, graph, module)
}
