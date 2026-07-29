//! Public CST contracts for the first tuple binding-pattern surface.
//!
//! Tuple binding syntax preserves the product punctuation, source-order child
//! patterns, and optional whole-pattern ascription independently from the
//! initializer. The parser recognizes recursive structure so semantic checking
//! can diagnose deliberately deferred nested patterns without losing the
//! programmer's source shape.

use lace_lex::TokenKind;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    BindingPatternKindSyntax, DeclarationSyntax, ExpressionSyntax, ModuleSyntax, ParseError,
    StatementSyntax,
};

#[test]
fn tuple_patterns_preserve_order_wildcards_nesting_and_whole_ascription() {
    let source = "func split() {\n\
                      let (left, _, (middle, right)): Tuple<Int32, Unit, Tuple<Int32, Int32>> = value\n\
                  }\n";
    let module = parse_module(source);
    let [StatementSyntax::Binding(binding)] = only_function(&module).body().statements() else {
        panic!("split should contain one binding statement")
    };
    let BindingPatternKindSyntax::Tuple(tuple) = binding.pattern().kind() else {
        panic!("the binding receiver should retain its tuple structure")
    };
    let [left, wildcard, nested] = tuple.elements() else {
        panic!("the outer tuple should preserve its three child patterns")
    };

    assert_eq!(tuple.left_parenthesis().kind(), &TokenKind::LeftParenthesis);
    assert_eq!(
        tuple.right_parenthesis().kind(),
        &TokenKind::RightParenthesis
    );
    assert_eq!(tuple.comma_tokens().len(), 2);
    assert!(matches!(
        left.kind(),
        BindingPatternKindSyntax::Identifier(name) if name.text() == "left"
    ));
    assert!(matches!(
        wildcard.kind(),
        BindingPatternKindSyntax::Wildcard(token) if token.text() == "_"
    ));
    let BindingPatternKindSyntax::Tuple(nested_tuple) = nested.kind() else {
        panic!("the third child should retain its nested tuple pattern")
    };
    assert!(matches!(
        nested_tuple.elements(),
        [middle, right]
            if matches!(
                middle.kind(),
                BindingPatternKindSyntax::Identifier(name) if name.text() == "middle"
            ) && matches!(
                right.kind(),
                BindingPatternKindSyntax::Identifier(name) if name.text() == "right"
            )
    ));
    assert!(left.type_ascription().is_none());
    assert!(wildcard.type_ascription().is_none());
    assert!(nested.type_ascription().is_none());

    let ascription = binding
        .pattern()
        .type_ascription()
        .expect("the complete tuple pattern should retain its ascription");
    assert_eq!(ascription.colon().text(), ":");
    assert!(matches!(
        ascription.type_expression(),
        ExpressionSyntax::GenericApplication(_)
    ));
    assert_eq!(
        binding.pattern().span().start().offset(),
        source.find("(left").unwrap()
    );
    assert_eq!(
        binding.pattern().span().end().offset(),
        source.find(" = value").unwrap()
    );
}

#[test]
fn tuple_elements_may_retain_ascriptions_for_semantic_diagnostics() {
    let module =
        parse_module("func split() { let (left: Int32, right): Tuple<Int32, Int32> = value }\n");
    let [StatementSyntax::Binding(binding)] = only_function(&module).body().statements() else {
        panic!("split should contain one binding")
    };
    let BindingPatternKindSyntax::Tuple(tuple) = binding.pattern().kind() else {
        panic!("the receiver should be a tuple pattern")
    };
    let [left, right] = tuple.elements() else {
        panic!("the tuple should preserve both child patterns")
    };

    assert_eq!(
        left.type_ascription()
            .expect("the first child should retain its ascription")
            .type_expression()
            .span()
            .start()
            .offset(),
        "func split() { let (left: ".len()
    );
    assert!(right.type_ascription().is_none());
    assert!(binding.pattern().type_ascription().is_some());
}

#[test]
fn empty_singleton_and_missing_separator_patterns_receive_focused_diagnostics() {
    assert_parse_error(
        "func invalid() { let () = () }\n",
        "empty tuple binding patterns are not implemented yet",
    );
    assert_parse_error(
        "func invalid() { let (value,) = Tuple(1) }\n",
        "singleton tuple binding patterns are not implemented yet",
    );
    assert_parse_error(
        "func invalid() { let (left right) = (1, 2) }\n",
        "expected `,` or `)` after tuple binding element",
    );
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the fixture should contain one function")
    };
    function
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the tuple binding fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source(file!(), text);
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let range = chunks
        .module_chunk()
        .expect("the fixture should contain one module chunk");
    lace_syntax::parse_module_chunk(&lexed, range)
}

fn assert_parse_error(text: &str, expected_message: &str) {
    let error = parse_module_result(text).expect_err("the tuple pattern should be rejected");
    assert_eq!(error.diagnostic().message(), expected_message);
}
