//! Public CST contracts for fixed-array literal syntax.
//!
//! Array literals preserve their complete initializer sequence rather than
//! encoding only the empty special case. Elements remain in written evaluation
//! order, while every separator—including an optional trailing comma—retains
//! its own token and span. Nested delimiters and infix sequences belong to one
//! element because the surrounding comma or closing bracket is the structural
//! boundary.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, FunctionDeclarationSyntax, ModuleSyntax, ParseError,
    StatementSyntax,
};

#[test]
fn empty_and_nonempty_literals_share_one_source_faithful_shape() {
    let module = parse_module(
        "func fixture() {\n\
             let empty = []\n\
             let values = [first, second + third, call(fourth)]\n\
         }\n",
    );
    let [StatementSyntax::Binding(empty), StatementSyntax::Binding(values)] =
        only_function(&module).body().statements()
    else {
        panic!("the module should retain both bindings");
    };
    let ExpressionSyntax::ArrayLiteral(empty) = empty.initializer() else {
        panic!("the empty initializer should be an array literal");
    };
    let ExpressionSyntax::ArrayLiteral(values) = values.initializer() else {
        panic!("the nonempty initializer should be an array literal");
    };

    assert!(empty.elements().is_empty());
    assert!(empty.comma_tokens().is_empty());
    assert_eq!(empty.left_bracket().text(), "[");
    assert_eq!(empty.right_bracket().text(), "]");

    assert_eq!(values.elements().len(), 3);
    assert_eq!(values.comma_tokens().len(), 2);
    assert!(matches!(
        values.elements()[1],
        ExpressionSyntax::InfixOperatorSequence(_)
    ));
    assert!(matches!(values.elements()[2], ExpressionSyntax::Call(_)));
}

#[test]
fn nested_literals_and_tuples_stop_at_their_own_delimiters() {
    let module = parse_module("func fixture() { let matrix = [[1, 2], (3, 4), [5]] }\n");
    let ExpressionSyntax::ArrayLiteral(outer) = only_initializer(&module) else {
        panic!("the initializer should retain its outer array");
    };
    let [ExpressionSyntax::ArrayLiteral(first), ExpressionSyntax::Tuple(second), ExpressionSyntax::ArrayLiteral(third)] =
        outer.elements()
    else {
        panic!("nested expressions should retain their exact structural kinds");
    };

    assert_eq!(first.elements().len(), 2);
    assert_eq!(second.elements().len(), 2);
    assert_eq!(third.elements().len(), 1);
}

#[test]
fn repeated_literals_retain_one_element_one_count_and_their_separator() {
    let module = parse_module(
        "func fixture() {\n\
             let zero = [make(); 0]\n\
             let matrix = [[1; columns]; rows]\n\
         }\n",
    );
    let [StatementSyntax::Binding(zero), StatementSyntax::Binding(matrix)] =
        only_function(&module).body().statements()
    else {
        panic!("the module should retain both repeated-array bindings");
    };
    let ExpressionSyntax::RepeatedArray(zero) = zero.initializer() else {
        panic!("a semicolon-delimited initializer should be a repeated array");
    };
    let ExpressionSyntax::RepeatedArray(matrix) = matrix.initializer() else {
        panic!("the outer semicolon-delimited initializer should be a repeated array");
    };
    let ExpressionSyntax::RepeatedArray(inner) = matrix.element() else {
        panic!("a repeated array may itself be the copied element");
    };

    assert!(matches!(zero.element(), ExpressionSyntax::Call(_)));
    assert!(matches!(zero.count(), ExpressionSyntax::IntegerLiteral(_)));
    assert_eq!(zero.semicolon_token().text(), ";");
    assert_eq!(zero.left_bracket().text(), "[");
    assert_eq!(zero.right_bracket().text(), "]");
    assert!(matches!(
        inner.element(),
        ExpressionSyntax::IntegerLiteral(_)
    ));
    assert!(matches!(inner.count(), ExpressionSyntax::Identifier(_)));
    assert!(matches!(matrix.count(), ExpressionSyntax::Identifier(_)));
}

#[test]
fn trailing_comma_is_retained_without_creating_an_element() {
    let text = "func fixture() { let values = [one, two,] }\n";
    let module = parse_module(text);
    let ExpressionSyntax::ArrayLiteral(array) = only_initializer(&module) else {
        panic!("the initializer should be an array literal");
    };

    assert_eq!(array.elements().len(), 2);
    assert_eq!(array.comma_tokens().len(), 2);
    assert_eq!(
        array.comma_tokens()[1].span().start().offset(),
        text.rfind(',').unwrap(),
    );
}

#[test]
fn dictionary_and_unclosed_forms_receive_focused_diagnostics() {
    for source in [
        "func fixture() { let names = [:] }\n",
        "func fixture() { let names = [\"role\": \"engineer\"] }\n",
        "func fixture() { let names = [role: engineer] }\n",
    ] {
        let dictionary = parse_module_result(source)
            .expect_err("dictionary syntax remains outside the fixed-array increment");
        assert_eq!(
            dictionary.diagnostic().message(),
            "dictionary literals are not implemented yet"
        );
        assert_eq!(
            dictionary.diagnostic().primary().message(),
            "this colon cannot separate an array element from another expression"
        );
    }

    let unclosed = parse_module_result("func fixture() { let values = [one, two\n")
        .expect_err("an opened array requires a closing bracket");
    assert_eq!(
        unclosed.diagnostic().message(),
        "expected `]` to close array literal"
    );

    let empty_unclosed = parse_module_result("func fixture() { let values = [")
        .expect_err("a bare opening array bracket requires a closing bracket");
    assert_eq!(
        empty_unclosed.diagnostic().message(),
        "expected `]` to close array literal"
    );

    for source in [
        "func fixture() { let values = [; 3] }\n",
        "func fixture() { let values = [one;] }\n",
        "func fixture() { let values = [one; 2, three] }\n",
    ] {
        parse_module_result(source)
            .expect_err("a repeated array requires exactly one element and one count");
    }
}

fn only_initializer(module: &ModuleSyntax) -> &ExpressionSyntax {
    let [StatementSyntax::Binding(binding)] = only_function(module).body().statements() else {
        panic!("the function should contain one binding");
    };
    binding.initializer()
}

fn only_function(module: &ModuleSyntax) -> &FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function");
    };
    function
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the array-literal fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("array-literal-syntax-contract.lace", text);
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
}
