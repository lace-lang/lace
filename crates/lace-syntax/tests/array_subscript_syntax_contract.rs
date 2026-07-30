//! Public CST contracts for postfix subscript-access syntax.
//!
//! A **subscript access** applies a bracketed, source-ordered argument list to
//! an already parsed base expression. Syntax preserves the general list shape:
//! empty and multi-argument forms remain representable so semantic checking can
//! explain why the fixed `Array` subset accepts exactly one index. Keeping this
//! operation in the common postfix loop also makes calls, generic applications,
//! member access, and subscripts compose strictly from left to right.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ExpressionSyntax, FunctionDeclarationSyntax, ModuleSyntax, ParseError,
    StatementSyntax,
};

#[test]
fn arguments_delimiters_and_trailing_comma_remain_source_faithful() {
    let text = "func inspect(values: Values) {\n\
                    let empty = values[]\n\
                    let selected = values[first, second + offset,]\n\
                }\n";
    let module = parse_module(text);
    let [StatementSyntax::Binding(empty), StatementSyntax::Binding(selected)] =
        only_function(&module).body().statements()
    else {
        panic!("the function should retain both bindings");
    };
    let ExpressionSyntax::SubscriptAccess(empty) = empty.initializer() else {
        panic!("the empty bracket list should remain a subscript access");
    };
    let ExpressionSyntax::SubscriptAccess(selected) = selected.initializer() else {
        panic!("the nonempty bracket list should remain a subscript access");
    };

    assert_identifier(empty.base(), "values");
    assert!(empty.arguments().is_empty());
    assert!(empty.comma_tokens().is_empty());
    assert_eq!(empty.left_bracket().text(), "[");
    assert_eq!(empty.right_bracket().text(), "]");

    assert_identifier(selected.base(), "values");
    assert_eq!(selected.arguments().len(), 2);
    assert_eq!(selected.comma_tokens().len(), 2);
    assert!(matches!(
        selected.arguments()[1].expression(),
        ExpressionSyntax::InfixOperatorSequence(_)
    ));
    assert_span_text(selected.span(), text, "values[first, second + offset,]");
    assert_eq!(
        selected.comma_tokens()[1].span().start().offset(),
        text.rfind(',').expect("the fixture has a trailing comma"),
    );
}

#[test]
fn labeled_arguments_keep_each_label_colon_and_value_together() {
    let text = "func inspect(values: Values) {\n\
                    let selected = values[row: first, column: second + offset,]\n\
                }\n";
    let module = parse_module(text);
    let [StatementSyntax::Binding(selected)] = only_function(&module).body().statements() else {
        panic!("the function should retain its binding");
    };
    let ExpressionSyntax::SubscriptAccess(selected) = selected.initializer() else {
        panic!("the bracket list should remain a subscript access");
    };
    let [row, column] = selected.arguments() else {
        panic!("the subscript should retain both labeled arguments");
    };

    assert_eq!(
        row.external_label()
            .expect("the first argument has a label")
            .text(),
        "row"
    );
    assert_eq!(
        row.colon().expect("the first label has a colon").text(),
        ":"
    );
    assert_identifier(row.expression(), "first");
    assert_eq!(
        column
            .external_label()
            .expect("the second argument has a label")
            .text(),
        "column"
    );
    assert!(matches!(
        column.expression(),
        ExpressionSyntax::InfixOperatorSequence(_)
    ));
    assert_eq!(selected.comma_tokens().len(), 2);
    assert_span_text(row.span(), text, "row: first");
    assert_span_text(column.span(), text, "column: second + offset");
}

#[test]
fn postfix_edges_chain_from_left_to_right() {
    let text = "func inspect() { return source<Kind>(seed)[first].field[second](third) }\n";
    let module = parse_module(text);
    let [StatementSyntax::Return(returned)] = only_function(&module).body().statements() else {
        panic!("the function should contain one return statement");
    };
    let ExpressionSyntax::Call(final_call) = returned.expression().expect("return has a value")
    else {
        panic!("the final postfix edge should be the call");
    };
    let ExpressionSyntax::SubscriptAccess(second_subscript) = final_call.callee() else {
        panic!("the call should apply to the second subscript result");
    };
    let ExpressionSyntax::MemberAccess(member) = second_subscript.base() else {
        panic!("the second subscript should apply to the selected field");
    };
    let ExpressionSyntax::SubscriptAccess(first_subscript) = member.base() else {
        panic!("member access should follow the first subscript");
    };
    let ExpressionSyntax::Call(initial_call) = first_subscript.base() else {
        panic!("the first subscript should follow the initial call");
    };
    let ExpressionSyntax::GenericApplication(specialized_source) = initial_call.callee() else {
        panic!("the initial call should follow generic application");
    };

    assert_identifier(specialized_source.base(), "source");
    assert_span_text(first_subscript.span(), text, "source<Kind>(seed)[first]");
    assert_span_text(
        second_subscript.span(),
        text,
        "source<Kind>(seed)[first].field[second]",
    );
    assert_span_text(
        final_call.span(),
        text,
        "source<Kind>(seed)[first].field[second](third)",
    );
}

#[test]
fn prefix_brackets_and_contextual_array_types_keep_their_distinct_meanings() {
    let module = parse_module(
        "alias Row = Array [2] Int32\n\
         func inspect(values: Values) {\n\
             let literal_element = [first, second][0]\n\
             let stored_element = values[1]\n\
         }\n",
    );
    let [DeclarationSyntax::Alias(alias), DeclarationSyntax::Function(function)] =
        module.declarations()
    else {
        panic!("the module should retain the alias and function");
    };
    assert!(matches!(alias.value(), ExpressionSyntax::ArrayType(_)));

    let [StatementSyntax::Binding(literal_element), StatementSyntax::Binding(stored_element)] =
        function.body().statements()
    else {
        panic!("the function should retain both element selections");
    };
    let ExpressionSyntax::SubscriptAccess(literal_element) = literal_element.initializer() else {
        panic!("a literal may serve as a postfix subscript base");
    };
    assert!(matches!(
        literal_element.base(),
        ExpressionSyntax::ArrayLiteral(_)
    ));
    let ExpressionSyntax::SubscriptAccess(stored_element) = stored_element.initializer() else {
        panic!("an identifier followed by brackets should be a subscript access");
    };
    assert_identifier(stored_element.base(), "values");
}

#[test]
fn malformed_subscript_delimiters_receive_a_focused_diagnostic() {
    for source in [
        "func inspect(values: Values) { let value = values[0) }\n",
        "func inspect(values: Values) { let value = values[0 }\n",
    ] {
        let error = parse_module_result(source).expect_err("an opened subscript requires `]`");
        assert_eq!(
            error.diagnostic().message(),
            "expected `]` to close subscript access"
        );
        assert_eq!(
            error.diagnostic().primary().message(),
            "this subscript argument list has no closing delimiter"
        );
    }
}

fn only_function(module: &ModuleSyntax) -> &FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function");
    };
    function
}

fn assert_identifier(expression: &ExpressionSyntax, expected: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected identifier `{expected}`");
    };
    assert_eq!(identifier.name().text(), expected);
}

fn assert_span_text(span: Span, source: &str, expected: &str) {
    assert_eq!(
        &source[span.start().offset()..span.end().offset()],
        expected
    );
}

fn parse_module(text: &str) -> ModuleSyntax {
    parse_module_result(text).expect("the subscript syntax fixture should parse")
}

fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("array-subscript-syntax-contract.lace", text);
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
