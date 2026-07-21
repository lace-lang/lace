//! Concrete-syntax contracts for compiler-bound kernel declarations.
//!
//! A kernel declaration is an internal source claim, not proof that its input
//! is trusted. These tests keep that claim lossless and deliberately distinct
//! from every ordinary declaration form. Semantic authority is tested by
//! `lace-sema`; this layer is responsible only for exact source structure.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, KernelDeclarationKindSyntax, ModuleSyntax};

#[test]
fn kernel_type_and_function_forms_preserve_every_structural_token_and_span() {
    let source = "kernel(int32_type) type Int32;\n\
                  kernel(checked_add_int32) func add(left: Int32, right: Int32) -> Int32;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Kernel(type_declaration), DeclarationSyntax::Kernel(function_declaration)] =
        module.declarations()
    else {
        panic!("the module should contain one kernel type and one kernel function");
    };

    assert_source_span(module.span(), source, source.trim_end());

    let prefix = type_declaration.prefix();
    assert_eq!(prefix.kernel_token().text(), "kernel");
    assert_eq!(prefix.left_parenthesis().text(), "(");
    assert_eq!(prefix.role().text(), "int32_type");
    assert_eq!(prefix.right_parenthesis().text(), ")");
    assert_source_span(prefix.span(), source, "kernel(int32_type)");
    assert_source_span(
        type_declaration.span(),
        source,
        "kernel(int32_type) type Int32;",
    );

    let KernelDeclarationKindSyntax::Type(binding) = type_declaration.kind() else {
        panic!("the first kernel declaration should retain its type form");
    };
    assert_eq!(binding.type_token().text(), "type");
    assert_eq!(binding.name().text(), "Int32");
    assert_eq!(binding.terminator().text(), ";");
    assert_source_span(binding.span(), source, "type Int32;");

    let prefix = function_declaration.prefix();
    assert_eq!(prefix.kernel_token().text(), "kernel");
    assert_eq!(prefix.left_parenthesis().text(), "(");
    assert_eq!(prefix.role().text(), "checked_add_int32");
    assert_eq!(prefix.right_parenthesis().text(), ")");
    assert_source_span(prefix.span(), source, "kernel(checked_add_int32)");
    assert_source_span(
        function_declaration.span(),
        source,
        "kernel(checked_add_int32) func add(left: Int32, right: Int32) -> Int32;",
    );

    let KernelDeclarationKindSyntax::Function(function) = function_declaration.kind() else {
        panic!("the second kernel declaration should retain its function form");
    };
    let signature = function.signature();
    assert_eq!(signature.func_token().text(), "func");
    assert_eq!(signature.name().text(), "add");
    assert_source_span(
        signature.span(),
        source,
        "func add(left: Int32, right: Int32) -> Int32",
    );

    let parameters = signature.parameters();
    assert_eq!(parameters.left_parenthesis().text(), "(");
    assert_eq!(parameters.right_parenthesis().text(), ")");
    assert_eq!(parameters.comma_tokens().len(), 1);
    assert_eq!(parameters.comma_tokens()[0].text(), ",");
    assert_eq!(parameters.parameters().len(), 2);
    assert_eq!(parameters.parameters()[0].internal_name().text(), "left");
    assert_eq!(parameters.parameters()[0].colon().unwrap().text(), ":");
    assert_identifier(
        parameters.parameters()[0].type_expression().unwrap(),
        "Int32",
    );
    assert_eq!(parameters.parameters()[1].internal_name().text(), "right");
    assert_eq!(parameters.parameters()[1].colon().unwrap().text(), ":");
    assert_identifier(
        parameters.parameters()[1].type_expression().unwrap(),
        "Int32",
    );

    assert_eq!(signature.return_type().arrow().text(), "->");
    assert_identifier(signature.return_type().type_expression(), "Int32");
    assert_eq!(function.terminator().text(), ";");
    assert_source_span(
        function.span(),
        source,
        "func add(left: Int32, right: Int32) -> Int32;",
    );
}

#[test]
fn kernel_words_remain_contextual_identifiers_outside_the_top_level_prefix() {
    let source = "func kernel(type: type) -> type { return type }\n\
                  func use(kernel: type) -> type { return kernel(kernel) }\n\
                  kernel(kernel) type type;\n\
                  kernel(func) func type(kernel: type) -> type;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Function(named_kernel), DeclarationSyntax::Function(use_kernel), DeclarationSyntax::Kernel(kernel_type), DeclarationSyntax::Kernel(kernel_function)] =
        module.declarations()
    else {
        panic!("contextual words should not become globally reserved tokens");
    };

    assert_eq!(named_kernel.name().text(), "kernel");
    assert_eq!(
        named_kernel.parameters().parameters()[0]
            .internal_name()
            .text(),
        "type"
    );
    assert_identifier(
        named_kernel.parameters().parameters()[0]
            .type_expression()
            .unwrap(),
        "type",
    );
    assert_eq!(
        use_kernel.parameters().parameters()[0]
            .internal_name()
            .text(),
        "kernel"
    );
    let [lace_syntax::StatementSyntax::Return(return_statement)] = use_kernel.body().statements()
    else {
        panic!("the ordinary function should retain its return statement");
    };
    let ExpressionSyntax::Call(call) = return_statement.expression().unwrap() else {
        panic!("kernel(kernel) inside a body should remain an ordinary call");
    };
    assert_identifier(call.callee(), "kernel");

    assert_eq!(kernel_type.prefix().role().text(), "kernel");
    let KernelDeclarationKindSyntax::Type(kernel_type) = kernel_type.kind() else {
        panic!("the third declaration should be a kernel type");
    };
    assert_eq!(kernel_type.name().text(), "type");

    assert_eq!(kernel_function.prefix().role().text(), "func");
    let KernelDeclarationKindSyntax::Function(kernel_function) = kernel_function.kind() else {
        panic!("the fourth declaration should be a kernel function");
    };
    assert_eq!(kernel_function.signature().name().text(), "type");
    assert_eq!(
        kernel_function.signature().parameters().parameters()[0]
            .internal_name()
            .text(),
        "kernel"
    );
}

#[test]
fn malformed_kernel_heads_and_signatures_fail_at_the_offending_token() {
    for (source, message, offending) in [
        (
            "kernel role) type Unit;",
            "expected `(` after `kernel`",
            "role",
        ),
        (
            "kernel[role] type Unit;",
            "expected `(` after `kernel`",
            "[",
        ),
        ("kernel() type Unit;", "expected kernel role", ")"),
        ("kernel(0) type Unit;", "expected kernel role", "0"),
        (
            "kernel(role type Unit;",
            "expected `)` after kernel role",
            "type",
        ),
        (
            "kernel(role] type Unit;",
            "expected `)` after kernel role",
            "]",
        ),
        (
            "kernel(role) struct Unit {}",
            "expected a kernel declaration kind",
            "struct",
        ),
        ("kernel(role) type ;", "expected kernel type name", ";"),
        (
            "kernel(role) type true;",
            "built-in literal `true` cannot be used as the kernel type name",
            "true",
        ),
        ("kernel(role) func ;", "expected kernel function name", ";"),
        (
            "kernel(role) func f;",
            "expected opening parameter parenthesis",
            ";",
        ),
        ("kernel(role) func f() Int32;", "expected `->`", "Int32"),
        ("kernel(role) func f() -> ;", "expected an expression", ";"),
        (
            "kernel(role) func f<T>() -> T;",
            "expected opening parameter parenthesis",
            "<",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }
}

#[test]
fn kernel_and_ordinary_declaration_forms_are_not_interchangeable() {
    for (source, message, offending) in [
        (
            "kernel(role) type Unit {}",
            "expected `;` after kernel declaration",
            "{",
        ),
        (
            "kernel(role) func f() -> Unit {}",
            "expected `;` after kernel declaration",
            "{",
        ),
        (
            "kernel(role) type Unit\nfunc next() -> Unit {}",
            "expected `;` after kernel declaration",
            "func",
        ),
        ("func ordinary() -> Unit;", "expected `{`", ";"),
        (
            "implement Unit { kernel(role) type Hidden; }",
            "expected a declaration",
            "kernel",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }

    let module = parse_module("func ordinary() -> Unit {}\n");
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("an ordinary function with a body should retain its ordinary CST node");
    };
    assert_eq!(function.body().left_brace().text(), "{");
    assert_eq!(function.body().right_brace().text(), "}");
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };
    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_source_span(span: Span, complete_source: &str, expected_text: &str) {
    let expected_start = complete_source
        .find(expected_text)
        .expect("the expected span text should occur in the complete source");
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_text.len());
}

fn assert_parse_error(source: &str, expected_message: &str, offending_text: &str) {
    let error = parse_module_result(source).expect_err("the malformed kernel syntax should fail");
    assert_eq!(error.diagnostic().message(), expected_message);

    let offending_start = source
        .find(offending_text)
        .expect("the offending text should occur in the source");
    assert_eq!(
        error.diagnostic().primary().span().start().offset(),
        offending_start
    );
    assert_eq!(
        error.diagnostic().primary().span().end().offset(),
        offending_start + offending_text.len()
    );
}

fn parse_module(source: &str) -> ModuleSyntax {
    parse_module_result(source).expect("the kernel syntax contract should parse")
}

fn parse_module_result(source_text: &str) -> Result<ModuleSyntax, lace_syntax::ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("kernel-declaration-syntax-contract.lace", source_text);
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
