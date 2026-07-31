//! Concrete-syntax contracts for compiler-bound Core operation claims.
//!
//! `core(role) func ...;` gives compiler-distributed Core source a bodyless,
//! source-visible operation contract. Parsing preserves the complete callable
//! shape and exact source coordinates, but grants no role meaning or trusted
//! provenance. These tests keep that syntax distinct from both ordinary
//! functions with Lace bodies and target-facility operations.

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax};

#[test]
fn a_core_operation_preserves_its_prefix_signature_terminator_and_spans() {
    let source = "core /* gap */ ( byte_from_int32 ) func byte(value: Int32) \
                  -> Result<Byte, IntegerConversionError> ;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::CoreFunction(declaration)] = module.declarations() else {
        panic!("the module should retain one compiler-bound Core operation claim");
    };

    assert_source_span(module.span(), source, source.trim_end());
    assert_source_span(declaration.span(), source, source.trim_end());
    assert_eq!(declaration.prefix().core_token().text(), "core");
    assert_eq!(declaration.prefix().role().text(), "byte_from_int32");
    assert_source_span(
        declaration.prefix().span(),
        source,
        "core /* gap */ ( byte_from_int32 )",
    );

    let signature = declaration.signature();
    assert_eq!(signature.func_token().text(), "func");
    assert_eq!(signature.name().text(), "byte");
    assert_eq!(signature.parameters().parameters().len(), 1);
    let parameter = &signature.parameters().parameters()[0];
    assert!(parameter.external_label().is_none());
    assert_eq!(parameter.internal_name().text(), "value");
    assert_identifier(
        parameter
            .type_expression()
            .expect("the operation parameter should preserve its annotation"),
        "Int32",
    );
    assert_source_span(
        signature.return_type().type_expression().span(),
        source,
        "Result<Byte, IntegerConversionError>",
    );
    assert_eq!(declaration.terminator().text(), ";");
}

#[test]
fn core_operation_words_remain_contextual_outside_a_module_level_claim() {
    let source = "func core(func value: Int32) -> Int32 { return core(func: value) }\n\
                  core(core) func func(value: Int32) -> Int32;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Function(ordinary), DeclarationSyntax::CoreFunction(claim)] =
        module.declarations()
    else {
        panic!("Core operation words should retain their position-specific meanings");
    };

    assert_eq!(ordinary.name().text(), "core");
    let [lace_syntax::StatementSyntax::Return(return_statement)] = ordinary.body().statements()
    else {
        panic!("the ordinary function should retain its return statement");
    };
    let ExpressionSyntax::Call(call) = return_statement
        .expression()
        .expect("the return statement should retain its expression")
    else {
        panic!("core(func: value) inside a body should remain an ordinary call");
    };
    assert_identifier(call.callee(), "core");

    assert_eq!(claim.prefix().role().text(), "core");
    assert_eq!(claim.signature().name().text(), "func");
}

#[test]
fn malformed_core_operation_claims_fail_at_the_offending_token() {
    for (source, message, offending) in [
        ("core(observe) func ;", "expected Core operation name", ";"),
        (
            "core(observe) func true(value: Int32) -> Int32;",
            "built-in literal `true` cannot be used as the Core operation name",
            "true",
        ),
        (
            "core(observe) func f<T>(value: T) -> T;",
            "expected opening parameter parenthesis",
            "<",
        ),
        ("core(observe) func f(value: Int32);", "expected `->`", ";"),
        (
            "core(observe) func f(value: Int32) -> Int32 {}",
            "expected `;` after Core operation declaration",
            "{",
        ),
        (
            "core(observe) func f(value: Int32) -> Int32\nfunc next() -> Unit {}",
            "expected `;` after Core operation declaration",
            "func",
        ),
        (
            "implement Unit { core(observe) func f(value: Int32) -> Int32; }",
            "expected a declaration",
            "core",
        ),
    ] {
        assert_parse_error(source, message, offending);
    }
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
    let error = parse_module_result(source).expect_err("the malformed Core syntax should fail");
    assert_eq!(error.diagnostic().message(), expected_message);

    let offending_start = source
        .rfind(offending_text)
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
    parse_module_result(source).expect("the Core operation syntax contract should parse")
}

fn parse_module_result(source_text: &str) -> Result<ModuleSyntax, lace_syntax::ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("core-function-syntax-contract.lace", source_text);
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
