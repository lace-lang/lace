//! Black-box contracts for the initial permanent String value slice.
//!
//! Plain-literal decoding precedes contextual type materialization. Malformed
//! escape spellings therefore receive one exact source-owned diagnostic, while
//! reserved interpolation is rejected even earlier by the lexer. With Core
//! active, decoded bytes become ordinary copyable values: they synthesize the
//! permanent String type, cross calls and returns, and support exact length and
//! checked-code-unit observations. These tests inspect public HIR evidence
//! rather than relying on a storage representation reserved for the next
//! increment.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_module, check_semantic_program, CheckedProgram, EnvironmentModuleRole,
    EnvironmentModuleSyntaxInput, HIRCallArgument, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, HIRStringBoundsEvidence, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput, SemanticError,
    SemanticProgramCheckError, SemanticProgramInput, StringOperation, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn plain_literals_retain_exact_utf8_length_and_scalar_provenance() {
    let source = r#"func literal() -> String { return "A\u{e9}\0" }
func copy(value: String) -> String { return value }
func copy_empty() -> String { return copy("") }
func copy_ascii() -> String { return copy("Lace") }
func copy_nul() -> String { return copy("a\0b") }
func copy_non_ascii() -> String { return copy("\u{e9}") }
func count() -> Int { return Core.utf8_code_unit_count(of: "A\u{e9}\0") }
func code_unit() -> Byte { return Core.utf8_code_unit(of: "A\u{e9}", at: 2) }
func dynamic(text: String, index: Int) -> Byte {
    return Core.utf8_code_unit(of: text, at: index)
}
"#;
    let checked = check_with_core(CORE_SOURCE, source)
        .expect("plain literal values and exact observations should check");
    let literal = returned_expression(function_named(&checked, "literal"));
    let HIRExpression::StringLiteral(literal) = transparent_identity(literal) else {
        panic!("the literal function should return decoded String HIR");
    };
    assert_eq!(
        literal.checked_type(),
        checked
            .core()
            .string_type()
            .expect("Core activation publishes String")
            .checked_type(),
        "the bare `String` spelling must project the exact authenticated Core identity",
    );
    assert_eq!(literal.utf8_code_units(), b"A\xc3\xa9\0");
    assert_eq!(literal.utf8_code_unit_count(), 4);
    assert_eq!(
        literal
            .scalar_provenance()
            .iter()
            .map(|origin| origin.utf8_code_unit_range())
            .collect::<Vec<_>>(),
        [0..1, 1..3, 3..4],
    );
    assert_eq!(
        literal.source_span_for_code_unit(2),
        Some(literal.scalar_provenance()[1].source_span()),
    );

    for (function, expected) in [
        ("copy_empty", &b""[..]),
        ("copy_ascii", &b"Lace"[..]),
        ("copy_nul", &b"a\0b"[..]),
        ("copy_non_ascii", &b"\xc3\xa9"[..]),
    ] {
        let HIRExpression::Call(call) =
            transparent_identity(returned_expression(function_named(&checked, function)))
        else {
            panic!("`{function}` should return the result of invoking `copy`");
        };
        assert_eq!(call.callee_name(), "copy");
        assert_eq!(call.checked_type(), literal.checked_type());
        let [HIRCallArgument::Value(argument)] = call.arguments() else {
            panic!("copy should receive one ordinary String value");
        };
        let HIRExpression::StringLiteral(argument) = transparent_identity(argument) else {
            panic!("the copied argument should retain its exact literal value");
        };
        assert_eq!(argument.utf8_code_units(), expected);
        assert_eq!(argument.checked_type(), literal.checked_type());
    }

    let HIRExpression::StringCodeUnitCount(count) =
        transparent_identity(returned_expression(function_named(&checked, "count")))
    else {
        panic!("the exact count operation should specialize into String HIR");
    };
    assert_eq!(
        count.operation().operation(),
        StringOperation::UTF8CodeUnitCount
    );
    let HIRExpression::StringLiteral(count_operand) = count.operand() else {
        panic!("count should retain evaluation of its literal operand");
    };
    assert_eq!(count_operand.utf8_code_unit_count(), 4);

    let HIRExpression::StringCodeUnit(code_unit) =
        transparent_identity(returned_expression(function_named(&checked, "code_unit")))
    else {
        panic!("the exact index operation should specialize into String HIR");
    };
    assert_eq!(
        code_unit.operation().operation(),
        StringOperation::UTF8CodeUnitAt
    );
    assert_eq!(
        code_unit.bounds_evidence(),
        HIRStringBoundsEvidence::KnownInBounds
    );

    let HIRExpression::StringCodeUnit(dynamic) =
        transparent_identity(returned_expression(function_named(&checked, "dynamic")))
    else {
        panic!("a dynamic index should retain checked String operation HIR");
    };
    assert_eq!(
        dynamic.bounds_evidence(),
        HIRStringBoundsEvidence::RuntimeGuardRequired
    );
    assert_eq!(
        checked
            .string_operations()
            .operations()
            .map(|operation| operation.id().operation())
            .collect::<Vec<_>>(),
        StringOperation::ALL,
    );
}

#[test]
fn context_free_literals_infer_string_generic_arguments() {
    let checked = check_with_core(
        CORE_SOURCE,
        "func identity<T>(value: T) -> T { return value }\n\
         func infer() -> Unit {\n\
             let _ = identity(\"hello\")\n\
             return\n\
         }\n",
    )
    .expect("a plain literal should infer `T = Core.String` without result context");
    let infer = function_named(&checked, "infer");
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = infer.body().statements()
    else {
        panic!("the inference fixture should discard one call before returning");
    };
    let HIRExpression::Call(call) = transparent_identity(binding.initializer()) else {
        panic!("the discarded expression should retain the selected generic call");
    };
    let string = checked
        .core()
        .string_type()
        .expect("Core activation publishes String")
        .checked_type();
    assert_eq!(call.checked_type(), string);
    let environment = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected generic call should retain its inferred frame");
    let [argument] = environment.arguments() else {
        panic!("identity should infer one generic type argument");
    };
    assert_eq!(
        checked.types().project_type_normal_form(argument),
        Some(string),
    );
    let [HIRCallArgument::Value(argument)] = call.arguments() else {
        panic!("identity should receive one ordinary value argument");
    };
    let HIRExpression::StringLiteral(argument) = transparent_identity(argument) else {
        panic!("the inferred argument should materialize String literal HIR");
    };
    assert_eq!(argument.utf8_code_units(), b"hello");
}

#[test]
fn a_plain_literal_is_rejected_under_a_non_string_expected_type() {
    let failure = check_with_core(
        CORE_SOURCE,
        "func invalid() -> Int32 { return \"not an integer\" }\n",
    )
    .expect_err("String literal meaning must not follow an unrelated expected type");
    let error = semantic_error(failure);
    assert!(
        error.diagnostics().iter().any(|diagnostic| {
            diagnostic.message() == "expected `Int32`, found string literal"
                && diagnostic.primary().message() == "expression has the wrong type"
        }),
        "{:#?}",
        error.diagnostics(),
    );
}

#[test]
fn canonical_utf8_is_not_normalized_and_embedded_nul_is_an_ordinary_code_unit() {
    let checked = check_with_core(
        CORE_SOURCE,
        "func decomposed() -> String { return \"e\\u{301}\" }\n\
         func composed() -> String { return \"\\u{e9}\" }\n\
         func nul() -> String { return \"a\\0b\" }\n",
    )
    .expect("distinct scalar sequences and embedded NUL should be valid String values");

    assert_eq!(
        returned_literal(&checked, "decomposed").utf8_code_units(),
        b"e\xcc\x81"
    );
    assert_eq!(
        returned_literal(&checked, "composed").utf8_code_units(),
        b"\xc3\xa9"
    );
    assert_eq!(returned_literal(&checked, "nul").utf8_code_units(), b"a\0b");
}

#[test]
fn statically_inevitable_out_of_bounds_indices_are_source_errors() {
    for (index, label_fragment) in [
        ("-1", "this index is negative"),
        (
            "2",
            "index 2 cannot select one of this literal's 2 UTF-8 code units",
        ),
    ] {
        let failure = check_with_core(
            CORE_SOURCE,
            &format!(
                "func invalid() -> Byte {{\n\
                     return Core.utf8_code_unit(of: \"é\", at: {index})\n\
                 }}\n"
            ),
        )
        .expect_err("a statically inevitable precondition failure should be rejected");
        let error = semantic_error(failure);
        assert!(
            error.diagnostics().iter().any(|diagnostic| {
                diagnostic.message() == "String UTF-8 code-unit index is always out of bounds"
                    && diagnostic.primary().message().contains(label_fragment)
            }),
            "{:#?}",
            error.diagnostics(),
        );
    }
}

#[test]
fn malformed_string_operation_signatures_fail_before_publication() {
    let malformed = CORE_SOURCE.replace(
        "core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int) -> Byte;",
        "core(utf8_code_unit) func utf8_code_unit(of text: String, at index: Int32) -> Byte;",
    );
    let failure = check_with_core(&malformed, "")
        .expect_err("the compiler must authenticate exact String operation types");
    let error = semantic_error(failure);
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("Core.utf8_code_unit")
            && diagnostic.message().contains("wrong parameter type")
    }));

    let operation =
        "core(utf8_code_unit_count) func utf8_code_unit_count(of text: String) -> Int;\n";
    let missing = CORE_SOURCE.replace(operation, "");
    let failure = check_with_core(&missing, "")
        .expect_err("the complete authenticated String operation family is required");
    let error = semantic_error(failure);
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("missing")
            && diagnostic.message().contains("utf8_code_unit_count")
    }));

    let duplicate = CORE_SOURCE.replace(operation, &format!("{operation}{operation}"));
    let failure = check_with_core(&duplicate, "")
        .expect_err("one String operation role cannot be claimed twice");
    let error = semantic_error(failure);
    assert!(error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message().contains("duplicate")
            && diagnostic.message().contains("utf8_code_unit_count")
            && diagnostic.secondary_labels().len() == 1
    }));
}

#[test]
fn a_same_named_ordinary_function_remains_an_ordinary_call() {
    let checked = check_with_core(
        CORE_SOURCE,
        "func utf8_code_unit_count(of text: String) -> Int { return 17 }\n\
         func ordinary() -> Int { return utf8_code_unit_count(of: \"text\") }\n",
    )
    .expect("an ordinary same-named operation family should remain callable");
    let HIRExpression::Call(call) =
        transparent_identity(returned_expression(function_named(&checked, "ordinary")))
    else {
        panic!("only the exact authenticated Core operation may specialize to String HIR");
    };
    assert_eq!(call.callee_name(), "utf8_code_unit_count");
}

#[test]
fn malformed_unicode_escapes_diagnose_the_exact_source_construct() {
    for (literal, message, offending) in [
        (
            r#""\u12""#,
            "Unicode escape must use `\\u{...}` form",
            r#"\u"#,
        ),
        (
            r#""\u{é}""#,
            "Unicode escape contains a non-hexadecimal digit",
            "é",
        ),
        (
            r#""\u{12""#,
            "Unicode escape is missing its closing `}`",
            r#"\u{12"#,
        ),
        (r#""\u{}""#, "Unicode escape cannot be empty", r#"\u{}"#),
        (
            r#""\u{1234567}""#,
            "Unicode escape may contain at most six hexadecimal digits",
            "7",
        ),
        (
            r#""\u{110000}""#,
            "Unicode escape is above U+10FFFF",
            r#"\u{110000}"#,
        ),
        (
            r#""\u{d800}""#,
            "Unicode escape does not denote a scalar value",
            r#"\u{d800}"#,
        ),
    ] {
        assert_literal_diagnostic(literal, message, offending);
    }
}

#[test]
fn unknown_escapes_are_rejected_before_type_synthesis() {
    assert_literal_diagnostic(r#""bad\q""#, "unknown escape in string literal", r#"\q"#);
}

fn assert_literal_diagnostic(literal: &str, message: &str, offending: &str) {
    let source = format!(
        "func invalid() -> Unit {{\n\
             let _ = {literal}\n\
             return\n\
         }}\n"
    );
    let module = StandardKernelModule::parse("<string-literal-contract>", &source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a malformed literal should prevent checked-program publication");
    let diagnostic = only_diagnostic(&error);
    let expected_start = source
        .find(offending)
        .expect("the offending spelling should occur in the source");

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().span().start().offset(), expected_start);
    assert_eq!(diagnostic.primary().span().len(), offending.len());
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "expected exactly one literal diagnostic, found {:#?}",
            error.diagnostics()
        );
    };
    diagnostic
}

fn check_with_core(
    core_source: &str,
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    // String authentication uses the complete Core source, including its
    // ordinary bodies, under the same standard prelude as the driver.
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", core_source)
        .expect("the Core fixture should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the primary fixture should parse");
    let core_chunks = [ModuleSyntaxInput::new(1, core.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environments = [EnvironmentModuleSyntaxInput::new(
        EnvironmentModuleRole::Core,
        LogicalModuleSyntaxInput::new("Core", &core_chunks),
    )];
    let catalog = [KnownEnvironmentModule::new(
        EnvironmentModuleRole::Core,
        "Core",
    )];
    let roles = [EnvironmentModuleRole::Core];

    check_semantic_program(
        lace_sema::KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            Some(PreludeSyntaxInput::new(prelude.module())),
            &environments,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&catalog)
        .with_available_environment_modules(&roles)
        .with_automatic_environment_imports(&roles),
    )
}

fn semantic_error(failure: SemanticProgramCheckError) -> SemanticError {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the fixture should have valid compiler integration structure");
    };
    error
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
        .find(|function| function.name() == expected_name)
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return");
    };
    statement.expression()
}

fn transparent_identity(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}

fn returned_literal<'program>(
    program: &'program CheckedProgram,
    function: &str,
) -> &'program lace_sema::HIRStringLiteralExpression {
    let HIRExpression::StringLiteral(literal) =
        transparent_identity(returned_expression(function_named(program, function)))
    else {
        panic!("`{function}` should return one String literal");
    };
    literal
}
