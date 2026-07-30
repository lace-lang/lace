//! Black-box contracts for contextual target-integer literal materialization.
//!
//! An integer token has no target-carrier value until an enclosing expression
//! selects one exact authenticated carrier. Semantic checking must therefore
//! materialize the token directly as `C.Int`, `C.Size`, or `POSIX.SSize`, using
//! the checked program's target description for its bound. It must not create
//! an ordinary Lace integer and then bridge the ABI boundary with a conversion.
//!
//! These tests observe the resulting HIR through public semantic APIs. Their
//! fixtures vary context, source spelling, and selection pressure so that
//! declaration resemblance, eager overload diagnostics, and host-Rust integer
//! assumptions cannot accidentally satisfy the contract.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRIntegerLiteralExpression,
    HIRStatement, KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput,
    ModuleSyntaxInput, ParsedScrapSyntaxInput, SemanticProgramCheckError, SemanticProgramInput,
    TargetCarrier, TypeConvertibilityClassification,
};
use lace_source::{SourceManager, Span};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                       target(c_size) type Size;\n\
                       target(c_raw_pointer) type RawPtr;\n\
                       target(c_pointer) type Ptr<Element: Type>;\n\
                       target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// ## Direct Materialization
//
// Return, argument, binding, and ascription contexts all select a checked type
// before a deferred literal becomes HIR. The selected type is the canonical
// authenticated carrier even when source reaches it through a transparent
// alias. The HIR value remains the non-negative mathematical magnitude, which
// is particularly important for the unsigned `C.Size` maximum.

#[test]
fn target_literals_materialize_across_contexts_radices_bounds_and_aliases() {
    let source = "import C\n\
                  import POSIX\n\
                  alias CInteger = C.Int\n\
                  func accept_size(value: C.Size) -> C.Size { return value }\n\
                  func c_zero() -> C.Int { return 0 }\n\
                  func c_maximum() -> C.Int { return 0x7FFF_FFFF }\n\
                  func size_zero() -> C.Size { return 0 }\n\
                  func size_argument() -> C.Size { return accept_size(18_446_744_073_709_551_615) }\n\
                  func ssize_zero() -> POSIX.SSize { return 0 }\n\
                  func ssize_local() -> POSIX.SSize {\n\
                      let value: POSIX.SSize = 0b111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111\n\
                      return value\n\
                  }\n\
                  func alias_ascription() -> CInteger { return 1_024 as CInteger }\n";
    let checked = check_target_program(source);
    let c_int = carrier_type(&checked, TargetCarrier::CInt);
    let c_size = carrier_type(&checked, TargetCarrier::CSize);
    let posix_ssize = carrier_type(&checked, TargetCarrier::POSIXSSize);

    for (checked_type, carrier, expected_maximum) in [
        (c_int, TargetCarrier::CInt, i128::from(i32::MAX)),
        (
            c_size,
            TargetCarrier::CSize,
            18_446_744_073_709_551_615_i128,
        ),
        (posix_ssize, TargetCarrier::POSIXSSize, i128::from(i64::MAX)),
    ] {
        let contract = checked
            .target_integer_literal_contract(checked_type)
            .expect("each authenticated integer carrier should publish its target contract");
        assert_eq!(contract.carrier(), carrier);
        assert_eq!(
            contract.maximum_non_negative_magnitude(),
            Some(expected_maximum),
        );
    }

    assert_returned_literal(&checked, "c_zero", "0", 0, c_int);
    assert_returned_literal(
        &checked,
        "c_maximum",
        "0x7FFF_FFFF",
        i128::from(i32::MAX),
        c_int,
    );
    assert_returned_literal(&checked, "size_zero", "0", 0, c_size);
    assert_returned_literal(&checked, "ssize_zero", "0", 0, posix_ssize);

    let size_call = returned_call(function_named(&checked, "size_argument"));
    let [argument] = size_call.arguments() else {
        panic!("the selected C.Size parameter should materialize its literal directly");
    };
    let HIRExpression::IntegerLiteral(size_maximum) = argument.value() else {
        panic!("the selected C.Size parameter should materialize its literal directly");
    };
    assert_literal(
        size_maximum,
        "18_446_744_073_709_551_615",
        18_446_744_073_709_551_615_i128,
        c_size,
    );

    let ssize_local = function_named(&checked, "ssize_local");
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = ssize_local.body().statements()
    else {
        panic!("ssize_local should retain one binding followed by its return");
    };
    let HIRExpression::IntegerLiteral(ssize_maximum) = binding.initializer() else {
        panic!("the annotated local should materialize a POSIX.SSize literal directly");
    };
    assert_literal(
        ssize_maximum,
        "0b111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111_1111",
        i128::from(i64::MAX),
        posix_ssize,
    );

    let alias_literal = find_integer_literal(returned_expression(function_named(
        &checked,
        "alias_ascription",
    )))
    .expect("the alias ascription should retain its materialized literal");
    assert_literal(alias_literal, "1_024", 1_024, c_int);

    let HIRExpression::IntegerLiteral(direct_c_literal) =
        returned_expression(function_named(&checked, "c_maximum"))
    else {
        panic!("target materialization must not insert a Lace-to-C coercion");
    };
    assert_eq!(direct_c_literal.checked_type(), c_int);
}

#[test]
fn importing_target_modules_does_not_change_default_integer_synthesis_or_convertibility() {
    let checked = check_target_program(
        "import C\n\
         import POSIX\n\
         func defaulted() -> Int32 {\n\
             let _ = 7\n\
             return 0\n\
         }\n",
    );
    let defaulted = function_named(&checked, "defaulted");
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = defaulted.body().statements()
    else {
        panic!("defaulted should retain its discarded literal and return");
    };
    let HIRExpression::IntegerLiteral(literal) = binding.initializer() else {
        panic!("the uncontextualized initializer should synthesize an integer literal");
    };
    assert_eq!(literal.checked_type(), checked.types().int());

    let c_int = carrier_type(&checked, TargetCarrier::CInt);
    let c_raw_pointer = carrier_type(&checked, TargetCarrier::CRawPointer);
    assert!(checked
        .target_integer_literal_contract(checked.types().int())
        .is_none());
    assert!(checked
        .target_integer_literal_contract(c_raw_pointer)
        .is_none());
    for (source, destination) in [
        (checked.types().int(), c_int),
        (checked.types().int32(), c_int),
        (c_int, checked.types().int()),
        (c_int, checked.types().int32()),
    ] {
        assert_eq!(
            checked
                .types()
                .classify_type_convertibility(source, destination)
                .expect("both types belong to this checked program"),
            TypeConvertibilityClassification::Unrelated,
        );
    }
}

// ## Bounds and Recovery
//
// The target description, rather than the host implementation language, fixes
// each maximum. A selected carrier owns one precise range diagnostic, including
// when the mathematical magnitude cannot fit the current HIR `i128` carrier.
// Lexical validity retains precedence because a malformed token has no numeric
// magnitude whose range could be judged.

#[test]
fn each_target_integer_reports_its_exact_target_derived_upper_bound() {
    let cases = [
        ("C.Int", "2147483648", "2147483647"),
        ("C.Size", "0x1_0000_0000_0000_0000", "18446744073709551615"),
        (
            "POSIX.SSize",
            "0b1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000",
            "9223372036854775807",
        ),
        (
            "C.Size",
            "340282366920938463463374607431768211456",
            "18446744073709551615",
        ),
    ];

    for (carrier_name, literal, maximum) in cases {
        let source = format!(
            "import C\nimport POSIX\nfunc invalid() -> {carrier_name} {{ return {literal} }}\n"
        );
        let error = semantic_error(
            check_target_program_result(&source)
                .expect_err("one-over-bound target literal must not enter checked HIR"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("one selected carrier range failure should produce one diagnostic");
        };

        assert_eq!(
            diagnostic.message(),
            format!("integer literal is outside the `{carrier_name}` range"),
        );
        assert_eq!(
            diagnostic.primary().message(),
            format!("this literal cannot be represented as `{carrier_name}`"),
        );
        assert_span_text(diagnostic.primary().span(), &source, literal);
        let [note] = diagnostic.notes() else {
            panic!("the target range diagnostic should explain the selected ABI maximum");
        };
        assert_eq!(
            note.message(),
            format!(
                "on target `x86_64-linux-gnu`, non-negative `{carrier_name}` literal magnitudes may not exceed {maximum}"
            ),
        );
    }
}

#[test]
fn malformed_target_literal_spelling_precedes_range_diagnostics() {
    let literal = "999999999999999999999999999999999999999999__0";
    let source = format!("import C\nfunc invalid() -> C.Int {{ return {literal} }}\n");
    let error = semantic_error(
        check_target_program_result(&source)
            .expect_err("a malformed target literal must not acquire a magnitude"),
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("malformed spelling should produce one diagnostic without a range cascade");
    };

    assert_eq!(diagnostic.message(), "invalid integer literal spelling");
    assert_eq!(
        diagnostic.primary().message(),
        "this literal does not follow Lace's radix and separator rules",
    );
    assert_span_text(diagnostic.primary().span(), &source, literal);
}

// ## Selection Without Conversion
//
// A literal can wait for a concrete contextual type, but an already checked
// Lace integer cannot cross into a carrier and a carrier cannot cross back.
// Rigid parameters also remain abstract. Concrete generic substitution is the
// complementary success case: it establishes `C.Int` before the runtime token
// is materialized.

#[test]
fn non_integer_carriers_rigid_types_and_checked_lace_integers_reject_materialization() {
    let cases = [
        (
            "import C\nfunc invalid() -> C.RawPtr { return 0 }\n",
            "expected `C.RawPtr`, found integer literal",
        ),
        (
            "import C\nfunc invalid() -> C.Ptr<C.Int> { return 0 }\n",
            "expected `C.Ptr<C.Int>`, found integer literal",
        ),
        (
            "import C\nfunc invalid<T>() -> T { return 0 }\n",
            "expected `T`, found integer literal",
        ),
        (
            "import C\nfunc invalid() -> C.Int { let value = 0\nreturn value }\n",
            "expected `C.Int`, found `Int`",
        ),
        (
            "import C\nfunc invalid(value: C.Int) -> Int { return value }\n",
            "expected `Int`, found `C.Int`",
        ),
    ];

    for (source, expected_message) in cases {
        let error = semantic_error(
            check_target_program_result(source)
                .expect_err("the source supplies neither target-literal context nor a conversion"),
        );
        let [diagnostic] = error.diagnostics() else {
            panic!("one inapplicable target context should produce one focused diagnostic");
        };
        assert_eq!(diagnostic.message(), expected_message);
    }
}

#[test]
fn concrete_generic_substitution_materializes_a_runtime_literal_as_c_int() {
    let checked = check_target_program(
        "import C\n\
         func pass<T>(value: T) -> T { return value }\n\
         func selected() -> C.Int { return pass<C.Int>(0x2A) }\n",
    );
    let call = returned_call(function_named(&checked, "selected"));
    let [argument] = call.arguments() else {
        panic!("the specialized runtime parameter should materialize its literal directly");
    };
    let HIRExpression::IntegerLiteral(literal) = argument.value() else {
        panic!("the specialized runtime parameter should materialize its literal directly");
    };

    assert_literal(
        literal,
        "0x2A",
        42,
        carrier_type(&checked, TargetCarrier::CInt),
    );
}

#[test]
fn speculative_target_literal_overloads_remain_diagnostic_free_until_selection() {
    let literal = "340282366920938463463374607431768211456";
    let source = format!(
        "import C\n\
         func choose(value: C.Int) -> Int32 {{ return 0 }}\n\
         func choose(value: C.Size) -> Int32 {{ return 0 }}\n\
         func ambiguous() -> Int32 {{ return choose({literal}) }}\n"
    );
    let error = semantic_error(
        check_target_program_result(&source)
            .expect_err("equal contextual-materialization candidates should remain ambiguous"),
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("speculative range failures must not escape the overload transaction");
    };

    assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
    assert_eq!(
        diagnostic.primary().message(),
        "more than one declaration accepts these arguments",
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
}

fn assert_returned_literal(
    program: &CheckedProgram,
    function_name: &str,
    expected_text: &str,
    expected_value: i128,
    expected_type: lace_sema::CheckedTypeTerm,
) {
    let HIRExpression::IntegerLiteral(literal) =
        returned_expression(function_named(program, function_name))
    else {
        panic!("{function_name} should return a directly materialized target literal");
    };
    assert_literal(literal, expected_text, expected_value, expected_type);
}

fn assert_literal(
    literal: &HIRIntegerLiteralExpression,
    expected_text: &str,
    expected_value: i128,
    expected_type: lace_sema::CheckedTypeTerm,
) {
    assert_eq!(literal.text(), expected_text);
    assert_eq!(literal.value(), expected_value);
    assert_eq!(literal.checked_type(), expected_type);
}

fn find_integer_literal(expression: &HIRExpression) -> Option<&HIRIntegerLiteralExpression> {
    match expression {
        HIRExpression::IntegerLiteral(literal) => Some(literal),
        HIRExpression::Coercion(coercion) => find_integer_literal(coercion.operand()),
        _ => None,
    }
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("function `{name}` should exist"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    statement.expression()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let expression = identity_coercion_operand(returned_expression(function));
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture function should return one checked call");
    };
    call
}

fn identity_coercion_operand(expression: &HIRExpression) -> &HIRExpression {
    match expression {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    }
}

fn carrier_type(program: &CheckedProgram, carrier: TargetCarrier) -> lace_sema::CheckedTypeTerm {
    program
        .target_facilities()
        .carrier(carrier)
        .expect("the target carrier should authenticate")
        .checked_type()
}

fn assert_span_text(span: Span, source: &str, expected_text: &str) {
    let expected_start = source
        .find(expected_text)
        .unwrap_or_else(|| panic!("fixture should contain `{expected_text}`"));
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.len(), expected_text.len());
}

fn check_target_program(primary_source: &str) -> CheckedProgram {
    check_target_program_result(primary_source)
        .expect("the complete C and POSIX components should authenticate")
}

fn check_target_program_result(
    primary_source: &str,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = parse_plain_module(&mut sources, "compiler-c-source.lace", C_SOURCE)
        .expect("the complete C component should parse");
    let posix = parse_plain_module(&mut sources, "compiler-posix-source.lace", POSIX_SOURCE)
        .expect("the complete POSIX component should parse");
    let primary = parse_plain_module(&mut sources, "primary.lace", primary_source)
        .expect("the target-literal contract source should parse");
    let c_chunks = [ModuleSyntaxInput::new(11, c.module())];
    let posix_chunks = [ModuleSyntaxInput::new(17, posix.module())];
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let environment_modules = [
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_chunks),
        ),
        EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_chunks),
        ),
    ];
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = [EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX];

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
}

fn semantic_error(failure: SemanticProgramCheckError) -> lace_sema::SemanticError {
    let SemanticProgramCheckError::Semantic(error) = failure else {
        panic!("the test fixture should have valid compiler integration structure");
    };
    error
}
