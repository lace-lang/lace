//! Black-box semantic contracts for labels on unique direct calls.
//!
//! A written call presents an ordered sequence of positional or labeled
//! arguments, while a callable signature presents the corresponding ordered
//! sequence of unlabeled or labeled parameter slots. Semantic checking matches
//! those sequences monotonically before it checks argument types: labels must
//! agree exactly, but they never reorder source expressions. Successful HIR
//! therefore contains only checked positional operands in parameter order.
//!
//! Label-shape failures are distinct from arity failures. A written label owns
//! its exact source span for unexpected, duplicate, and ordering diagnostics;
//! an omitted label points at the argument that requires it. Too few or too
//! many arguments continue to use the ordinary direct-call diagnostic rather
//! than being reinterpreted as punctuation errors.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, SemanticError, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{ModuleSyntax, ParseError};

// ## Exact Matching Produces Positional HIR
//
// Identifier-shaped words retain their label meaning even when the same
// spelling ordinarily introduces a keyword, literal, or word operator. A
// positional slot may appear among labeled slots, but written arguments still
// correspond monotonically to parameters and never move around one another.
//

#[test]
fn keyword_labels_and_positional_slots_match_one_unique_direct_call() {
    let checked = check(
        "func arrange(\
             in first: Int32, \
             second: Int32, \
             true condition: Bool, \
             not negated: Bool\
         ) -> Int32 { return second }\n\
         func main() -> Int32 {\n\
             return arrange(in: 10, 20, true: true, not: false)\n\
         }\n",
    );
    let call = returned_call(function_named(&checked, "main"));
    let [first, second, condition, negated] = call.arguments() else {
        panic!("the checked call should retain four positional HIR operands");
    };

    assert_integer_literal(first.value(), 10);
    assert_integer_literal(second.value(), 20);
    assert_boolean_literal(condition.value(), true);
    assert_boolean_literal(negated.value(), false);
    assert_eq!(
        call.callee().content(),
        function_named(&checked, "arrange").declaration_content(),
        "label matching should preserve the selected declaration identity"
    );
}

#[test]
fn existing_unlabeled_direct_calls_keep_their_positional_meaning() {
    let checked = check(
        "func choose(first: Int32, second: Int32) -> Int32 { return first }\n\
         func main() -> Int32 { return choose(31, 47) }\n",
    );
    let call = returned_call(function_named(&checked, "main"));
    let [first, second] = call.arguments() else {
        panic!("the unlabeled call should retain both positional operands");
    };

    assert_integer_literal(first.value(), 31);
    assert_integer_literal(second.value(), 47);
}

// ## Label-Shape Diagnostics
//
// These fixtures keep arity and argument types valid so each diagnostic
// isolates one label-vector failure. The primary label identifies either the
// exact written label token or, when punctuation is missing, the argument that
// needs the absent label.
//

#[test]
fn an_unlabeled_argument_for_a_labeled_slot_reports_the_missing_label() {
    let text = "func consume(in value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "missing argument label `in`",
        "this argument must be labeled `in`",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind('1')
            .expect("the call should contain its argument"),
        "1",
    );
}

#[test]
fn a_label_for_a_positional_slot_reports_the_unexpected_label() {
    let text = "func consume(value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(in: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "unexpected argument label `in`",
        "this parameter is positional",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("in: 1")
            .expect("the call should contain its written label"),
        "in",
    );
}

#[test]
fn a_label_after_parameter_exhaustion_reports_that_no_slot_remains() {
    let text = "func zero() -> Int32 { return 0 }\n\
                func main() -> Int32 { return zero(in: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "unexpected argument label `in`",
        "no remaining parameter accepts this label",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("in: 1")
            .expect("the exhausted call should contain its written label"),
        "in",
    );
}

#[test]
fn an_unknown_label_at_a_labeled_slot_names_the_required_label() {
    let text = "func consume(in value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(using: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "unexpected argument label `using`",
        "this argument must use label `in`",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("using: 1")
            .expect("the call should contain its unknown label"),
        "using",
    );
}

#[test]
fn a_required_positional_slot_blocks_a_known_later_label() {
    let text = "func place(first: Int32, to second: Int32) -> Int32 { return first }\n\
                func main() -> Int32 { return place(to: 1, 2) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "unexpected argument label `to`",
        "this parameter is positional",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("to: 1")
            .expect("the call should contain the blocked later label"),
        "to",
    );
}

#[test]
fn known_labels_written_in_reverse_report_declaration_order() {
    let text = "func move(from source: Int32, to destination: Int32) -> Int32 { return source }\n\
                func main() -> Int32 { return move(to: 2, from: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "argument labels are out of declaration order",
        "label `to` appears before required label `from`",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("to: 2")
            .expect("the call should contain its first written label"),
        "to",
    );
}

#[test]
fn a_duplicate_written_label_is_rejected_once_at_the_call_boundary() {
    let text = "func move(from source: Int32, to destination: Int32) -> Int32 { return source }\n\
                func main() -> Int32 { return move(from: 1, from: 2) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);
    let call_start = text
        .rfind("move(from: 1")
        .expect("the fixture should contain the call");
    let first_label_start = call_start + "move(".len();
    let second_label_start = text
        .rfind("from: 2")
        .expect("the fixture should contain the repeated call label");

    assert_error_diagnostic(
        diagnostic,
        "duplicate written label `from`",
        "this label is written more than once",
    );
    assert_label_source(diagnostic.primary(), text, second_label_start, "from");
    let [first_written] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first written label");
    };
    assert_eq!(first_written.message(), "first written here");
    assert_label_source(first_written, text, first_label_start, "from");
}

#[test]
fn duplicate_validation_precedes_an_indirect_call_capability_failure() {
    let text = "func invoke(callback: Func (in: Int32) -> Unit) {\n\
                    callback(in: 1, in: 2)\n\
                }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);
    let first_label_start = text
        .find("in: 1")
        .expect("the indirect call should contain its first label");
    let repeated_label_start = text
        .find("in: 2")
        .expect("the indirect call should contain its repeated label");

    assert_error_diagnostic(
        diagnostic,
        "duplicate written label `in`",
        "this label is written more than once",
    );
    assert_label_source(diagnostic.primary(), text, repeated_label_start, "in");
    let [first_written] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first indirect-call label");
    };
    assert_eq!(first_written.message(), "first written here");
    assert_label_source(first_written, text, first_label_start, "in");
}

#[test]
fn an_early_label_mismatch_precedes_a_too_few_failure() {
    let text = "func move(from source: Int32, to destination: Int32) -> Int32 { return source }\n\
                func main() -> Int32 { return move(using: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "unexpected argument label `using`",
        "this argument must use label `from`",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("using: 1")
            .expect("the call should contain its incompatible label"),
        "using",
    );
}

#[test]
fn an_early_label_mismatch_precedes_a_too_many_failure() {
    let text = "func move(from source: Int32, to destination: Int32) -> Int32 { return source }\n\
                func main() -> Int32 { return move(using: 1, to: 2, 3) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "unexpected argument label `using`",
        "this argument must use label `from`",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("using: 1")
            .expect("the call should contain its incompatible label"),
        "using",
    );
}

// ## Matching Precedes Contextual Checking
//
// Once source labels establish a complete positional correspondence, ordinary
// expression checking receives each parameter's expected type. A value-type
// failure therefore points at the value expression rather than falling back to
// a label capability or compatibility diagnostic.
//

#[test]
fn a_matched_label_with_the_wrong_value_type_reaches_contextual_checking() {
    let text = "func consume(in value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(in: true) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_error_diagnostic(
        diagnostic,
        "expected `Int32`, found `Bool`",
        "expression has the wrong type",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.rfind("true")
            .expect("the call should contain its mismatched value"),
        "true",
    );
}

// ## Arity Remains Independent
//
// Once every written argument has a compatible shape, exhausting either the
// arguments or parameters is an ordinary count mismatch. The diagnostic stays
// on the complete call and retains the declaration as context, exactly as it
// does for existing unlabeled direct calls.
//

#[test]
fn a_missing_required_labeled_argument_uses_the_ordinary_too_few_diagnostic() {
    let text = "func move(from source: Int32, to destination: Int32) -> Int32 { return source }\n\
                func main() -> Int32 { return move(from: 1) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);
    let call_start = text
        .rfind("move(from: 1)")
        .expect("the fixture should contain the incomplete call");

    assert_wrong_argument_count_diagnostic(
        diagnostic,
        text,
        "function `move` expects 2 arguments, but 1 was provided",
        call_start,
        "move(from: 1)".len(),
        text.find("move")
            .expect("the fixture should contain the declaration"),
    );
}

#[test]
fn an_extra_positional_argument_uses_the_ordinary_too_many_diagnostic() {
    let text = "func consume(value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(1, 2) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);
    let call_start = text
        .rfind("consume(1, 2)")
        .expect("the fixture should contain the oversized call");

    assert_wrong_argument_count_diagnostic(
        diagnostic,
        text,
        "function `consume` expects 1 argument, but 2 were provided",
        call_start,
        "consume(1, 2)".len(),
        text.find("consume")
            .expect("the fixture should contain the declaration"),
    );
}

#[test]
fn an_extra_argument_after_a_labeled_match_uses_the_ordinary_too_many_diagnostic() {
    let text = "func consume(in value: Int32) -> Int32 { return value }\n\
                func main() -> Int32 { return consume(in: 1, 2) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);
    let call_start = text
        .rfind("consume(in: 1, 2)")
        .expect("the fixture should contain the oversized call");

    assert_wrong_argument_count_diagnostic(
        diagnostic,
        text,
        "function `consume` expects 1 argument, but 2 were provided",
        call_start,
        "consume(in: 1, 2)".len(),
        text.find("consume")
            .expect("the fixture should contain the declaration"),
    );
}

// ## The Wildcard Is Not Label Evidence
//
// `_` is rejected while parsing a call argument, before semantic matching can
// confuse it with either a positional argument or an external label.
//

#[test]
fn underscore_call_labels_remain_a_syntax_error() {
    let text = "func main() { consume(_: 1) }\n";
    let error = parse_module_result(text)
        .expect_err("the wildcard spelling should not reach semantic label matching");
    let diagnostic = error.diagnostic();

    assert_error_diagnostic(
        diagnostic,
        "`_` cannot be used as an external argument label",
        "an unlabeled argument is written without a label and colon",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        text.find('_')
            .expect("the fixture should contain the wildcard"),
        "_",
    );
}

/// Proves that one fixture checks through the public semantic boundary.
///
fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the direct-call label fixture should check")
}

/// Returns the semantic failure produced through the public checking boundary.
///
fn check_error(text: &str) -> SemanticError {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid direct call should be diagnosed")
}

/// Returns the only diagnostic from a fixture designed around one defect.
///
fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one label-contract defect should produce one focused diagnostic");
    };

    diagnostic
}

/// Proves one error's stable classification and reader-facing explanation.
///
fn assert_error_diagnostic(diagnostic: &Diagnostic, message: &str, primary_message: &str) {
    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary_message);
}

/// Proves the unchanged count diagnostic and both of its source attributions.
///
fn assert_wrong_argument_count_diagnostic(
    diagnostic: &Diagnostic,
    text: &str,
    message: &str,
    call_start: usize,
    call_length: usize,
    declaration_name_start: usize,
) {
    assert_error_diagnostic(
        diagnostic,
        message,
        "call has the wrong number of arguments",
    );
    assert_label_source(
        diagnostic.primary(),
        text,
        call_start,
        &text[call_start..call_start + call_length],
    );
    let [declaration] = diagnostic.secondary_labels() else {
        panic!("the arity diagnostic should identify the selected declaration");
    };
    assert_eq!(declaration.message(), "function declared here");
    let function_name = message
        .split('`')
        .nth(1)
        .expect("the count diagnostic should quote the function name");
    assert_label_source(declaration, text, declaration_name_start, function_name);
}

/// Proves that one diagnostic label covers exactly the intended source text.
///
fn assert_label_source(label: &Label, text: &str, expected_start: usize, expected_text: &str) {
    let expected_end = expected_start + expected_text.len();

    assert_eq!(label.span().start().offset(), expected_start);
    assert_eq!(label.span().end().offset(), expected_end);
    assert_eq!(&text[expected_start..expected_end], expected_text);
}

/// Returns the named ordinary function retained in checked HIR.
///
fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

/// Returns the direct call produced by one function's sole return statement.
///
fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    let HIRExpression::Call(call) = strip_identity_coercions(statement.expression()) else {
        panic!("the function should return one checked direct call");
    };

    call
}

/// Removes any identity conversions introduced by contextual expression checking.
///
fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("the fixture should require only identity conversions");
        };

        assert_eq!(coercion.operand().checked_type(), identity.type_term());
        assert_eq!(coercion.checked_type(), identity.type_term());
        expression = coercion.operand();
    }

    expression
}

/// Proves that one checked argument retains the expected integer value.
///
fn assert_integer_literal(expression: &HIRExpression, expected: i128) {
    let HIRExpression::IntegerLiteral(literal) = strip_identity_coercions(expression) else {
        panic!("the checked argument should retain an integer literal");
    };

    assert_eq!(literal.value(), expected);
}

/// Proves that one checked argument retains the expected Boolean value.
///
fn assert_boolean_literal(expression: &HIRExpression, expected: bool) {
    let HIRExpression::BooleanLiteral(literal) = strip_identity_coercions(expression) else {
        panic!("the checked argument should retain a Boolean literal");
    };

    assert_eq!(literal.value(), expected);
}

/// Parses one focused source string through the public syntax boundary.
///
fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}

/// Parses one focused source string while preserving syntax failures.
///
fn parse_module_result(text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("unique-direct-call-label-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span: Span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
}
