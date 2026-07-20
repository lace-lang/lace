//! Public source contracts for context-independent and contextual expressions.
//!
//! Expression elaboration may discover a complete checked term during its
//! bottom-up pass, or it may need the expected type supplied by the enclosing
//! return or argument position. These tests constrain the observable result of
//! that boundary without exposing its private precheck representation: stable
//! declaration identities survive checking, contextual literals materialize
//! with the expected type, and a checked mismatch is diagnosed at its source.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement,
    TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn a_parameter_reference_retains_its_checked_identity_under_the_same_expected_type() {
    let checked = check("func keep(value: Int32) -> Int32 { return value }\n");
    let keep = function_named(&checked, "keep");
    let [parameter] = keep.parameters() else {
        panic!("keep should retain its one runtime parameter");
    };
    let HIRExpression::ParameterReference(returned) =
        identity_coercion_operand(returned_expression(keep))
    else {
        panic!("keep should return a checked parameter reference");
    };

    assert_eq!(returned.declaration(), parameter.declaration());
    assert_eq!(returned.checked_type(), checked.types().int32());
    assert_eq!(parameter.checked_type(), checked.types().int32());
    assert_eq!(keep.return_type(), checked.types().int32());
}

#[test]
fn a_direct_call_retains_its_checked_callee_under_the_same_expected_type() {
    let checked = check(
        "func caller() -> Int32 { return answer() }\n\
         func answer() -> Int32 { return 42 }\n",
    );
    let caller = function_named(&checked, "caller");
    let answer = function_named(&checked, "answer");
    let HIRExpression::Call(call) = identity_coercion_operand(returned_expression(caller)) else {
        panic!("caller should return one checked direct call");
    };

    assert_eq!(call.callee(), answer.declaration());
    assert_eq!(call.checked_type(), checked.types().int32());
    assert_eq!(caller.return_type(), checked.types().int32());
    assert!(call.arguments().is_empty());
}

#[test]
fn integer_literals_materialize_as_the_expected_int32_in_returns_and_arguments() {
    let checked = check(
        "func from_return() -> Int32 { return 7 }\n\
         func from_argument() -> Int32 { return accept(8) }\n\
         func accept(value: Int32) -> Int32 { return value }\n",
    );
    let from_return = function_named(&checked, "from_return");
    let from_argument = function_named(&checked, "from_argument");
    let accept = function_named(&checked, "accept");

    let HIRExpression::IntegerLiteral(returned_literal) = returned_expression(from_return) else {
        panic!("from_return should retain its materialized integer literal");
    };
    assert_eq!(returned_literal.text(), "7");
    assert_eq!(returned_literal.value(), 7);
    assert_eq!(returned_literal.checked_type(), checked.types().int32());

    let HIRExpression::Call(call) = identity_coercion_operand(returned_expression(from_argument))
    else {
        panic!("from_argument should return the checked call to accept");
    };
    assert_eq!(call.callee(), accept.declaration());
    assert_eq!(call.checked_type(), checked.types().int32());
    let [HIRExpression::IntegerLiteral(argument_literal)] = call.arguments() else {
        panic!("accept should receive one materialized integer literal");
    };
    assert_eq!(argument_literal.text(), "8");
    assert_eq!(argument_literal.value(), 8);
    assert_eq!(argument_literal.checked_type(), checked.types().int32());
}

#[test]
fn integer_literal_materialization_decodes_every_normative_radix_and_separator_form() {
    for (spelling, expected) in [
        ("1_000_000", 1_000_000),
        ("0x7FFF_FFFF", i128::from(i32::MAX)),
        ("0b1010_0101", 165),
    ] {
        let checked = check(&format!(
            "func decoded() -> Int32 {{ return {spelling} }}\n"
        ));
        let HIRExpression::IntegerLiteral(literal) =
            returned_expression(function_named(&checked, "decoded"))
        else {
            panic!("{spelling} should materialize as a checked integer literal");
        };

        assert_eq!(literal.text(), spelling);
        assert_eq!(literal.value(), expected);
        assert_eq!(literal.checked_type(), checked.types().int32());
    }
}

#[test]
fn int32_literal_materialization_checks_representability_before_hir_publication() {
    let checked = check("func maximum() -> Int32 { return 2147483647 }\n");
    let HIRExpression::IntegerLiteral(maximum) =
        returned_expression(function_named(&checked, "maximum"))
    else {
        panic!("the maximum Int32 literal should materialize directly");
    };
    assert_eq!(maximum.value(), i128::from(i32::MAX));

    for (text, literal) in [
        (
            "func invalid() -> Int32 { return 2147483648 }\n",
            "2147483648",
        ),
        (
            "func invalid() -> Int32 { return accept(999999999999999999999999999999999999999999) }\n\
             func accept(value: Int32) -> Int32 { return value }\n",
            "999999999999999999999999999999999999999999",
        ),
    ] {
        let error = check_module(&parse_module(text))
            .expect_err("an out-of-range Int32 literal must not enter checked HIR");
        let [diagnostic] = error.diagnostics() else {
            panic!("one invalid literal should produce one diagnostic");
        };
        let literal_start = text
            .find(literal)
            .expect("the fixture should contain an integer literal");

        assert_eq!(
            diagnostic.message(),
            "integer literal is outside the `Int32` range"
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this literal cannot be represented as `Int32`"
        );
        assert_eq!(diagnostic.primary().span().start().offset(), literal_start);
        assert_eq!(diagnostic.primary().span().len(), literal.len());
    }
}

#[test]
fn a_checked_int32_returned_as_type_produces_one_precise_mismatch() {
    let text = "func impossible(value: Int32) -> Type { return value }\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("an Int32 value is not a type value");
    let [diagnostic] = error.diagnostics() else {
        panic!("one checked type mismatch should produce exactly one diagnostic");
    };
    let returned_value_start = text
        .rfind("value")
        .expect("the fixture should contain the returned parameter reference");

    assert_eq!(diagnostic.message(), "expected `Type`, found `Int32`");
    assert_eq!(
        diagnostic.primary().message(),
        "expression has the wrong type"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        returned_value_start
    );
    assert_eq!(diagnostic.primary().span().len(), "value".len());
}

#[test]
fn an_already_diagnosed_call_error_does_not_cascade_through_contextual_completion() {
    let text = "func impossible() -> Type { return needs_argument() }\n\
                func needs_argument(value: Int32) -> Int32 { return value }\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("the call omits its required argument");
    let [diagnostic] = error.diagnostics() else {
        panic!("an invalid call should retain exactly its originating diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "function `needs_argument` expects 1 argument, but 0 were provided"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "call has the wrong number of arguments"
    );
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the contextual-elaboration fixture should check")
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the test function should contain exactly one return statement");
    };

    statement.expression()
}

fn identity_coercion_operand(expression: &HIRExpression) -> &HIRExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("an already-checked expression should retain its coercion evidence");
    };
    let witness = coercion.witness();
    let TypeConvertibilityWitness::Identity(identity) = witness else {
        panic!("these same-typed contexts should select identity evidence");
    };

    assert_eq!(witness.source_type(), identity.type_term());
    assert_eq!(witness.destination_type(), identity.type_term());
    assert_eq!(coercion.operand().checked_type(), witness.source_type());
    assert_eq!(coercion.checked_type(), witness.destination_type());
    assert_eq!(coercion.span(), coercion.operand().span());

    coercion.operand()
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("contextual-elaboration-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed_code_block =
        lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk)
        .expect("test source should parse as a module")
}
