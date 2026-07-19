//! Public checked-HIR contracts for evidence-producing coercion.
//!
//! Context completes an already-checked expression by selecting explicit
//! convertibility evidence. HIR retains that judgment around the original
//! operand, even when source and destination types are identical. A contextual
//! literal follows a different path: its expected type materializes the literal
//! directly rather than converting a previously checked value.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, CheckedProgram, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn same_typed_parameter_return_preserves_identity_evidence_and_operand_identity() {
    let text = "func keep(value: Int32) -> Int32 { return value }\n";
    let checked = check(text);
    let keep = function_named(&checked, "keep");
    let [parameter] = keep.parameters() else {
        panic!("keep should retain its one runtime parameter");
    };
    let HIRExpression::Coercion(coercion) = returned_expression(keep) else {
        panic!("returning an already-checked parameter should retain coercion evidence");
    };
    let witness = coercion.witness();
    let TypeConvertibilityWitness::Identity(identity) = witness else {
        panic!("equal parameter and return types should select identity evidence");
    };
    let HIRExpression::ParameterReference(operand) = coercion.operand() else {
        panic!("identity coercion should wrap the original parameter reference");
    };

    assert_eq!(operand.declaration(), parameter.declaration());
    assert_eq!(operand.checked_type(), checked.types().int32());
    assert_eq!(identity.type_term(), checked.types().int32());
    assert_eq!(witness.source_type(), checked.types().int32());
    assert_eq!(witness.destination_type(), checked.types().int32());
    assert_eq!(coercion.checked_type(), witness.destination_type());

    let returned_value_start = text
        .rfind("value")
        .expect("fixture should contain the returned parameter reference");
    assert_span_offsets(
        coercion.span(),
        returned_value_start,
        returned_value_start + "value".len(),
    );
    assert_eq!(coercion.span(), operand.span());

    assert_eq!(
        dump_hir_program(&checked),
        concat!(
            "module\n",
            "  function keep(value: Int32) -> Int32\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Int32\n",
            "          parameter value : Int32\n",
        )
    );
}

#[test]
fn same_typed_direct_call_return_preserves_identity_evidence_and_selected_callee() {
    let text = "func caller() -> Int32 { return answer() }\n\
                func answer() -> Int32 { return 42 }\n";
    let checked = check(text);
    let caller = function_named(&checked, "caller");
    let answer = function_named(&checked, "answer");
    let HIRExpression::Coercion(coercion) = returned_expression(caller) else {
        panic!("returning an already-checked call should retain coercion evidence");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("equal call-result and return types should select identity evidence");
    };
    let HIRExpression::Call(call) = coercion.operand() else {
        panic!("identity coercion should wrap the original checked call");
    };

    assert_eq!(call.callee(), answer.declaration());
    assert_eq!(call.checked_type(), checked.types().int32());
    assert_eq!(identity.type_term(), checked.types().int32());
    assert_eq!(coercion.checked_type(), checked.types().int32());

    let call_start = text
        .find("answer()")
        .expect("fixture should contain the returned call");
    assert_span_offsets(coercion.span(), call_start, call_start + "answer()".len());
    assert_eq!(coercion.span(), call.span());
}

#[test]
fn contextual_integer_literals_materialize_without_coercion_wrappers() {
    let checked = check(
        "func from_return() -> Int32 { return 7 }\n\
         func from_argument() -> Int32 { return accept(8) }\n\
         func accept(value: Int32) -> Int32 { return value }\n",
    );
    let from_return = function_named(&checked, "from_return");
    let from_argument = function_named(&checked, "from_argument");
    let accept = function_named(&checked, "accept");

    let HIRExpression::IntegerLiteral(returned_literal) = returned_expression(from_return) else {
        panic!("a contextual integer return should materialize directly as literal HIR");
    };
    assert_eq!(returned_literal.text(), "7");
    assert_eq!(returned_literal.checked_type(), checked.types().int32());

    let HIRExpression::Coercion(return_coercion) = returned_expression(from_argument) else {
        panic!("the already-checked call should carry return-context identity evidence");
    };
    let HIRExpression::Call(call) = return_coercion.operand() else {
        panic!("the return coercion should preserve the checked call");
    };
    assert_eq!(call.callee(), accept.declaration());
    let [HIRExpression::IntegerLiteral(argument_literal)] = call.arguments() else {
        panic!("a contextual integer argument should materialize directly as literal HIR");
    };
    assert_eq!(argument_literal.text(), "8");
    assert_eq!(argument_literal.checked_type(), checked.types().int32());
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(&module).expect("the convertibility-witness fixture should check")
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

fn assert_span_offsets(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("type-convertibility-witness-contract.lace", text);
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
        .expect("type-convertibility witness fixture should parse")
}
