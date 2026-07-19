//! Public contracts for declaration identity carried by checked calls.
//!
//! Name lookup is only the route by which semantic checking discovers a
//! declaration.  Once a call is checked, its HIR must preserve the selected
//! [`lace_sema::DeclRef`] so later compiler layers do not have to repeat lookup
//! or mistake a declaration's spelling for its identity.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn a_forward_call_refers_to_the_later_declaration_content() {
    let module = parse_module(
        "func caller() -> Int32\n\
         {\n\
             return later()\n\
         }\n\
         func later() -> Int32\n\
         {\n\
             return 0\n\
         }\n",
    );

    let checked = check_module(&module).expect("a call may target a later declaration");
    let caller = function_named(&checked, "caller");
    let later = function_named(&checked, "later");

    assert_eq!(
        returned_call(caller).callee().content(),
        later.declaration_content()
    );
}

#[test]
fn mutually_recursive_calls_refer_to_each_others_declarations() {
    let module = parse_module(
        "func even() -> Int32\n\
         {\n\
             return odd()\n\
         }\n\
         func odd() -> Int32\n\
         {\n\
             return even()\n\
         }\n",
    );

    let checked = check_module(&module).expect("mutually recursive declarations should check");
    let even = function_named(&checked, "even");
    let odd = function_named(&checked, "odd");

    assert_eq!(
        returned_call(even).callee().content(),
        odd.declaration_content()
    );
    assert_eq!(
        returned_call(odd).callee().content(),
        even.declaration_content()
    );
}

#[test]
fn repeated_calls_to_one_later_declaration_preserve_one_decl_ref() {
    let module = parse_module(
        "func first_caller() -> Int32\n\
         {\n\
             return target()\n\
         }\n\
         func second_caller() -> Int32\n\
         {\n\
             return target()\n\
         }\n\
         func target() -> Int32\n\
         {\n\
             return 0\n\
         }\n",
    );

    let checked = check_module(&module).expect("both forward calls should check");
    let first_call = returned_call(function_named(&checked, "first_caller"));
    let second_call = returned_call(function_named(&checked, "second_caller"));
    let target = function_named(&checked, "target");

    assert_eq!(first_call.callee(), second_call.callee());
    assert_eq!(first_call.callee().content(), target.declaration_content());
}

#[test]
fn a_checked_call_preserves_its_checked_literal_argument() {
    let module = parse_module(
        "func caller() -> Int32\n\
         {\n\
             return identity(41)\n\
         }\n\
         func identity(value: Int32) -> Int32\n\
         {\n\
             return 0\n\
         }\n",
    );

    let checked = check_module(&module).expect("the literal argument should match `Int32`");
    let call = returned_call(function_named(&checked, "caller"));

    assert_eq!(call.checked_type(), checked.types().int32());
    assert_eq!(call.arguments().len(), 1);
    let HIRExpression::IntegerLiteral(argument) = &call.arguments()[0] else {
        panic!("the call argument should remain a checked integer literal");
    };
    assert_eq!(argument.text(), "41");
    assert_eq!(argument.checked_type(), checked.types().int32());
}

#[test]
fn a_runtime_parameter_reference_can_flow_into_a_call_argument() {
    let module = parse_module(
        "func caller(value: Int32) -> Int32\n\
         {\n\
             return identity(value)\n\
         }\n\
         func identity(value: Int32) -> Int32\n\
         {\n\
             return value\n\
         }\n",
    );

    let checked =
        check_module(&module).expect("the caller parameter should type-check as an argument");
    let caller = function_named(&checked, "caller");
    let [caller_parameter] = caller.parameters() else {
        panic!("caller should retain its parameter");
    };
    let call = returned_call(caller);
    let [argument] = call.arguments() else {
        panic!("the call should retain a checked parameter-reference argument");
    };
    let HIRExpression::ParameterReference(argument) = identity_coercion_operand(argument) else {
        panic!("the checked argument should preserve its parameter reference");
    };

    assert_eq!(argument.declaration(), caller_parameter.declaration());
    assert_eq!(argument.checked_type(), checked.types().int32());
}

#[test]
fn nested_calls_preserve_each_selected_declaration() {
    let module = parse_module(
        "func caller() -> Int32\n\
         {\n\
             return identity(answer())\n\
         }\n\
         func identity(value: Int32) -> Int32\n\
         {\n\
             return 0\n\
         }\n\
         func answer() -> Int32\n\
         {\n\
             return 42\n\
         }\n",
    );

    let checked = check_module(&module).expect("both nested calls should check");
    let outer_call = returned_call(function_named(&checked, "caller"));
    let HIRExpression::Call(inner_call) = identity_coercion_operand(&outer_call.arguments()[0])
    else {
        panic!("the outer call should retain its checked inner call argument");
    };

    assert_eq!(
        outer_call.callee().content(),
        function_named(&checked, "identity").declaration_content()
    );
    assert_eq!(
        inner_call.callee().content(),
        function_named(&checked, "answer").declaration_content()
    );
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) => Some(function),
            HIRDeclaration::Generic(_) => None,
        })
        .find(|function| function.name() == expected_name)
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the test function should contain exactly one return statement");
    };
    let HIRExpression::Call(call) = identity_coercion_operand(statement.expression()) else {
        panic!("the test function should return a checked call");
    };

    call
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
    let source_id = sources.add_source("declaration-call-contract.lace", text);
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
