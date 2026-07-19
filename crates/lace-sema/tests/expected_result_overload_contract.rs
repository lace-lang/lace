//! Public contracts for expected-result evidence in overload selection.
//!
//! A deferred call remains unresolved after bottom-up prechecking. Coercion may
//! then supply an expected result type before candidate comparison, allowing
//! surrounding source context to reject or distinguish declarations. The
//! selected result conversion remains explicit in checked HIR; removing that
//! context restores ambiguity rather than selecting by declaration order.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn expected_result_selects_the_only_compatible_overload_in_either_source_order() {
    for declarations in [
        "func choose(value: Int32) -> Int { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int32) -> Int { return 0 }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(value) }}\n"
        ));
        let caller = unique_function_named(&checked, "caller");
        let HIRExpression::Coercion(result_coercion) = returned_expression(caller) else {
            panic!("expected-result selection should retain its conversion witness");
        };
        let TypeConvertibilityWitness::Identity(identity) = result_coercion.witness() else {
            panic!("the selected Int32 result should use identity evidence");
        };
        let HIRExpression::Call(call) = result_coercion.operand() else {
            panic!("the result witness should wrap the selected native call");
        };
        let selected =
            overloaded_function_with_return_type(&checked, "choose", checked.types().int32());

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(call.checked_type(), checked.types().int32());
        assert_eq!(identity.type_term(), checked.types().int32());
        assert_eq!(result_coercion.checked_type(), checked.types().int32());
    }
}

#[test]
fn removing_expected_result_context_restores_ambiguity() {
    let error = check_module(&parse_module(
        "func choose(value: Int32) -> Int { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Int32 {\n\
             let _ = choose(value)\n\
             return 0\n\
         }\n",
    ))
    .expect_err("a discarded call has no result context to distinguish the overloads");
    let [diagnostic] = error.diagnostics() else {
        panic!("the context-free call should produce one ambiguity diagnostic");
    };

    assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
    assert_eq!(
        diagnostic.primary().message(),
        "more than one declaration accepts these arguments"
    );
    let [ordering_note, first_candidate, second_candidate] = diagnostic.notes() else {
        panic!("ambiguity should explain both candidate evidence vectors");
    };
    assert_eq!(
        ordering_note.message(),
        "no candidate is better on every available conversion criterion"
    );
    for (ordinal, note) in [first_candidate, second_candidate].into_iter().enumerate() {
        assert_eq!(
            note.message(),
            format!(
                "candidate {} evidence: argument 1 uses identity",
                ordinal + 1
            )
        );
    }
}

#[test]
fn a_unique_outer_parameter_propagates_its_expected_type_to_a_nested_call() {
    let checked = check(
        "func choose(value: Int32) -> Int { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func consume(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Int32 { return consume(choose(value)) }\n",
    );
    let caller = unique_function_named(&checked, "caller");
    let outer = coercion_operand_as_call(returned_expression(caller));
    let [HIRExpression::Coercion(nested_result)] = outer.arguments() else {
        panic!("the outer parameter should complete the nested deferred call");
    };
    let TypeConvertibilityWitness::Identity(_) = nested_result.witness() else {
        panic!("the selected nested result should retain identity evidence");
    };
    let HIRExpression::Call(nested_call) = nested_result.operand() else {
        panic!("the nested result witness should wrap the selected call");
    };
    let selected =
        overloaded_function_with_return_type(&checked, "choose", checked.types().int32());

    assert_eq!(
        outer.callee(),
        unique_function_named(&checked, "consume").declaration()
    );
    assert_eq!(nested_call.callee(), selected.declaration());
}

#[test]
fn incompatible_results_explain_why_no_overload_matches_the_context() {
    let error = check_module(&parse_module(
        "func choose(value: Int32, kind: Type) -> Int { return 0 }\n\
         func choose(value: Int32, kind: Type) -> Type { return kind }\n\
         func caller(value: Int32, kind: Type) -> Int32 { return choose(value, kind) }\n",
    ))
    .expect_err("neither native result is convertible to the required Int32 result");
    let [diagnostic] = error.diagnostics() else {
        panic!("result rejection should produce one explanatory call-site diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `choose` accepts this call"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "no declaration matches the arguments and expected result `Int32`"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
    assert!(diagnostic.secondary_labels().iter().all(|label| {
        label.message().contains("candidate result") && label.message().contains("expected `Int32`")
    }));
}

fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the expected-result fixture should check")
}

fn unique_function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let mut functions = ordinary_functions_named(program, name).into_iter();
    let function = functions
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain `{name}`"));
    assert!(functions.next().is_none(), "`{name}` should be unique");
    function
}

fn overloaded_function_with_return_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    return_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| function.return_type() == return_type)
        .unwrap_or_else(|| panic!("`{name}` should have an overload returning the requested type"))
}

fn ordinary_functions_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    statement.expression()
}

fn coercion_operand_as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("the return context should preserve a coercion witness");
    };
    let HIRExpression::Call(call) = coercion.operand() else {
        panic!("the return coercion should wrap the outer call");
    };
    call
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("expected-result-overload-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
