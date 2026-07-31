//! Public contracts for expected types flowing through nested call trees.
//!
//! Prechecking preserves both named and infix calls without selecting their
//! overloads. An enclosing candidate may then supply a parameter endpoint to
//! a nested call, but that context remains private to the candidate until the
//! complete outer interpretation wins. These contracts make that recursive
//! boundary observable: coherent context reaches every nested call, competing
//! contexts remain ambiguous, and only the selected tree publishes HIR or
//! conversion evidence.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, CheckedTypeTerm, HIRCallExpression,
    HIRCoercionExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration,
    HIRStatement, KernelSyntaxInput, ModuleSyntaxInput, PreludeSyntaxInput, SemanticError,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn expected_int32_reaches_nested_named_and_infix_calls() {
    let checked = check(
        "func add(left: Int, right: Int) -> Int { return left }\n\
         func add(left: Int32, right: Int32) -> Int32 { return left }\n\
         func preserve(value: Int) -> Int { return value }\n\
         func preserve(value: Int32) -> Int32 { return value }\n\
         func named() -> Int32 { return preserve(add(0, 2147483647)) }\n\
         func infix() -> Int32 { return (0 - 2147483647) - 1 }\n",
    )
    .expect("one Int32 expectation should complete both nested call shapes");

    let named = returned_call(function_named(&checked, "named"));
    let nested_named = call_argument_as_call(named, 0);
    assert_eq!(
        named.callee(),
        overloaded_function_with_parameter_type(&checked, "preserve", checked.types().int32())
            .declaration(),
    );
    assert_eq!(
        nested_named.callee(),
        overloaded_function_with_parameter_type(&checked, "add", checked.types().int32())
            .declaration(),
    );

    let outer_infix = returned_call(function_named(&checked, "infix"));
    let nested_infix = call_argument_as_call(outer_infix, 0);
    assert_eq!(outer_infix.checked_type(), checked.types().int32());
    assert_eq!(nested_infix.checked_type(), checked.types().int32());
    assert!(outer_infix.call_site().operator_declaration().is_some());
    assert!(nested_infix.call_site().operator_declaration().is_some());
}

#[test]
fn an_inferred_generic_endpoint_contextualizes_its_nested_argument() {
    let checked = check(
        "func choose(value: Int, other: Int) -> Int { return value }\n\
         func choose(value: Int32, other: Int32) -> Int32 { return value }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Int32 { return identity(choose(1, 2)) }\n",
    )
    .expect("the expected result should ground T before its nested argument is completed");
    let outer = returned_call(function_named(&checked, "caller"));
    let nested = call_argument_as_call(outer, 0);
    let frame = checked
        .declarations()
        .substitution_environment(outer.callee().substitutions())
        .expect("the selected generic call should retain its specialization frame");

    assert_eq!(
        frame.generic(),
        Some(generic_named(&checked, "identity").declaration())
    );
    assert_eq!(outer.checked_type(), checked.types().int32());
    assert_eq!(nested.checked_type(), checked.types().int32());
    assert_eq!(
        nested.callee(),
        overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32())
            .declaration(),
    );
}

#[test]
fn nested_completion_is_not_specific_to_integer_literals() {
    let checked = check(
        "func produce() -> Bool { return true }\n\
         func produce() -> Int32 { return 0 }\n\
         func preserve(value: Bool) -> Bool { return value }\n\
         func preserve(value: Int32) -> Int32 { return value }\n\
         func caller() -> Bool { return preserve(produce()) }\n",
    )
    .expect("ordinary Bool context should flow through the same nested boundary");
    let outer = returned_call(function_named(&checked, "caller"));
    let nested = call_argument_as_call(outer, 0);

    assert_eq!(outer.checked_type(), checked.types().bool_type());
    assert_eq!(nested.checked_type(), checked.types().bool_type());
    assert_eq!(
        nested.callee(),
        overloaded_function_with_return_type(&checked, "produce", checked.types().bool_type())
            .declaration(),
    );
}

#[test]
fn conflicting_outer_expectations_preserve_ambiguity_in_both_orders() {
    for declarations in [
        "func consume(value: Int) -> Bool { return true }\n\
         func consume(value: Int32) -> Bool { return false }\n",
        "func consume(value: Int32) -> Bool { return false }\n\
         func consume(value: Int) -> Bool { return true }\n",
    ] {
        let error = check(&format!(
            "func produce() -> Int {{ return 0 }}\n\
             func produce() -> Int32 {{ return 0 }}\n\
             {declarations}\
             func caller() -> Bool {{ return consume(produce()) }}\n"
        ))
        .expect_err("two coherent nested interpretations must not be chosen by source order");
        let [diagnostic] = error.diagnostics() else {
            panic!("the conflicting outer contexts should produce one diagnostic");
        };

        assert_eq!(diagnostic.message(), "call to `consume` is ambiguous");
        assert_eq!(
            diagnostic.primary().message(),
            "more than one declaration accepts these arguments"
        );
    }
}

#[test]
fn a_rejected_outer_world_leaks_no_nested_failure_diagnostic() {
    let checked = check(
        "func produce() -> Bool { return true }\n\
         func produce() -> Unit { return () }\n\
         func consume(value: Int32) -> Bool { return false }\n\
         func consume(value: Bool) -> Bool { return value }\n\
         func caller() -> Bool { return consume(produce()) }\n",
    )
    .expect("the failed Int32 interpretation must be silent when the Bool interpretation succeeds");
    let outer = returned_call(function_named(&checked, "caller"));
    let nested = call_argument_as_call(outer, 0);

    assert_eq!(
        outer.callee(),
        overloaded_function_with_parameter_type(&checked, "consume", checked.types().bool_type())
            .declaration(),
    );
    assert_eq!(
        nested.callee(),
        overloaded_function_with_return_type(&checked, "produce", checked.types().bool_type())
            .declaration(),
    );
}

#[test]
fn nested_argument_identity_still_outranks_a_better_result_conversion() {
    for declarations in [
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int) -> Int { return value }\n",
        "func choose(value: Int) -> Int { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "func source() -> Int32 {{ return 1 }}\n\
             func source() -> Bool {{ return true }}\n\
             {declarations}\
             func caller() -> Int {{ return choose(source()) }}\n"
        ))
        .expect("nested argument identity must win before expected-result quality is compared");
        let result = returned_coercion(function_named(&checked, "caller"));
        let outer = expression_as_call(result.operand());
        let nested = call_argument_as_call(outer, 0);

        assert_eq!(
            outer.callee(),
            overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32())
                .declaration(),
        );
        assert_eq!(
            nested.callee(),
            overloaded_function_with_return_type(&checked, "source", checked.types().int32())
                .declaration()
        );
        assert!(matches!(
            result.witness(),
            TypeConvertibilityWitness::UserDefined(_)
        ));
        assert_eq!(
            checked.protocols().witness_count(),
            1,
            "the rejected outer world must publish neither its nested conversion nor a witness"
        );
    }
}

#[test]
fn nested_arguments_materialize_once_in_written_left_to_right_order() {
    let checked = check(
        "func left() -> Int { return 1 }\n\
         func left() -> Int32 { return 1 }\n\
         func right() -> Int { return 2 }\n\
         func right() -> Int32 { return 2 }\n\
         func combine(left: Int, right: Int) -> Int { return left }\n\
         func combine(left: Int32, right: Int32) -> Int32 { return left }\n\
         func caller() -> Int32 { return combine(left(), right()) }\n",
    )
    .expect("one selected candidate tree should materialize each source argument once");
    let outer = returned_call(function_named(&checked, "caller"));
    let [left, right] = outer.arguments() else {
        panic!("the selected outer call should retain two written arguments");
    };
    let left = expression_as_call(left.value());
    let right = expression_as_call(right.value());

    assert_eq!(
        left.callee(),
        function_named_with_return_type(&checked, "left", checked.types().int32()).declaration()
    );
    assert_eq!(
        right.callee(),
        function_named_with_return_type(&checked, "right", checked.types().int32()).declaration()
    );
    assert_ne!(left.callee(), right.callee());
}

#[test]
fn a_still_unconstrained_generic_endpoint_does_not_default_a_nested_call() {
    let error = check(
        "func produce() -> Int { return 0 }\n\
         func produce() -> Int32 { return 0 }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Unit { let _ = identity(produce()) }\n",
    )
    .expect_err("an unconstrained outer T must not make the nested overload choose Int");
    let [diagnostic] = error.diagnostics() else {
        panic!("the underconstrained generic call should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot infer generic argument `T` for `identity`",
        "the missing outer evidence must be diagnosed before any nested default is chosen",
    );
}

#[test]
fn nested_integer_defaults_remain_a_final_context_free_fallback() {
    let checked = check(
        "func add(left: Int, right: Int) -> Int { return left }\n\
         func add(left: Int32, right: Int32) -> Int32 { return left }\n\
         func caller() -> Unit { let _ = add(add(1, 2), add(3, 4)) }\n",
    )
    .expect("after contextual evidence is exhausted, every nested literal should default to Int");
    let outer = expression_as_call(discarded_initializer(function_named(&checked, "caller")));

    assert_eq!(outer.checked_type(), checked.types().int());
    assert_eq!(
        call_argument_as_call(outer, 0).checked_type(),
        checked.types().int()
    );
    assert_eq!(
        call_argument_as_call(outer, 1).checked_type(),
        checked.types().int()
    );
}

fn returned_coercion(function: &HIRFunction) -> &HIRCoercionExpression {
    let HIRExpression::Coercion(coercion) = returned_expression(function) else {
        panic!("the fixture should retain its result conversion");
    };
    coercion
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    expression_as_call(returned_expression(function))
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    statement.expression()
}

fn discarded_initializer(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Binding(binding)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one discarded binding");
    };
    binding.initializer()
}

fn call_argument_as_call(call: &HIRCallExpression, ordinal: usize) -> &HIRCallExpression {
    expression_as_call(call.arguments()[ordinal].value())
}

fn expression_as_call(mut expression: &HIRExpression) -> &HIRCallExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        expression = coercion.operand();
    }
    let HIRExpression::Call(call) = expression else {
        panic!("the expression should resolve to one checked call");
    };
    call
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let functions = ordinary_functions_named(program, name);
    let [function] = functions.as_slice() else {
        panic!("expected one ordinary function named `{name}`");
    };
    function
}

fn function_named_with_return_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    return_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    overloaded_function_with_return_type(program, name, return_type)
}

fn overloaded_function_with_parameter_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    parameter_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| function.parameters()[0].checked_type() == parameter_type)
        .unwrap_or_else(|| panic!("`{name}` should have the requested parameter type"))
}

fn overloaded_function_with_return_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    return_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| function.return_type() == return_type)
        .unwrap_or_else(|| panic!("`{name}` should have the requested result type"))
}

fn ordinary_functions_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn generic_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRGenericDeclaration {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected one generic named `{name}`"))
}

struct Fixture {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl Fixture {
    fn new(user_text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_source =
            sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
        let user_source = sources.add_source("nested-expected-type-contract.lace", user_text);
        let prelude = parse_module(&sources, prelude_source);
        let user = parse_module(&sources, user_source);

        Self {
            _sources: sources,
            kernel,
            prelude,
            user,
        }
    }

    fn check(&self) -> Result<CheckedProgram, SemanticError> {
        check_modules_with_prelude_and_scraps(
            KernelSyntaxInput::new(self.kernel.module()),
            PreludeSyntaxInput::new(&self.prelude),
            &[ModuleSyntaxInput::new(0, &self.user)],
            &[],
            &[],
        )
    }
}

fn check(text: &str) -> Result<CheckedProgram, SemanticError> {
    Fixture::new(text).check()
}

fn parse_module(sources: &SourceManager, source_id: lace_source::SourceID) -> ModuleSyntax {
    let source = sources
        .source(source_id)
        .expect("fixture source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("fixture text should form one source span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("fixture should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("fixture should parse")
}
