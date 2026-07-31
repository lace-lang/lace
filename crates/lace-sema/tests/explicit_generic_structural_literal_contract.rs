//! Black-box contracts for structural literals in explicit generic calls.
//!
//! A fully written generic clause fixes the selected callable's type
//! parameters before runtime arguments are checked. Substitution may expose an
//! Array or tuple parameter whose canonical identity has not otherwise been
//! published by the program. That pending structural parameter is nevertheless
//! an ordinary expected context for a direct literal. Candidate probing must
//! remain read-only: only the selected specialization and structural identities
//! may enter the checked program.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_sema::{
    check_semantic_program, CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm,
    EnvironmentModuleRole, EnvironmentModuleSyntaxInput, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, PreludeSyntaxInput,
    SemanticError, SemanticProgramCheckError, SemanticProgramInput, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;

const CORE_SOURCE: &str = include_str!("../../../stdlib/core.lace");

#[test]
fn direct_and_typed_local_arrays_share_one_explicit_specialization() {
    let checked = check(
        "func first<Value>(values: Array<1, Value>) -> Value { return values[0] }\n\
         func direct() -> Int32 { return first<Int32>([43]) }\n\
         func local() -> Int32 {\n\
             let values: Array<1, Int32> = [43]\n\
             return first<Int32>(values)\n\
         }\n",
    );
    let direct = returned_call(function_named(&checked, "direct"));
    let local = returned_call(function_named(&checked, "local"));
    let first = generic_named(&checked, "first");

    assert_eq!(direct.callee(), local.callee());
    assert_eq!(
        direct.callee().content(),
        inner_function(first).declaration_content(),
    );
    assert_eq!(
        selected_type_arguments(&checked, direct),
        [checked.types().int32()],
    );

    let [direct_argument] = direct.arguments() else {
        panic!("the direct first call should retain one argument");
    };
    let HIRExpression::Array(array) = strip_identity_coercions(direct_argument.value()) else {
        panic!("the explicit specialization should materialize direct Array HIR");
    };
    assert_array_type(&checked, array.checked_type(), 1, checked.types().int32());
    assert_eq!(array.elements()[0].checked_type(), checked.types().int32());

    let [local_argument] = local.arguments() else {
        panic!("the typed-local first call should retain one argument");
    };
    assert_eq!(local_argument.checked_type(), array.checked_type());
    assert_eq!(direct.checked_type(), checked.types().int32());
    assert_eq!(local.checked_type(), checked.types().int32());
}

#[test]
fn direct_and_typed_local_tuples_share_one_explicit_specialization() {
    let checked = check(
        "func consume<Left, Right>(value: Tuple<Left, Right>) -> Int32 { return 0 }\n\
         func direct() -> Int32 { return consume<Int32, Bool>((1, true)) }\n\
         func local() -> Int32 {\n\
             let value: Tuple<Int32, Bool> = (1, true)\n\
             return consume<Int32, Bool>(value)\n\
         }\n",
    );
    let direct = returned_call(function_named(&checked, "direct"));
    let local = returned_call(function_named(&checked, "local"));
    let consume = generic_named(&checked, "consume");

    assert_eq!(direct.callee(), local.callee());
    assert_eq!(
        direct.callee().content(),
        inner_function(consume).declaration_content(),
    );
    assert_eq!(
        selected_type_arguments(&checked, direct),
        [checked.types().int32(), checked.types().bool_type()],
    );

    let [direct_argument] = direct.arguments() else {
        panic!("the direct consume call should retain one argument");
    };
    let HIRExpression::Tuple(tuple) = strip_identity_coercions(direct_argument.value()) else {
        panic!("the explicit specialization should materialize direct tuple HIR");
    };
    assert_tuple_type(
        &checked,
        tuple.checked_type(),
        &[checked.types().int32(), checked.types().bool_type()],
    );
    assert_eq!(
        tuple
            .elements()
            .iter()
            .map(HIRExpression::checked_type)
            .collect::<Vec<_>>(),
        [checked.types().int32(), checked.types().bool_type()],
    );

    let [local_argument] = local.arguments() else {
        panic!("the typed-local consume call should retain one argument");
    };
    assert_eq!(local_argument.checked_type(), tuple.checked_type());
}

#[test]
fn explicit_specialization_materializes_nested_array_and_tuple_contexts() {
    let checked = check(
        "func consume<Left, Right>(values: Array<2, Tuple<Left, Right>>) -> Int32 {\n\
             return 0\n\
         }\n\
         func caller() -> Int32 {\n\
             return consume<Int32, Bool>([(1, true), (2, false)])\n\
         }\n",
    );
    let call = returned_call(function_named(&checked, "caller"));
    let [argument] = call.arguments() else {
        panic!("the nested consume call should retain one argument");
    };
    let HIRExpression::Array(array) = strip_identity_coercions(argument.value()) else {
        panic!("the explicit specialization should materialize outer Array HIR");
    };
    let array_type = checked
        .types()
        .array_type_data(array.checked_type())
        .expect("the direct literal should retain authenticated Array identity");

    assert_eq!(normal_count(array_type.count()), 2);
    assert_tuple_type(
        &checked,
        array_type.element(),
        &[checked.types().int32(), checked.types().bool_type()],
    );
    assert!(array.elements().iter().all(|element| {
        matches!(
            strip_identity_coercions(element),
            HIRExpression::Tuple(tuple)
                if tuple.checked_type() == array_type.element()
        )
    }));
    assert_eq!(
        selected_type_arguments(&checked, call),
        [checked.types().int32(), checked.types().bool_type()],
    );
}

#[test]
fn explicit_specialization_supplies_empty_array_context() {
    let checked = check(
        "func consume<Value>(values: Array<0, Value>) -> Int32 { return 0 }\n\
         func caller() -> Int32 { return consume<Int32>([]) }\n",
    );
    let call = returned_call(function_named(&checked, "caller"));
    let [argument] = call.arguments() else {
        panic!("the empty consume call should retain one argument");
    };
    let HIRExpression::Array(array) = strip_identity_coercions(argument.value()) else {
        panic!("the explicit specialization should complete empty Array HIR");
    };

    assert!(array.elements().is_empty());
    assert_array_type(&checked, array.checked_type(), 0, checked.types().int32());
}

#[test]
fn an_outer_rigid_type_can_specialize_a_structural_literal_call() {
    let checked = check(
        "func first<Value>(values: Array<1, Value>) -> Value { return values[0] }\n\
         func relay<Value>(value: Value) -> Value { return first<Value>([value]) }\n",
    );
    let first = generic_named(&checked, "first");
    let relay = inner_function(generic_named(&checked, "relay"));
    let call = returned_call(relay);
    let [relay_parameter] = relay.parameters() else {
        panic!("relay should retain its rigid value parameter");
    };
    let [argument] = call.arguments() else {
        panic!("the rigid first call should retain one argument");
    };
    let HIRExpression::Array(array) = strip_identity_coercions(argument.value()) else {
        panic!("the rigid explicit specialization should materialize Array HIR");
    };

    assert_eq!(
        call.callee().content(),
        inner_function(first).declaration_content(),
    );
    assert_array_type(
        &checked,
        array.checked_type(),
        1,
        relay_parameter.checked_type(),
    );
    assert_eq!(call.checked_type(), relay_parameter.checked_type());
}

#[test]
fn exact_explicit_structural_candidate_wins_without_publishing_the_loser() {
    let control = check(
        "func choose<T>(value: Array<1, T>) -> Int32 { return 1 }\n\
         func caller() -> Int32 { return choose<Int32>([1]) }\n",
    );
    let control_environment_count = control.declarations().substitution_environment_count();

    for declarations in [
        "func choose<T>(value: Array<1, T>) -> Int32 { return 1 }\n\
         func choose<T>(value: Array<2, T>) -> Int32 { return 2 }\n",
        "func choose<T>(value: Array<2, T>) -> Int32 { return 2 }\n\
         func choose<T>(value: Array<1, T>) -> Int32 { return 1 }\n",
    ] {
        let checked = check(&format!(
            "{declarations}\
             func caller() -> Int32 {{ return choose<Int32>([1]) }}\n",
        ));
        let selected = generic_with_array_parameter(&checked, "choose", 1);
        let call = returned_call(function_named(&checked, "caller"));
        let [argument] = call.arguments() else {
            panic!("the selected choose call should retain one argument");
        };
        let HIRExpression::Array(array) = strip_identity_coercions(argument.value()) else {
            panic!("identity should select contextual Array materialization");
        };

        assert_eq!(
            call.callee().content(),
            inner_function(selected).declaration_content(),
        );
        assert_eq!(
            selected_type_arguments(&checked, call),
            [checked.types().int32()],
        );
        assert_array_type(&checked, array.checked_type(), 1, checked.types().int32());
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            control_environment_count,
            "the rejected explicit specialization must not publish a substitution frame",
        );
    }
}

#[test]
fn a_literal_cannot_prove_an_explicitly_specialized_symbolic_count() {
    let error = check_error(
        "func consume<N: Int>(value: Array<N, Int32>) -> Unit { return }\n\
         func relay<M: Int>() -> Unit {\n\
             let _ = consume<M>([1])\n\
             return\n\
         }\n",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one unproved symbolic count should produce one diagnostic: {:?}",
            error.diagnostics(),
        );
    };

    assert_eq!(
        diagnostic.message(),
        "array literal count cannot be proven equal to this symbolic Array count",
    );
    assert_ne!(
        diagnostic.message(),
        "overload resolution for `consume` needs more argument information",
    );
}

#[test]
fn an_unsupported_fresh_nominal_endpoint_has_a_focused_diagnostic() {
    let error = check_error(
        "struct Wrapper<Value> { let value: Value }\n\
         func consume<Value>(value: Wrapper<Value>) -> Unit { return }\n\
         func caller() -> Unit {\n\
             let _ = consume<Int32>(())\n\
             return\n\
         }\n",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one unsupported pending endpoint should produce one diagnostic: {:?}",
            error.diagnostics(),
        );
    };

    assert_eq!(
        diagnostic.message(),
        "cannot check argument 1 against this specialized pending shape",
    );
    assert!(diagnostic
        .primary()
        .message()
        .contains("fresh specialized nominal type"));
    assert_ne!(
        diagnostic.message(),
        "overload resolution for `consume` needs more argument information",
    );
}

fn check(source: &str) -> CheckedProgram {
    check_result(source).expect("the valid explicit structural fixture should check")
}

fn check_error(source: &str) -> SemanticError {
    let SemanticProgramCheckError::Semantic(error) =
        check_result(source).expect_err("the invalid explicit structural fixture should fail")
    else {
        panic!("the explicit structural fixture should have a well-formed module inventory");
    };
    error
}

fn check_result(source: &str) -> Result<CheckedProgram, SemanticProgramCheckError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_plain_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    )
    .expect("the standard prelude should parse");
    let core = parse_plain_module(&mut sources, "<lace-core>", CORE_SOURCE)
        .expect("the compiler-distributed Core source should parse");
    let primary = parse_plain_module(
        &mut sources,
        "explicit-generic-structural-literal-contract.lace",
        source,
    )
    .expect("the explicit structural contract source should parse");
    let core_chunks = [ModuleSyntaxInput::new(0, core.module())];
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
        .unwrap_or_else(|| panic!("checked HIR should contain function `{expected_name}`"))
}

fn generic_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRGenericDeclaration {
    generics_named(program, expected_name)
        .into_iter()
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain generic `{expected_name}`"))
}

fn generics_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> Vec<&'program HIRGenericDeclaration> {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == expected_name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn generic_with_array_parameter<'program>(
    program: &'program CheckedProgram,
    name: &str,
    expected_count: usize,
) -> &'program HIRGenericDeclaration {
    generics_named(program, name)
        .into_iter()
        .find(|generic| {
            let [parameter] = inner_function(generic).parameters() else {
                return false;
            };
            let Some(array) = program.types().array_type_data(parameter.checked_type()) else {
                return false;
            };
            normal_count(array.count()) == expected_count
        })
        .unwrap_or_else(|| {
            panic!("`{name}` should have a generic Array<{expected_count}, _> overload")
        })
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    function
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let return_statement = function
        .body()
        .statements()
        .iter()
        .find_map(|statement| match statement {
            HIRStatement::Return(statement) => Some(statement),
            _ => None,
        })
        .expect("the fixture function should contain one return statement");
    expression_as_call(return_statement.expression())
}

fn expression_as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = strip_identity_coercions(expression) else {
        panic!("the checked expression should contain the selected call");
    };
    call
}

fn selected_type_arguments(
    program: &CheckedProgram,
    call: &HIRCallExpression,
) -> Vec<CheckedTypeTerm> {
    let frame = program
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected callee should retain a valid environment");
    assert!(
        frame.generic().is_some(),
        "the selected structural candidate should be generic",
    );
    frame
        .arguments()
        .iter()
        .map(|argument| {
            program
                .types()
                .project_type_normal_form(argument)
                .expect("each explicit type argument should retain canonical identity")
        })
        .collect()
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}

fn assert_array_type(
    program: &CheckedProgram,
    checked_type: CheckedTypeTerm,
    expected_count: usize,
    expected_element: CheckedTypeTerm,
) {
    let array = program
        .types()
        .array_type_data(checked_type)
        .expect("the checked type should be one authenticated Array application");
    assert_eq!(normal_count(array.count()), expected_count);
    assert_eq!(array.element(), expected_element);
}

fn assert_tuple_type(
    program: &CheckedProgram,
    checked_type: CheckedTypeTerm,
    expected_elements: &[CheckedTypeTerm],
) {
    let tuple = program
        .types()
        .tuple_type_data(checked_type)
        .expect("the checked type should retain canonical tuple identity");
    assert_eq!(tuple.elements(), expected_elements);
}

fn normal_count(normal: &CompileTimeNormalForm) -> usize {
    let CompileTimeNormalForm::Concrete(value) = normal else {
        panic!("the fixture should retain a concrete Array count");
    };
    let (_, _, value) = value
        .as_signed_integer()
        .expect("the concrete Array count should be an Int value");
    usize::try_from(value).expect("the fixture count should be nonnegative")
}
