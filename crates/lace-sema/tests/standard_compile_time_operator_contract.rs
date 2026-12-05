//! Black-box contracts for declaration-backed compile-time `Int32` addition.
//!
//! Compile-time syntax and runtime syntax share the standard prelude's operator
//! metadata and ordinary overload inventory. Only after that ordinary decision
//! selects the exact compiler-validated standard-add function may semantic
//! checking reify the `IntegerAdd` compile-time operation. These tests protect
//! both halves of that boundary: kernel-only checking invents no standard
//! declaration, while user overloads participate without gaining authority
//! merely from the `+` spelling.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_sema::KernelSyntaxInput;
#[path = "support/operator_metadata.rs"]
mod support;

use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, CheckedProgram, CompileTimeNormalForm,
    HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration,
    HIRStatement, ModuleSyntaxInput, OperatorCallableRole, PreludeSyntaxInput, SemanticError,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::SourceManager;
use lace_syntax::OperatorFixity;

#[test]
fn standard_addition_supplies_both_ordinary_metadata_and_compile_time_meaning() {
    let checked = check_with_standard_prelude(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func from_sum() -> Int32 { return value<3 + 1>() }\n",
    )
    .expect("the standard prelude should make compile-time addition available");
    let value = generic_named(&checked, "value");
    let call = returned_call(function_named(&checked, "from_sum"));
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected value specialization should retain its argument");
    let closure = primary_closure(&checked);
    let metadata = checked.operator_metadata();
    let projection = metadata
        .provider_projection(closure)
        .expect("the primary closure should have an operator-provider projection");
    let operator = metadata
        .operator_declared(closure, OperatorFixity::Infix, "+")
        .expect("the metadata lookup should belong to this program")
        .expect("the standard prelude should declare infix plus");
    let standard_add = prelude_function_named(&checked, "+");
    let callable = metadata
        .callables(closure, operator)
        .expect("standard plus metadata should resolve")
        .iter()
        .find(|callable| callable.exposed_declaration() == standard_add.declaration())
        .expect("the standard prelude function should attach to plus metadata");

    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
    assert_eq!(callable.role(), OperatorCallableRole::Function);
    assert_eq!(
        projection.providers().len(),
        2,
        "the production closure should contain prelude and user providers"
    );
}

#[test]
fn nested_standard_additions_receive_the_generic_argument_expectation() {
    let checked = check_with_standard_prelude(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func from_nested_sum() -> Int32 { return value<(1 + 2) + (3 + 4)>() }\n",
    )
    .expect("the Int32 generic endpoint should complete every nested addition");
    let value = generic_named(&checked, "value");
    let call = returned_call(function_named(&checked, "from_nested_sum"));
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected value specialization should retain its argument");

    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(10)
        )]
    );
}

#[test]
fn kernel_only_checking_does_not_synthesize_standard_addition() {
    let text = "func value<N: Int32>() -> Int32 { return N }\n\
                func from_sum() -> Int32 { return value<3 + 1>() }\n";
    let module = parse_module(text);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("kernel-only checking must not invent the standard plus declaration");
    let [diagnostic] = error.diagnostics() else {
        panic!("the missing standard metadata should produce one diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown infix operator `+`");
}

#[test]
fn standard_int32_operators_do_not_change_an_uncontextualized_literals_int_default() {
    let checked = check_with_standard_prelude(
        "func preserve_default() -> Int32 {\n\
             let _ = 7\n\
             return 0\n\
         }\n",
    )
    .expect("standard operator candidates should not affect an unrelated literal");
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] =
        function_named(&checked, "preserve_default")
            .body()
            .statements()
    else {
        panic!("the fixture should retain one discard before its return");
    };
    let HIRExpression::IntegerLiteral(literal) = binding.initializer() else {
        panic!("the uncontextualized initializer should materialize as an integer literal");
    };

    assert_eq!(literal.checked_type(), checked.types().int());
}

#[test]
fn a_distinct_bool_overload_participates_without_acquiring_integer_add_authority() {
    let checked = check_with_standard_prelude(
        "infix func +(left: Bool, right: Bool) -> Bool { return right }\n\
         func value<N: Int32>() -> Int32 { return N }\n\
         func compile_time() -> Int32 { return value<19 + 73>() }\n\
         func runtime(left: Bool, right: Bool) -> Bool { return left + right }\n",
    )
    .expect("a distinct user overload should coexist with standard Int32 addition");
    let plus = function_named(&checked, "+");
    let value = generic_named(&checked, "value");
    let compile_time_call = returned_call(function_named(&checked, "compile_time"));
    let runtime_call = returned_call(function_named(&checked, "runtime"));
    let frame = checked
        .declarations()
        .substitution_environment(compile_time_call.callee().substitutions())
        .expect("the compile-time sum should select one value specialization");
    let closure = primary_closure(&checked);
    let metadata = checked.operator_metadata();
    let operator = metadata
        .operator_declared(closure, OperatorFixity::Infix, "+")
        .expect("the metadata lookup should belong to this program")
        .expect("the standard prelude should provide visible plus metadata");
    let callable = metadata
        .callables(closure, operator)
        .expect("the standard operator identity should resolve")
        .iter()
        .find(|candidate| candidate.exposed_declaration() == plus.declaration())
        .expect("the Bool overload should enter the ordinary callable inventory");

    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(92)
        )]
    );
    assert_eq!(runtime_call.callee(), plus.declaration());
    assert_eq!(callable.role(), OperatorCallableRole::Function);
    assert_eq!(
        runtime_call.call_site().operator_declaration(),
        Some(operator)
    );
    assert_identity_arguments(runtime_call, checked.types().bool_type());
}

#[test]
fn a_same_signature_user_addition_is_ambiguous_at_compile_time() {
    let text = "infix func +(left: Int32, right: Int32) -> Int32 { return right }\n\
                func value<N: Int32>() -> Int32 { return N }\n\
                func invalid() -> Int32 { return value<19 + 73>() }\n";
    let error = check_with_standard_prelude(text)
        .expect_err("ordinary selection must not prefer standard plus over an equal user overload");
    let [diagnostic] = error.diagnostics() else {
        panic!("the tied standard and user functions should produce one diagnostic");
    };
    let expression_start = text
        .rfind("19 + 73")
        .expect("the fixture should contain the ambiguous expression");

    assert_eq!(diagnostic.message(), "call to `+` is ambiguous");
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        expression_start
    );
    assert_eq!(diagnostic.primary().span().len(), "19 + 73".len());
    assert_eq!(
        diagnostic.primary().message(),
        "more than one declaration accepts these arguments"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
}

#[test]
fn selecting_a_user_bool_addition_does_not_make_it_compile_time_evaluable() {
    let text = "infix func +(left: Bool, right: Bool) -> Bool { return right }\n\
                func value<N: Bool>() -> Bool { return N }\n\
                func invalid<Left: Bool, Right: Bool>() -> Bool {\n\
                    return value<Left + Right>()\n\
                }\n";
    let error = check_with_standard_prelude(text)
        .expect_err("a nonstandard winner must not acquire IntegerAdd authority from spelling");
    let [diagnostic] = error.diagnostics() else {
        panic!("the runtime-only user call should produce one generic-argument diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic argument 1 to `value` is not available at compile time"
    );
    assert_eq!(diagnostic.primary().span().len(), "Left + Right".len());
    assert_eq!(
        diagnostic.primary().message(),
        "this expression requires runtime evaluation"
    );
}

#[test]
fn standard_target_int_addition_does_not_acquire_int32_compile_time_authority() {
    let text = "func value<N: Int>() -> Int { return N }\n\
                func invalid() -> Int { return value<3 + 1>() }\n";
    let error = check_with_standard_prelude(text)
        .expect_err("the runtime-only standard Int wrapper must not reify IntegerAdd");
    let [diagnostic] = error.diagnostics() else {
        panic!("the mismatched compile-time carrier should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic argument 1 to `value` is not available at compile time"
    );
    assert_eq!(diagnostic.primary().span().len(), "3 + 1".len());
    assert_eq!(
        diagnostic.primary().message(),
        "this expression requires runtime evaluation"
    );
}

#[test]
fn standard_target_int_multiplication_remains_runtime_only() {
    // Selecting `Int32 *` for the literal product would produce the same
    // rejection, because that product is runtime-only too. Generic `Int`
    // operands are accepted only by `Int *`, so the second case observes the
    // target-`Int` product itself.
    let cases = [
        (
            "func value<N: Int>() -> Int { return N }\n\
             func invalid() -> Int { return value<3 * 1>() }\n",
            "3 * 1",
        ),
        (
            "func value<N: Int>() -> Int { return N }\n\
             func invalid<Left: Int, Right: Int>() -> Int {\n\
                 return value<Left * Right>()\n\
             }\n",
            "Left * Right",
        ),
    ];

    for (text, product) in cases {
        let error = check_with_standard_prelude(text)
            .expect_err("the standard Int product must not acquire compile-time authority");
        let [diagnostic] = error.diagnostics() else {
            panic!("the runtime-only product `{product}` should produce one diagnostic");
        };
        let product_start = text
            .rfind(product)
            .expect("the fixture should contain the runtime-only product");

        assert_eq!(
            diagnostic.message(),
            "generic argument 1 to `value` is not available at compile time"
        );
        assert_eq!(diagnostic.primary().span().start().offset(), product_start);
        assert_eq!(diagnostic.primary().span().len(), product.len());
        assert_eq!(
            diagnostic.primary().message(),
            "this expression requires runtime evaluation"
        );
    }
}

#[test]
fn runtime_int32_operands_still_fail_the_generic_argument_category_check() {
    let text = "func value<N: Int32>() -> Int32 { return N }\n\
                func invalid(n: Int32) -> Int32 { return value<n + 1>() }\n";
    let error = check_with_standard_prelude(text)
        .expect_err("an Int32 runtime parameter is not a compile-time value");
    let [diagnostic] = error.diagnostics() else {
        panic!("the runtime-only sum should produce one generic-argument diagnostic");
    };
    let expression_start = text
        .rfind("n + 1")
        .expect("the fixture should contain the runtime-only expression");

    assert_eq!(
        diagnostic.message(),
        "generic argument 1 to `value` is not available at compile time"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        expression_start
    );
    assert_eq!(diagnostic.primary().span().len(), "n + 1".len());
    assert_eq!(
        diagnostic.primary().message(),
        "this expression requires runtime evaluation"
    );
}

fn check_with_standard_prelude(text: &str) -> Result<CheckedProgram, SemanticError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = support::parse_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    );
    let module = support::parse_module(
        &mut sources,
        "standard-compile-time-operator-contract.lace",
        text,
    );

    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &module)],
        &[],
        &[],
    )
}

fn primary_closure(checked: &CheckedProgram) -> lace_sema::ModuleProviderClosureID {
    checked
        .provider_visibility_context(checked.module_scope())
        .expect("the primary module scope owns one provider closure")
        .module_closure()
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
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
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn prelude_function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .prelude_module()
        .and_then(|module| module.hir())
        .expect("the production fixture should publish checked prelude HIR")
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected one standard prelude function named `{name}`"))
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
        .unwrap_or_else(|| panic!("expected a generic function named `{name}`"))
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the contract function should contain one return statement");
    };
    let expression = match statement.expression() {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    };
    let HIRExpression::Call(call) = expression else {
        panic!("the contract function should return an ordinary call");
    };
    call
}

fn assert_identity_arguments(call: &HIRCallExpression, expected: lace_sema::CheckedTypeTerm) {
    let [left, right] = call.arguments() else {
        panic!("an infix call should retain two operands");
    };
    for argument in [left, right] {
        let HIRExpression::Coercion(coercion) = argument.value() else {
            panic!("each operator operand should retain conversion evidence");
        };
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("the same-typed operands should use identity conversion");
        };
        assert_eq!(identity.type_term(), expected);
    }
}
