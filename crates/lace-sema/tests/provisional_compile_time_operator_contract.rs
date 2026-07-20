//! Black-box contracts for the temporary compile-time operator authority.
//!
//! Runtime operators acquire meaning exclusively from provider-visible
//! metadata and ordinary callable declarations. Until the standard prelude
//! supplies its own `Int32` addition function, compile-time generic arguments
//! retain one isolated bootstrap bridge. These tests ensure that the bridge
//! neither appears in ordinary inventories nor lets a same-spelled user
//! declaration impersonate its checked-addition authority.

#[path = "support/operator_metadata.rs"]
mod support;

use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement, NameLookup,
    OperatorCallableRole, TypeConvertibilityWitness,
};
use lace_source::SourceManager;
use lace_syntax::OperatorFixity;

#[test]
fn compile_time_addition_installs_no_runtime_metadata_or_lexical_declaration() {
    let checked = check(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func from_sum() -> Int32 { return value<3 + 1>() }\n",
    );
    let value = generic_named(&checked, "value");
    let call = returned_call(function_named(&checked, "from_sum"));
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected value specialization should retain its argument");
    let metadata = checked.operator_metadata();
    let closure = metadata
        .closure(metadata.program_closure())
        .expect("the program metadata closure should resolve");

    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
    assert!(matches!(
        checked.declarations().lookup(checked.module_scope(), "+"),
        NameLookup::NotFound
    ));
    assert_eq!(
        metadata
            .operator_declared(metadata.program_closure(), OperatorFixity::Infix, "+")
            .expect("the metadata lookup should belong to this program"),
        None
    );
    assert_eq!(
        closure.providers().len(),
        1,
        "the source module should be the only ordinary metadata provider"
    );
}

#[test]
fn a_same_spelled_user_operator_remains_distinct_from_compile_time_addition() {
    let checked = check(
        "precedence Addition {}\n\
         infix operator + : Addition\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return right }\n\
         func value<N: Int32>() -> Int32 { return N }\n\
         func compile_time() -> Int32 { return value<19 + 73>() }\n\
         func runtime(left: Int32, right: Int32) -> Int32 { return left + right }\n",
    );
    let plus = function_named(&checked, "+");
    let value = generic_named(&checked, "value");
    let compile_time_call = returned_call(function_named(&checked, "compile_time"));
    let runtime_call = returned_call(function_named(&checked, "runtime"));
    let frame = checked
        .declarations()
        .substitution_environment(compile_time_call.callee().substitutions())
        .expect("the compile-time sum should select one value specialization");
    let metadata = checked.operator_metadata();
    let operator = metadata
        .operator_declared(metadata.program_closure(), OperatorFixity::Infix, "+")
        .expect("the metadata lookup should belong to this program")
        .expect("the user declaration should provide visible runtime metadata");
    let [callable] = metadata
        .callables(operator)
        .expect("the user operator identity should resolve")
    else {
        panic!("only the user function should enter the runtime callable inventory");
    };

    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(92)
        )]
    );
    assert_eq!(runtime_call.callee(), plus.declaration());
    assert_eq!(callable.role(), OperatorCallableRole::Function);
    assert_eq!(callable.exposed_declaration(), plus.declaration());
    assert_eq!(
        runtime_call.call_site().operator_declaration(),
        Some(operator)
    );
    assert_identity_arguments(runtime_call, checked.types().int32());
}

#[test]
fn non_int32_compile_time_operands_are_rejected_before_intrinsic_construction() {
    let text = "func value<T: Type>() -> Int32 { return 0 }\n\
                func invalid() -> Int32 { return value<Int32 + Int32>() }\n";
    let error = check_module(&parse_module(text))
        .expect_err("type-valued operands must not acquire integer-add authority");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid compile-time addition should produce one diagnostic");
    };
    let expression_start = text
        .rfind("Int32 + Int32")
        .expect("the fixture should contain the invalid expression");

    assert_eq!(
        diagnostic.message(),
        "compile-time addition requires `Int32` operands"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        expression_start
    );
    assert_eq!(diagnostic.primary().span().len(), "Int32".len());
    assert_eq!(
        diagnostic.primary().message(),
        "this operand has type `Type`"
    );
    let [right] = diagnostic.secondary_labels() else {
        panic!("both non-Int32 operands should be identified together");
    };
    assert_eq!(
        right.span().start().offset(),
        expression_start + "Int32 + ".len()
    );
    assert_eq!(right.span().len(), "Int32".len());
    assert_eq!(right.message(), "this operand also has type `Type`");
}

#[test]
fn runtime_int32_operands_still_fail_the_generic_argument_category_check() {
    let text = "func value<N: Int32>() -> Int32 { return N }\n\
                func invalid(n: Int32) -> Int32 { return value<n + 1>() }\n";
    let error = check_module(&parse_module(text))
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

fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the provisional bridge fixture should check")
}

fn parse_module(text: &str) -> lace_syntax::ModuleSyntax {
    let mut sources = SourceManager::new();
    support::parse_module(
        &mut sources,
        "provisional-compile-time-operator-contract.lace",
        text,
    )
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn generic_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRGenericDeclaration {
    program.modules()[0]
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
        let HIRExpression::Coercion(coercion) = argument else {
            panic!("each operator operand should retain conversion evidence");
        };
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("the same-typed operands should use identity conversion");
        };
        assert_eq!(identity.type_term(), expected);
    }
}
