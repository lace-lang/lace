//! Public contracts for candidate-local inference of generic call arguments.
//!
//! Omitting `<...>` does not give a generic declaration priority over an
//! ordinary declaration, nor does it turn an unrelated runtime value into a
//! compile-time argument. Each generic candidate instead solves its telescope
//! from argument and result evidence in isolation. Only the selected ground
//! specialization receives durable declaration identity.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement, NeutralCompileTimeTerm,
    SemanticQuery, TypeConvertibilityWitness,
};

#[test]
fn checked_argument_alone_infers_a_unique_generic_type_argument() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 {\n\
             let _ = identity(value)\n\
             return value\n\
         }\n",
    );
    let call = discarded_call(function_named(&checked, "caller"));
    let identity = generic_named(&checked, "identity");
    let frame = selected_frame(&checked, call);

    assert_eq!(
        call.callee().content(),
        inner_function(identity).declaration_content()
    );
    assert_eq!(frame.generic(), Some(identity.declaration()));
    assert_concrete_type_argument(frame.arguments(), checked.types().int32().type_id());
    assert_eq!(call.checked_type(), checked.types().int32());
    assert_identity_argument(call, checked.types().int32());
}

#[test]
fn a_context_free_tuple_literal_infers_one_compound_generic_argument() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Unit {\n\
             let _ = identity((1, true))\n\
             return\n\
         }\n",
    );
    let call = discarded_call(function_named(&checked, "caller"));
    let inferred = only_inferred_type_argument(&checked, call);
    let tuple = checked
        .types()
        .tuple_type_data(inferred)
        .expect("the inferred generic argument should retain tuple identity");
    let [argument] = call.arguments() else {
        panic!("identity should retain its one selected argument");
    };
    let HIRExpression::Tuple(argument) = argument.value() else {
        panic!("selected contextual materialization should retain tuple HIR");
    };

    assert_eq!(
        tuple.elements(),
        &[checked.types().int(), checked.types().bool_type()],
    );
    assert_eq!(argument.checked_type(), inferred);
    assert_eq!(call.checked_type(), inferred);
}

#[test]
fn an_enclosing_rigid_type_parameter_is_a_ground_inferred_argument() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func relay<U>(value: U) -> U {\n\
             let _ = identity(value)\n\
             return value\n\
         }\n",
    );
    let relay = generic_named(&checked, "relay");
    let relay_parameter = &relay.parameters()[0];
    let call = discarded_call(inner_function(relay));
    let frame = selected_frame(&checked, call);

    assert_eq!(
        frame.arguments(),
        [CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::RigidParameter(relay_parameter.declaration())
        )]
    );
    assert_identity_argument(call, relay_parameter.type_term().unwrap());
}

#[test]
fn expected_result_alone_can_infer_a_generic_type_argument() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller() -> Int32 { return identity(0) }\n",
    );
    let call = returned_call(function_named(&checked, "caller"));
    let identity = generic_named(&checked, "identity");
    let frame = selected_frame(&checked, call);

    assert_eq!(
        call.callee().content(),
        inner_function(identity).declaration_content()
    );
    assert_concrete_type_argument(frame.arguments(), checked.types().int32().type_id());
    assert_eq!(call.checked_type(), checked.types().int32());
    assert!(matches!(
        call.arguments(),
        [argument] if matches!(argument.value(), HIRExpression::IntegerLiteral(_))
    ));
}

#[test]
fn generic_status_never_replaces_argument_or_result_evidence() {
    for declarations in [
        "func choose(value: Int32) -> Int { return 0 }\n\
         func choose<T>(value: T) -> T { return value }\n",
        "func choose<T>(value: T) -> T { return value }\n\
         func choose(value: Int32) -> Int { return 0 }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(value) }}\n"
        ));
        let call = returned_call(function_named(&checked, "caller"));

        assert!(selected_frame(&checked, call).generic().is_some());
    }

    for declarations in [
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose<T>(value: T) -> Int { return 0 }\n",
        "func choose<T>(value: T) -> Int { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(value) }}\n"
        ));
        let call = returned_call(function_named(&checked, "caller"));

        assert!(selected_frame(&checked, call).generic().is_none());
    }

    for declarations in [
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose<T>(value: T) -> T { return value }\n",
        "func choose<T>(value: T) -> T { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    ] {
        let module = parse_module(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{\n\
                 let _ = choose(value)\n\
                 return value\n\
             }}\n"
        ));
        let error = check_module(module.kernel_input(), module.module())
            .expect_err("an exact generic/ordinary evidence tie should remain ambiguous");
        let [diagnostic] = error.diagnostics() else {
            panic!("one tied call should produce one diagnostic");
        };

        assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
        assert_eq!(diagnostic.secondary_labels().len(), 2);
    }
}

#[test]
fn an_unsolved_value_parameter_does_not_mask_or_mutate_an_ordinary_winner() {
    for declarations in [
        "func choose<N: Int32>(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose<N: Int32>(value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{\n\
             let _ = choose(value)\n\
             return value\n\
         }}\n"
        ));
        let call = discarded_call(function_named(&checked, "caller"));

        assert!(selected_frame(&checked, call).generic().is_none());
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            1,
            "an unrelated runtime Int32 value must not become the compile-time N"
        );
    }
}

#[test]
fn a_lone_unsolved_parameter_names_the_missing_argument_and_its_binder() {
    let text = "func choose<T>(value: Int32) -> Int32 { return value }\n\
                func caller(value: Int32) -> Int32 {\n\
                    let _ = choose(value)\n\
                    return value\n\
                }\n";
    let module = parse_module(text);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the call contains no evidence from which T can be inferred");
    let [diagnostic] = error.diagnostics() else {
        panic!("one underconstrained call should produce one diagnostic");
    };
    let binder_offset = text.find("<T>").unwrap() + 1;

    assert_eq!(
        diagnostic.message(),
        "cannot infer generic argument `T` for `choose`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this call provides no evidence that determines `T`"
    );
    assert!(diagnostic.secondary_labels().iter().any(|label| {
        label.span().start().offset() == binder_offset
            && label.span().len() == 1
            && label.message() == "generic parameter `T` declared here"
    }));
    assert!(diagnostic.notes().iter().any(|note| note
        .message()
        .contains("supply an explicit generic argument")));
}

#[test]
fn tied_inferred_generic_candidates_remain_ambiguous_in_either_order() {
    for declarations in [
        "func choose<T>(left: T, right: Int32) -> Int32 { return right }\n\
         func choose<T>(left: Int32, right: T) -> Int32 { return left }\n",
        "func choose<T>(left: Int32, right: T) -> Int32 { return left }\n\
         func choose<T>(left: T, right: Int32) -> Int32 { return right }\n",
    ] {
        let module = parse_module(&format!(
            "{declarations}func caller(left: Int32, right: Int32) -> Int32 {{\n\
                 let _ = choose(left, right)\n\
                 return left\n\
             }}\n"
        ));
        let error = check_module(module.kernel_input(), module.module())
            .expect_err("equally applicable inferred generic candidates should be ambiguous");
        let [diagnostic] = error.diagnostics() else {
            panic!("one tied inferred call should produce one diagnostic");
        };

        assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
        assert_eq!(diagnostic.secondary_labels().len(), 2);
    }
}

#[test]
fn inferred_and_explicit_calls_share_the_canonical_selected_specialization() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func identity<T, U>(value: T) -> T { return value }\n\
         func inferred(value: Int32) -> Int32 { return identity(value) }\n\
         func explicit(value: Int32) -> Int32 { return identity<Int32>(value) }\n",
    );
    let inferred = returned_call(function_named(&checked, "inferred"));
    let explicit = returned_call(function_named(&checked, "explicit"));

    assert_eq!(inferred.callee(), explicit.callee());
    assert_eq!(
        checked.declarations().substitution_environment_count(),
        2,
        "the empty frame and one canonical selected specialization should exist"
    );
    assert!(checked
        .semantic_database()
        .record(SemanticQuery::CallableSignature(inferred.callee()))
        .is_some());
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the inferred generic call fixture should check")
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
        .unwrap_or_else(|| panic!("expected a generic declaration named `{name}`"))
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    function
}

fn discarded_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = function.body().statements()
    else {
        panic!("the fixture should discard one call before returning");
    };
    assert!(binding.pattern().introduced_local().is_none());
    expression_as_call(binding.initializer())
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture should contain one return statement");
    };
    expression_as_call(statement.expression())
}

fn expression_as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let expression = match expression {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    };
    let HIRExpression::Call(call) = expression else {
        panic!("the checked expression should contain the selected call");
    };
    call
}

fn selected_frame<'program>(
    program: &'program CheckedProgram,
    call: &HIRCallExpression,
) -> &'program lace_sema::SubstitutionEnvironment {
    program
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected callee should retain a valid environment")
}

fn only_inferred_type_argument(
    program: &CheckedProgram,
    call: &HIRCallExpression,
) -> lace_sema::CheckedTypeTerm {
    let [argument] = selected_frame(program, call).arguments() else {
        panic!("the selected generic should infer one type argument");
    };

    program
        .types()
        .project_type_normal_form(argument)
        .expect("the inferred normal form should denote one canonical type")
}

fn assert_identity_argument(call: &HIRCallExpression, expected_type: lace_sema::CheckedTypeTerm) {
    let [call_argument] = call.arguments() else {
        panic!("the one argument should retain its conversion witness");
    };
    let HIRExpression::Coercion(argument) = call_argument.value() else {
        panic!("the one argument should retain its conversion witness");
    };
    let TypeConvertibilityWitness::Identity(identity) = argument.witness() else {
        panic!("inference must be followed by ordinary ground identity checking");
    };

    assert_eq!(identity.type_term(), expected_type);
}

fn assert_concrete_type_argument(
    arguments: &[CompileTimeNormalForm],
    expected_type: lace_sema::TypeID,
) {
    let [CompileTimeNormalForm::Concrete(value)] = arguments else {
        panic!("the inferred argument should be one concrete type value");
    };

    assert_eq!(value.as_type_value(), Some(expected_type));
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
