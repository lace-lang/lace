//! Public source contracts for explicit generic application.
//!
//! Generic arguments use the ordinary expression grammar, but semantic
//! checking must cross an explicit compile-time boundary before it specializes
//! a declaration. These tests protect that source-to-semantics path: operator
//! syntax becomes a designated compile-time operation, specialization records
//! canonical arguments on its declaration reference, and rejected source never
//! masquerades as a successful checked application.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, CheckedProgram, CompileTimeIntrinsic,
    CompileTimeNormalForm, CompileTimeTerm, HIRCallExpression, HIRDeclaration, HIRExpression,
    HIRFunction, HIRGenericDeclaration, HIRStatement, ModuleSyntaxInput, NeutralCompileTimeTerm,
    PreludeSyntaxInput, TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn ordinary_source_addition_and_its_literal_result_share_one_specialization() {
    let checked = check(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func from_sum() -> Int32 { return value<3 + 1>() }\n\
         func from_literal() -> Int32 { return value<4>() }\n",
    );
    let value = generic_named(&checked, "value");
    let from_sum = returned_call(function_named(&checked, "from_sum"));
    let from_literal = returned_call(function_named(&checked, "from_literal"));

    assert_eq!(from_sum.callee(), from_literal.callee());
    assert_eq!(
        from_sum.callee().content(),
        inner_function(value).declaration_content()
    );

    let frame = checked
        .declarations()
        .substitution_environment(from_sum.callee().substitutions())
        .expect("the specialized call should retain its canonical argument frame");
    assert_eq!(frame.parent(), Some(value.declaration().substitutions()));
    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
}

#[test]
fn compile_time_integer_arguments_share_the_normative_spelling_decoder() {
    for (spelling, expected) in [("1_000", 1_000), ("0x7F_FF", 32_767), ("0b1010_0101", 165)] {
        let checked = check(&format!(
            "func value<N: Int32>() -> Int32 {{ return N }}\n\
             func selected() -> Int32 {{ return value<{spelling}>() }}\n"
        ));
        let value = generic_named(&checked, "value");
        let selected = returned_call(function_named(&checked, "selected"));
        let frame = checked
            .declarations()
            .substitution_environment(selected.callee().substitutions())
            .expect("the selected call should retain its explicit argument frame");

        assert_eq!(frame.generic(), Some(value.declaration()));
        assert_eq!(
            frame.arguments(),
            &[CompileTimeNormalForm::Concrete(
                checked.types().int32_value(expected)
            )],
            "{spelling} should decode before compile-time normalization",
        );
    }
}

#[test]
fn symbolic_source_addition_records_the_designated_compile_time_intrinsic() {
    let checked = check(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func offset<M: Int32>() -> Int32 { return value<M + 1>() }\n",
    );
    let value = generic_named(&checked, "value");
    let offset = generic_named(&checked, "offset");
    let call = returned_call(inner_function(offset));
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the symbolic specialization should retain one argument frame");

    assert_eq!(frame.generic(), Some(value.declaration()));
    let [CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
        intrinsic,
        arguments,
    })] = frame.arguments()
    else {
        panic!("M + 1 should remain one symbolic compile-time intrinsic");
    };
    assert_eq!(*intrinsic, CompileTimeIntrinsic::IntegerAdd);
    assert_eq!(
        arguments.as_ref(),
        &[
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(
                offset.parameters()[0].declaration(),
            )),
            CompileTimeNormalForm::Concrete(checked.types().int32_value(1)),
        ]
    );
}

#[test]
fn one_source_application_carries_type_and_dependent_value_arguments_into_a_call() {
    let checked = check(
        "func choose<T: Type, V: T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return choose<Int32, 3 + 1>(5) }\n",
    );
    let choose = generic_named(&checked, "choose");
    let call = returned_call(function_named(&checked, "main"));
    let int32_type = checked.types().int32();
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the mixed application should retain both generic arguments");

    assert_eq!(
        call.callee().content(),
        inner_function(choose).declaration_content()
    );
    assert_eq!(call.checked_type(), int32_type);
    assert_eq!(frame.generic(), Some(choose.declaration()));
    assert_eq!(
        frame.arguments(),
        &[
            CompileTimeNormalForm::Concrete(type_value(int32_type)),
            CompileTimeNormalForm::Concrete(checked.types().int32_value(4)),
        ]
    );
    let [call_argument] = call.arguments() else {
        panic!("the runtime argument should remain a checked integer literal");
    };
    let HIRExpression::IntegerLiteral(argument) = call_argument.value() else {
        panic!("the runtime argument should remain a checked integer literal");
    };
    assert_eq!(argument.text(), "5");
    assert_eq!(argument.checked_type(), int32_type);
}

#[test]
fn explicit_generic_calls_retain_only_the_written_name_as_the_callee_span() {
    for declarations in [
        "func choose<T>(value: T) -> T { return value }\n",
        "func choose<T>(value: T) -> T { return value }\n\
         func choose<T>(value: Int) -> Int { return value }\n",
    ] {
        let text = format!(
            "{declarations}func main(value: Int32) -> Int32 {{\n\
                 return choose<Int32>(value)\n\
             }}\n"
        );
        let checked = check(&text);
        let call = returned_call(function_named(&checked, "main"));
        let call_name_start = text
            .rfind("choose<Int32>")
            .expect("the fixture should contain its explicit call");

        assert_eq!(call.callee_name(), "choose");
        assert_eq!(call.callee_span().start().offset(), call_name_start);
        assert_eq!(call.callee_span().len(), "choose".len());
    }
}

#[test]
fn rigid_type_argument_specializes_a_call_without_losing_parametric_types() {
    let checked = check(
        "func identity<T>(value: T) -> T { return value }\n\
         func relay<U>(value: U) -> U { return identity<U>(value) }\n",
    );
    let identity = generic_named(&checked, "identity");
    let relay = generic_named(&checked, "relay");
    let relay_function = inner_function(relay);
    let call = returned_call(relay_function);
    let u = &relay.parameters()[0];
    let u_type = u
        .type_term()
        .expect("a parameter declared as Type should denote one rigid type");
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("identity<U> should retain its rigid type argument");

    assert_eq!(
        call.callee().content(),
        inner_function(identity).declaration_content()
    );
    assert_eq!(call.checked_type(), u_type);
    assert_eq!(frame.generic(), Some(identity.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::RigidParameter(u.declaration())
        )]
    );

    let [argument] = call.arguments() else {
        panic!("relay should pass one checked runtime argument to identity<U>");
    };
    let HIRExpression::ParameterReference(argument) = identity_operand(
        argument.value(),
        "the checked runtime argument to identity<U>",
    ) else {
        panic!("relay should pass its checked runtime parameter to identity<U>");
    };
    assert_eq!(
        argument.declaration(),
        relay_function.parameters()[0].declaration()
    );
    assert_eq!(argument.checked_type(), u_type);
}

#[test]
fn a_selected_runtime_only_operator_is_rejected_at_the_generic_argument_boundary() {
    assert_one_diagnostic(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func main() -> Int32 { return value<3 * 1>() }\n",
        "generic argument 1 to `value` is not available at compile time",
        "this expression requires runtime evaluation",
        "3 * 1",
    );
}

#[test]
fn multi_operator_compile_time_sequence_preserves_the_precedence_boundary() {
    assert_one_diagnostic(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func main() -> Int32 { return value<1 + 2 * 3>() }\n",
        "compile-time infix sequences with more than one operator are not implemented yet",
        "this compile-time expression contains more than one operator application",
        "1 + 2 * 3",
    );
}

#[test]
fn overflowing_compile_time_addition_is_diagnosed_at_the_generic_argument() {
    assert_one_diagnostic(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func main() -> Int32 { return value<2147483647 + 1>() }\n",
        "compile-time evaluation of generic argument 1 to `value` overflowed `Int32`",
        "this addition is outside the range of `Int32`",
        "2147483647 + 1",
    );
}

#[test]
fn runtime_parameter_cannot_cross_the_generic_argument_boundary() {
    assert_one_diagnostic(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func main(n: Int32) -> Int32 { return value<n>() }\n",
        "generic argument 1 to `value` is not available at compile time",
        "runtime parameter `n` cannot be used as a generic argument",
        "n",
    );
}

#[test]
fn overloaded_generic_base_uses_explicit_argument_evidence() {
    let checked = check(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func value<T: Type>() -> Int32 { return 0 }\n\
         func main() -> Int32 { return value<4>() }\n",
    );
    let value = generic_named(&checked, "value");
    let call = returned_call(function_named(&checked, "main"));
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected overload should retain its explicit argument frame");

    assert_eq!(
        call.callee().content(),
        inner_function(value).declaration_content()
    );
    assert_eq!(frame.generic(), Some(value.declaration()));
    assert_eq!(
        frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
}

#[test]
fn duplicate_parameters_suppress_explicit_generic_base_ambiguity() {
    let module = parse_module(
        "func caller(choose: Int32, choose: Int32) -> Int32 {\n\
             return choose<Int32>()\n\
         }\n",
    );
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the duplicate parameter binding should own the source error");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid generic base must not add a use-site diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate internal parameter name `choose`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this internal name is repeated"
    );
}

#[test]
fn wrong_generic_argument_count_is_diagnosed_at_the_argument_clause() {
    assert_one_diagnostic(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func main() -> Int32 { return value<>() }\n",
        "generic `value` expects 1 argument, but 0 were provided",
        "generic application has the wrong number of arguments",
        "<>",
    );
}

#[test]
fn wrong_generic_argument_type_names_the_parameter_contract() {
    assert_one_diagnostic(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func main() -> Int32 { return value<Int32>() }\n",
        "generic argument 1 to `value` has type `Type`, but `N` expects `Int32`",
        "this argument does not satisfy `N: Int32`",
        "Int32",
    );
}

fn assert_one_diagnostic(
    text: &str,
    expected_message: &str,
    expected_primary_message: &str,
    primary_source: &str,
) {
    let error =
        check_with_standard_prelude(text).expect_err("the source should be rejected semantically");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid application should produce exactly one diagnostic");
    };
    let primary_start = text
        .rfind(primary_source)
        .unwrap_or_else(|| panic!("fixture should contain `{primary_source}`"));

    assert_eq!(diagnostic.message(), expected_message);
    assert_eq!(diagnostic.primary().message(), expected_primary_message);
    assert_eq!(diagnostic.primary().span().start().offset(), primary_start);
    assert_eq!(diagnostic.primary().span().len(), primary_source.len());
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

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the test function should contain one return statement");
    };
    let HIRExpression::Call(call) = identity_operand(
        statement.expression(),
        "the already-checked call in return context",
    ) else {
        panic!("the test function should return one checked call");
    };
    call
}

fn identity_operand<'expression>(
    expression: &'expression HIRExpression,
    context: &str,
) -> &'expression HIRExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("{context} should retain its selected coercion evidence");
    };
    let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
        panic!("{context} should satisfy its expected type by identity");
    };

    coercion.operand()
}

fn type_value(checked_type: lace_sema::CheckedTypeTerm) -> lace_sema::ConcreteValue {
    let CompileTimeTerm::Concrete(value) = checked_type.as_compile_time_term() else {
        panic!("a builtin type should embed as one concrete type value");
    };
    value
}

fn check(text: &str) -> CheckedProgram {
    check_with_standard_prelude(text)
        .expect("the standard-prelude source specialization should check")
}

fn check_with_standard_prelude(text: &str) -> Result<CheckedProgram, lace_sema::SemanticError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_named_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    );
    let module = parse_named_module(
        &mut sources,
        "source-generic-application-contract.lace",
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

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}

fn parse_named_module(sources: &mut SourceManager, source_name: &str, text: &str) -> ModuleSyntax {
    let source_id = sources.add_source(source_name, text);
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
