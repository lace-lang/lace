//! Public contracts for overloaded calls with explicit generic arguments.
//!
//! The `<...>` clause is candidate-independent source evidence, but applying
//! its checked arguments to a declaration remains speculative until ordinary
//! call evidence selects one overload. Rejected and ambiguous candidates must
//! therefore leave neither substitution environments nor specialized semantic
//! facts behind, while the winner retains the same canonical specialization
//! identity as a direct generic call.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, CheckedProgram, HIRCallExpression,
    HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement,
    ModuleSyntaxInput, PreludeSyntaxInput, SemanticQuery, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn runtime_arguments_select_between_explicitly_specialized_candidates() {
    for declarations in [
        "func choose<T>(value: Int32) -> Int32 { return value }\n\
         func choose<T>(value: Int) -> Int32 { return 0 }\n",
        "func choose<T>(value: Int) -> Int32 { return 0 }\n\
         func choose<T>(value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose<Int32>(value) }}\n"
        ));
        let selected = generic_with_parameter_type(&checked, "choose", checked.types().int32());
        let call = returned_call(function_named(&checked, "caller"));

        assert_eq!(
            call.callee().content(),
            inner_function(selected).declaration_content()
        );
        assert_eq!(call.checked_type(), checked.types().int32());
    }
}

#[test]
fn expected_result_selects_between_otherwise_tied_specialized_candidates() {
    for declarations in [
        "func choose<T>(value: Int32) -> Int { return 0 }\n\
         func choose<T>(value: Int32) -> Int32 { return value }\n",
        "func choose<T>(value: Int32) -> Int32 { return value }\n\
         func choose<T>(value: Int32) -> Int { return 0 }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose<Int32>(value) }}\n"
        ));
        let selected = generic_with_return_type(&checked, "choose", checked.types().int32());
        let call = returned_call(function_named(&checked, "caller"));

        assert_eq!(
            call.callee().content(),
            inner_function(selected).declaration_content()
        );
        assert_eq!(call.checked_type(), checked.types().int32());
    }
}

#[test]
fn an_explicit_generic_clause_structurally_rejects_an_ordinary_function() {
    let checked = check(
        "func choose<T>(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Int32 { return choose<Int32>(value) }\n",
    );
    let generic = generics_named(&checked, "choose")[0];
    let call = returned_call(function_named(&checked, "caller"));

    assert_eq!(
        call.callee().content(),
        inner_function(generic).declaration_content()
    );
}

#[test]
fn generic_argument_types_filter_type_and_value_parameter_candidates() {
    let checked = check(
        "func choose<T: Type>() -> Int32 { return 0 }\n\
         func choose<N: Int32>() -> Int32 { return 0 }\n\
         func caller() -> Int32 { return choose<Int32>() }\n",
    );
    let candidates = generics_named(&checked, "choose");
    let call = returned_call(function_named(&checked, "caller"));

    assert_eq!(
        call.callee().content(),
        inner_function(candidates[0]).declaration_content()
    );
}

#[test]
fn generic_argument_arity_filters_candidates_before_runtime_call_checking() {
    let checked = check(
        "func choose<T>() -> Int32 { return 0 }\n\
         func choose<T, U>() -> Int32 { return 0 }\n\
         func caller() -> Int32 { return choose<Int32>() }\n",
    );
    let candidates = generics_named(&checked, "choose");
    let call = returned_call(function_named(&checked, "caller"));

    assert_eq!(
        call.callee().content(),
        inner_function(candidates[0]).declaration_content()
    );
}

#[test]
fn only_the_selected_candidate_interns_an_environment_and_specialized_fact() {
    let checked = check_with_standard_prelude(
        "func choose<N: Int32>(value: Int32) -> Int32 { return value }\n\
         func choose<N: Int32>(value: Int) -> Int32 { return 0 }\n\
         func from_sum(value: Int32) -> Int32 { return choose<3 + 1>(value) }\n\
         func from_literal(value: Int32) -> Int32 { return choose<4>(value) }\n",
    )
    .expect("the standard addition declaration should elaborate the explicit argument");
    let from_sum = returned_call(function_named(&checked, "from_sum"));
    let from_literal = returned_call(function_named(&checked, "from_literal"));
    let selected_query = SemanticQuery::CallableSignature(from_sum.callee());

    assert_eq!(from_sum.callee(), from_literal.callee());
    assert_eq!(
        checked.declarations().substitution_environment_count(),
        3,
        "only the empty frame, prelude conversion specialization, and selected call should exist",
    );
    assert!(checked.semantic_database().record(selected_query).is_some());
}

#[test]
fn disagreeing_generic_telescope_types_supply_no_context_to_source_arguments() {
    let error = check_with_standard_prelude(
        "func choose<N: Int32>(value: Int32) -> Int32 { return value }\n\
         func choose<N: Int>(value: Int) -> Int32 { return 0 }\n\
         func invalid(value: Int32) -> Int32 { return choose<3 + 1>(value) }\n",
    )
    .expect_err("candidate-specific generic types must not steer shared source checking");
    let [diagnostic] = error.diagnostics() else {
        panic!("the runtime-only generic argument should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "no overload of `choose` accepts these arguments"
    );
    assert_eq!(
        diagnostic.primary().span().len(),
        "choose<3 + 1>(value)".len()
    );
    assert!(
        diagnostic
            .secondary_labels()
            .iter()
            .any(|label| label.message() == "generic argument 1 requires runtime evaluation"),
        "candidate failure evidence should retain the shared generic-argument category failure",
    );
}

#[test]
fn ambiguous_explicit_generic_calls_do_not_use_declaration_order() {
    for declarations in [
        "func choose<T>(value: Int32) -> Int { return 0 }\n\
         func choose<T>(value: Int32) -> Int32 { return value }\n",
        "func choose<T>(value: Int32) -> Int32 { return value }\n\
         func choose<T>(value: Int32) -> Int { return 0 }\n",
    ] {
        let module = parse_module(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{\n\
                 let _ = choose<Int32>(value)\n\
                 return value\n\
             }}\n"
        ));
        let error = check_module(module.kernel_input(), module.module())
            .expect_err("equally applicable explicit generic candidates should remain ambiguous");
        let [diagnostic] = error.diagnostics() else {
            panic!("an ambiguous explicit application should produce one call-site diagnostic");
        };

        assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
        assert_eq!(diagnostic.secondary_labels().len(), 2);
        assert!(diagnostic
            .notes()
            .iter()
            .any(|note| note.message().contains("argument 1 uses identity")));
    }
}

#[test]
fn no_match_diagnostics_retain_candidate_specific_generic_argument_spans() {
    let text = "func choose<T: Type>() -> Int32 { return 0 }\n\
                func choose<T: Type, U: Type>() -> Int32 { return 0 }\n\
                func caller() -> Int32 { return choose<4>() }\n";
    let module = parse_module(text);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("no generic telescope should accept the explicit argument clause");
    let [diagnostic] = error.diagnostics() else {
        panic!("candidate-specific specialization failures should aggregate once");
    };
    let argument_start = text.rfind('4').expect("the fixture contains its argument");

    assert_eq!(
        diagnostic.message(),
        "no overload of `choose` accepts these arguments"
    );
    assert!(diagnostic.secondary_labels().iter().any(|label| {
        label.span().start().offset() == argument_start
            && label.span().len() == 1
            && label.message() == "generic argument 1 has the wrong type"
    }));
    assert!(diagnostic.secondary_labels().iter().any(|label| label
        .message()
        .contains("expects 2 arguments but received 1")));
}

#[test]
fn a_poisoned_generic_argument_does_not_add_an_overload_diagnostic() {
    let module = parse_module(
        "alias Broken = Missing\n\
         func choose<T: Type>() -> Int32 { return 0 }\n\
         func choose<T: Type, U: Type>() -> Int32 { return 0 }\n\
         func caller() -> Int32 { return choose<Broken>() }\n",
    );
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the alias has no meaningful compile-time value");
    let [diagnostic] = error.diagnostics() else {
        panic!("poisoned specialization should retain only its originating diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "unknown name `Missing` in alias value"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this name is not bound in the alias scope"
    );
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the explicit generic overload fixture should check")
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
        "explicit-generic-overload-contract.lace",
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

fn generics_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRGenericDeclaration> {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn generic_with_parameter_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    parameter_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRGenericDeclaration {
    generics_named(program, name)
        .into_iter()
        .find(|generic| {
            matches!(
                inner_function(generic).parameters(),
                [parameter] if parameter.checked_type() == parameter_type
            )
        })
        .unwrap_or_else(|| panic!("`{name}` should have a generic overload with that parameter"))
}

fn generic_with_return_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    return_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRGenericDeclaration {
    generics_named(program, name)
        .into_iter()
        .find(|generic| inner_function(generic).return_type() == return_type)
        .unwrap_or_else(|| panic!("`{name}` should have a generic overload with that result"))
}

fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic wrapper should contain function content");
    };
    function
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::Coercion(coercion) = statement.expression() else {
        panic!("the return context should retain its conversion witness");
    };
    let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
        panic!("the returned call should satisfy its expected type by identity");
    };
    let HIRExpression::Call(call) = coercion.operand() else {
        panic!("the return coercion should wrap the selected call");
    };
    call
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
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
