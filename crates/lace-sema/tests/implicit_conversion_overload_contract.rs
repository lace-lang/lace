//! Public contracts for implicit conversions during overload selection.
//!
//! The embedded prelude contributes the standard `Int32`-to-`Int` edge. Calls
//! may use that edge while preparing argument and expected-result evidence, but
//! each overload candidate owns its tentative conformance work until one
//! candidate wins. Checked HIR then retains the exact conversion witness and
//! selected requirement implementation; rejected and ambiguous candidates
//! publish neither constraints nor conformance witnesses.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm,
    ConformanceWitnessID, DeclOrigin, HIRCallExpression, HIRCoercionExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRStatement, ModuleSyntaxInput, PreludeSyntaxInput, SemanticError,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn a_user_conversion_makes_one_argument_overload_applicable_and_remains_exact_in_hir() {
    let checked = check(
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Type) -> Int32 { return 0 }\n\
         func caller(value: Int32) -> Int32 { return choose(value) }\n",
    )
    .expect("the standard conversion should make the Int overload uniquely applicable");
    let caller = unique_function_named(&checked, "caller");
    let return_coercion = returned_coercion(caller);
    assert_identity_conversion(return_coercion, checked.types().int32());
    let call = coercion_operand_as_call(return_coercion);
    let selected =
        overloaded_function_with_parameter_type(&checked, "choose", checked.types().int());
    let [call_argument] = call.arguments() else {
        panic!("the selected call should apply one conversion to its argument");
    };
    let HIRExpression::Coercion(argument) = call_argument.value() else {
        panic!("the selected call should apply one conversion to its argument");
    };

    assert_eq!(call.callee(), selected.declaration());
    assert_eq!(call.checked_type(), checked.types().int32());
    assert_exact_standard_conversion(
        &checked,
        argument,
        checked.types().int32(),
        checked.types().int(),
    );
    assert_eq!(
        checked.protocols().witness_count(),
        1,
        "only the selected argument conversion should publish a witness"
    );
}

#[test]
fn a_single_call_candidate_preserves_ambiguous_argument_conversion_evidence() {
    let error = check(
        "implement ImplicitlyConvertibleTo<Int> for Int32 {\n\
             func convert_implicitly(this) -> Int { return 0 }\n\
         }\n\
         func consume(value: Int) -> Int { return value }\n\
         func caller(value: Int32) -> Int { return consume(value) }\n",
    )
    .expect_err("the call argument has two direct conversion providers");

    assert_ambiguous_standard_conversion_diagnostic(&error, "value".len());
}

#[test]
fn argument_identity_beats_user_conversion_in_both_orders_without_committing_the_loser() {
    for declarations in [
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int) -> Int32 { return 0 }\n",
        "func choose(value: Int) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(value) }}\n"
        ))
        .expect("identity should dominate a user-defined argument conversion");
        let caller = unique_function_named(&checked, "caller");
        let return_coercion = returned_coercion(caller);
        assert_identity_conversion(return_coercion, checked.types().int32());
        let call = coercion_operand_as_call(return_coercion);
        let selected =
            overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32());
        let [call_argument] = call.arguments() else {
            panic!("the selected call should retain its identity argument evidence");
        };
        let HIRExpression::Coercion(argument) = call_argument.value() else {
            panic!("the selected call should retain its identity argument evidence");
        };

        assert_eq!(call.callee(), selected.declaration());
        assert_identity_conversion(argument, checked.types().int32());
        assert_eq!(
            checked.protocols().witness_count(),
            0,
            "the rejected conversion candidate must not commit its prepared witness"
        );
    }
}

#[test]
fn argument_identity_outweighs_a_better_expected_result_conversion_in_both_orders() {
    for declarations in [
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Int) -> Int { return value }\n",
        "func choose(value: Int) -> Int { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int {{ return choose(value) }}\n"
        ))
        .expect("argument identity should select Int32 before result adaptation is ranked");
        let caller = unique_function_named(&checked, "caller");
        let result_conversion = returned_coercion(caller);
        let call = coercion_operand_as_call(result_conversion);
        let selected =
            overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32());

        assert_eq!(call.callee(), selected.declaration());
        assert_exact_standard_conversion(
            &checked,
            result_conversion,
            checked.types().int32(),
            checked.types().int(),
        );
    }
}

#[test]
fn argument_first_selection_is_not_specific_to_integer_types() {
    let checked = check(
        "implement ImplicitlyConvertibleTo<Unit> for Bool {\n\
             func convert_implicitly(this) -> Unit { return () }\n\
         }\n\
         func choose(value: Bool) -> Bool { return value }\n\
         func choose(value: Unit) -> Unit { return value }\n\
         func caller(value: Bool) -> Unit { return choose(value) }\n",
    )
    .expect("the exact Bool argument should win before the Unit result identity");
    let caller = unique_function_named(&checked, "caller");
    let result_conversion = returned_coercion(caller);
    let call = coercion_operand_as_call(result_conversion);
    let selected =
        overloaded_function_with_parameter_type(&checked, "choose", checked.types().bool_type());

    assert_eq!(call.callee(), selected.declaration());
    assert_eq!(call.checked_type(), checked.types().bool_type());
    assert!(matches!(
        result_conversion.witness(),
        TypeConvertibilityWitness::UserDefined(_)
    ));
    assert_eq!(result_conversion.checked_type(), checked.types().unit());
}

#[test]
fn opposing_identity_and_user_conversion_advantages_are_ambiguous_in_both_orders() {
    for declarations in [
        "func choose(left: Int32, right: Int) -> Int32 { return left }\n\
         func choose(left: Int, right: Int32) -> Int32 { return right }\n",
        "func choose(left: Int, right: Int32) -> Int32 { return right }\n\
         func choose(left: Int32, right: Int) -> Int32 { return left }\n",
    ] {
        let error = check(&format!(
            "{declarations}func caller(left: Int32, right: Int32) -> Int32 {{\n\
                 return choose(left, right)\n\
             }}\n"
        ))
        .expect_err("each candidate is better at one argument and worse at the other");
        let [diagnostic] = error.diagnostics() else {
            panic!("the Pareto tie should produce one focused call-site diagnostic");
        };

        assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
        assert_eq!(
            diagnostic.primary().message(),
            "more than one declaration accepts these arguments"
        );
        let [ordering_note, first_candidate, second_candidate] = diagnostic.notes() else {
            panic!("ambiguity should explain both candidates' conversion vectors");
        };
        assert_eq!(
            ordering_note.message(),
            "no candidate is better on every available conversion criterion"
        );
        let evidence = [first_candidate.message(), second_candidate.message()];
        assert!(evidence.iter().any(|message| {
            message.ends_with(
                "argument 1 uses identity; argument 2 uses user-defined conversion; result uses identity",
            )
        }));
        assert!(evidence.iter().any(|message| {
            message.ends_with(
                "argument 1 uses user-defined conversion; argument 2 uses identity; result uses identity",
            )
        }));
    }
}

#[test]
fn a_user_conversion_can_make_one_overload_result_applicable_and_remains_exact_in_hir() {
    let checked = check(
        "func type_value<T: Type>() -> Type { return T }\n\
         func choose() -> Int32 { return 0 }\n\
         func choose() -> Type { return type_value<Int>() }\n\
         func caller() -> Int { return choose() }\n",
    )
    .expect("only the Int32 result should convert to the expected Int result");
    let caller = unique_function_named(&checked, "caller");
    let result_conversion = returned_coercion(caller);
    let call = coercion_operand_as_call(result_conversion);
    let selected =
        overloaded_function_with_return_type(&checked, "choose", checked.types().int32());

    assert_eq!(call.callee(), selected.declaration());
    assert_eq!(call.checked_type(), checked.types().int32());
    assert_exact_standard_conversion(
        &checked,
        result_conversion,
        checked.types().int32(),
        checked.types().int(),
    );
    assert_eq!(
        checked.protocols().witness_count(),
        1,
        "the selected result conversion should publish exactly one witness"
    );
}

#[test]
fn a_single_call_candidate_preserves_ambiguous_result_conversion_evidence() {
    let error = check(
        "implement ImplicitlyConvertibleTo<Int> for Int32 {\n\
             func convert_implicitly(this) -> Int { return 0 }\n\
         }\n\
         func produce() -> Int32 { return 0 }\n\
         func caller() -> Int { return produce() }\n",
    )
    .expect_err("the call result has two direct conversion providers");

    assert_ambiguous_standard_conversion_diagnostic(&error, "produce()".len());
}

#[test]
fn expected_result_identity_beats_user_conversion_in_both_orders_without_committing_the_loser() {
    for declarations in [
        "func choose() -> Int { return 0 }\n\
         func choose() -> Int32 { return 0 }\n",
        "func choose() -> Int32 { return 0 }\n\
         func choose() -> Int { return 0 }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller() -> Int {{ return choose() }}\n"
        ))
        .expect("an identity result should dominate a user-defined result conversion");
        let caller = unique_function_named(&checked, "caller");
        let result_coercion = returned_coercion(caller);
        assert_identity_conversion(result_coercion, checked.types().int());
        let call = coercion_operand_as_call(result_coercion);
        let selected =
            overloaded_function_with_return_type(&checked, "choose", checked.types().int());

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(call.checked_type(), checked.types().int());
        assert_eq!(
            checked.protocols().witness_count(),
            0,
            "the rejected result-conversion candidate must leave no witness behind"
        );
    }
}

#[test]
fn expected_result_evidence_precedes_the_integer_literal_default() {
    // The literal argument materializes equally well as `Int32` or as `Int`, so
    // these overloads tie on argument evidence. The two later ranking stages
    // then favor different overloads. An expected `Int` result favors
    // `choose(value: Int32)`, whose result needs no conversion, over
    // `choose(value: Int)`, whose `Int32` result needs the standard edge. The
    // integer-literal default favors `choose(value: Int)`. So `expected_int`
    // shows which stage runs first, and `context_free` shows the default
    // deciding when no result is expected.
    for declarations in [
        "func choose(value: Int32) -> Int { return 1 }\n\
         func choose(value: Int) -> Int32 { return 2 }\n",
        "func choose(value: Int) -> Int32 { return 2 }\n\
         func choose(value: Int32) -> Int { return 1 }\n",
    ] {
        let checked = check(&format!(
            "{declarations}\
             func expected_int() -> Int {{ return choose(7) }}\n\
             func context_free() -> Int {{\n\
                 let selected = choose(7)\n\
                 return selected\n\
             }}\n"
        ))
        .expect("each call should select one overload in either declaration order");
        let int32_parameter =
            overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32());
        let int_parameter =
            overloaded_function_with_parameter_type(&checked, "choose", checked.types().int());

        // A default-first ranking would select `choose(value: Int)` here and
        // widen its `Int32` result through the standard edge.
        let expected_int = unique_function_named(&checked, "expected_int");
        let result_coercion = returned_coercion(expected_int);
        let call = coercion_operand_as_call(result_coercion);
        assert_eq!(
            call.callee(),
            int32_parameter.declaration(),
            "the expected Int result must decide before the integer-literal default",
        );
        assert_identity_conversion(result_coercion, checked.types().int());

        // Either overload's result can initialize the unannotated binding and
        // then reach the `Int` return, so a wrong winner would still type-check
        // and fail only on its callee.
        let context_free = unique_function_named(&checked, "context_free");
        assert_eq!(
            bound_call(context_free).callee(),
            int_parameter.declaration(),
            "with no expected result, the integer-literal default must decide",
        );
    }
}

fn assert_exact_standard_conversion(
    checked: &CheckedProgram,
    coercion: &HIRCoercionExpression,
    source_type: CheckedTypeTerm,
    destination_type: CheckedTypeTerm,
) -> ConformanceWitnessID {
    assert_eq!(coercion.witness().source_type(), source_type);
    assert_eq!(coercion.witness().destination_type(), destination_type);
    assert_eq!(coercion.checked_type(), destination_type);
    let TypeConvertibilityWitness::UserDefined(user_defined) = coercion.witness() else {
        panic!("the standard edge must remain language-defined conformance evidence");
    };
    let witness_id = user_defined.conformance_witness();
    let selected_requirement = user_defined.conversion_requirement();
    let witness = checked
        .protocols()
        .witness(witness_id)
        .expect("the HIR conversion should retain a program-owned conformance witness");
    let proposition = checked
        .protocols()
        .proposition(witness.proposition())
        .expect("the conversion witness should retain its exact proposition");
    let role = checked
        .prelude()
        .expect("the production-style fixture supplies the embedded prelude")
        .roles()
        .implicit_conversion();

    assert_eq!(proposition.constructor(), role.constructor());
    let [source_argument, destination_argument] = proposition.arguments() else {
        panic!("implicit convertibility should specialize [Source, Destination]");
    };
    assert_eq!(
        normal_type_value(source_argument),
        Some(source_type.type_id())
    );
    assert_eq!(
        normal_type_value(destination_argument),
        Some(destination_type.type_id())
    );
    assert_eq!(
        witness.requirement_implementations(),
        &[selected_requirement],
        "HIR should retain the exact requirement selection committed by its witness"
    );
    assert_eq!(
        selected_requirement.requirement().content(),
        role.conversion_requirement().content(),
        "the specialized requirement must descend from the compiler-known role identity"
    );
    let implementation = checked
        .declarations()
        .binding_for_reference(selected_requirement.implementation())
        .expect("the selected conversion implementation should remain indexed");
    assert!(
        matches!(implementation.origin(), DeclOrigin::Prelude(_)),
        "the standard edge must select the prelude implementation, not a matching spelling"
    );

    witness_id
}

fn normal_type_value(argument: &CompileTimeNormalForm) -> Option<lace_sema::TypeID> {
    let CompileTimeNormalForm::Concrete(value) = argument else {
        return None;
    };

    value.as_type_value()
}

fn assert_identity_conversion(coercion: &HIRCoercionExpression, expected_type: CheckedTypeTerm) {
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("the selected expression should retain identity evidence");
    };
    assert_eq!(identity.type_term(), expected_type);
    assert_eq!(coercion.checked_type(), expected_type);
}

fn assert_ambiguous_standard_conversion_diagnostic(
    error: &SemanticError,
    expected_primary_len: usize,
) {
    let [diagnostic] = error.diagnostics() else {
        panic!("one ambiguous conversion should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "implicit conversion from `Int32` to `Int` is ambiguous"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "more than one visible conformance proves `Int32: ImplicitlyConvertibleTo<Int>`"
    );
    assert_eq!(diagnostic.primary().span().len(), expected_primary_len);
    let providers = diagnostic.secondary_labels();
    assert_eq!(providers.len(), 2);
    assert!(providers.iter().all(|provider| {
        provider.message() == "this conformance supplies the same direct conversion"
    }));
    let use_source = diagnostic.primary().span().source_id();
    assert_eq!(
        providers
            .iter()
            .filter(|provider| provider.span().source_id() == use_source)
            .count(),
        1,
        "one provider should be user source and the other embedded prelude source"
    );
}

fn returned_coercion(function: &HIRFunction) -> &HIRCoercionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    let HIRExpression::Coercion(coercion) = statement.expression() else {
        panic!("a contextual return should retain explicit coercion evidence");
    };

    coercion
}

fn coercion_operand_as_call(coercion: &HIRCoercionExpression) -> &HIRCallExpression {
    let HIRExpression::Call(call) = coercion.operand() else {
        panic!("the return coercion should wrap the selected call");
    };

    call
}

fn bound_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = function.body().statements()
    else {
        panic!("the fixture function should bind one value and then return it");
    };
    let HIRExpression::Call(call) = binding.initializer() else {
        panic!("an unannotated binding should hold the selected call directly");
    };

    call
}

fn unique_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let mut functions = ordinary_functions_named(checked, name).into_iter();
    let function = functions
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain `{name}`"));
    assert!(functions.next().is_none(), "`{name}` should be unique");
    function
}

fn overloaded_function_with_parameter_type<'program>(
    checked: &'program CheckedProgram,
    name: &str,
    parameter_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(checked, name)
        .into_iter()
        .find(|function| {
            matches!(function.parameters(), [parameter] if parameter.checked_type() == parameter_type)
        })
        .unwrap_or_else(|| {
            panic!("`{name}` should have an overload with the requested parameter type")
        })
}

fn overloaded_function_with_return_type<'program>(
    checked: &'program CheckedProgram,
    name: &str,
    return_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(checked, name)
        .into_iter()
        .find(|function| function.return_type() == return_type)
        .unwrap_or_else(|| {
            panic!("`{name}` should have an overload with the requested result type")
        })
}

fn ordinary_functions_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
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
        let user_source =
            sources.add_source("implicit-conversion-overload-contract.lace", user_text);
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
