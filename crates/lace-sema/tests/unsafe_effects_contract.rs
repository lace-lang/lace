//! Public semantic contracts for unsafe callable effects and call authorization.
//!
//! Unsafety is part of callable meaning, not a property inferred from a body or
//! discarded after parsing. Definitions, requirements, and structural function
//! types therefore retain one canonical [`CallableEffects`] value through
//! lookup, specialization, protocol comparison, and type interning. A checked
//! call separately records whether source supplied the exact `unsafe` marker
//! that authorized it; authorization is use-site evidence and never changes the
//! selected callee's signature.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::format_diagnostic_display;
use lace_sema::{
    check_module, CallableEffects, CallableSignature, CheckedProgram, CheckedTypeTerm, DeclRef,
    HIRCallAuthorization, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, NameLookup, SemanticError, SemanticFact, SemanticQuery,
    TypeConvertibilityWitness,
};
use lace_source::Span;

#[test]
fn source_functions_retain_effects_in_signatures_and_hir() {
    let checked = check(
        "func ordinary() {}\n\
         unsafe func privileged() {}\n",
    );

    let ordinary = unique_declaration_named(&checked, "ordinary");
    let privileged = unique_declaration_named(&checked, "privileged");
    assert_eq!(
        callable_signature(&checked, ordinary).effects(),
        CallableEffects::SAFE
    );
    assert_eq!(
        callable_signature(&checked, privileged).effects(),
        CallableEffects::UNSAFE
    );
    assert_eq!(
        function_named(&checked, "ordinary").effects(),
        CallableEffects::SAFE
    );
    assert_eq!(
        function_named(&checked, "privileged").effects(),
        CallableEffects::UNSAFE
    );
}

#[test]
fn unsafe_is_part_of_structural_function_type_identity_and_display() {
    let checked = check(
        "alias SafeCallback = Func (Int32) -> Unit\n\
         alias UnsafeCallback = Func (Int32) unsafe -> Unit\n\
         alias RepeatedUnsafe = Func (Int32) unsafe -> Unit\n",
    );
    let safe = alias_type(&checked, "SafeCallback");
    let unsafe_callback = alias_type(&checked, "UnsafeCallback");

    assert_ne!(safe, unsafe_callback);
    assert_eq!(unsafe_callback, alias_type(&checked, "RepeatedUnsafe"));
    assert_eq!(
        function_type_data(&checked, safe).effects(),
        CallableEffects::SAFE
    );
    assert_eq!(
        function_type_data(&checked, unsafe_callback).effects(),
        CallableEffects::UNSAFE
    );
    let expected = "Func (Int32) unsafe -> Unit";
    assert_eq!(
        format!("{}", checked.types().display(unsafe_callback)),
        expected
    );
    assert_eq!(
        format_diagnostic_display(&checked.types().display(unsafe_callback)),
        expected
    );
}

#[test]
fn effects_distinguish_otherwise_identical_overloads() {
    let checked = check(
        "func operate(value: Int32) -> Int32 { return value }\n\
         unsafe func operate(value: Int32) -> Int32 { return value }\n",
    );
    let NameLookup::Overloaded(overloads) = checked
        .declarations()
        .lookup(checked.module_scope(), "operate")
    else {
        panic!("safe and unsafe declarations should form an overload set");
    };
    let mut effects = overloads
        .candidates()
        .iter()
        .map(|candidate| callable_signature(&checked, candidate.declaration()).effects())
        .collect::<Vec<_>>();
    effects.sort_by_key(|effects| *effects == CallableEffects::UNSAFE);

    assert_eq!(effects, [CallableEffects::SAFE, CallableEffects::UNSAFE]);
}

#[test]
fn generic_alpha_equivalence_compares_outer_and_nested_effects() {
    let duplicate = check_error(
        "unsafe func transform<T: Type>(callback: Func (T) unsafe -> T) {}\n\
         unsafe func transform<U: Type>(callback: Func (U) unsafe -> U) {}\n",
    );
    assert_eq!(
        diagnostic_messages(&duplicate),
        ["duplicate declaration `transform`"]
    );

    let distinguished = check(
        "func transform<T: Type>(callback: Func (T) -> T) {}\n\
         unsafe func transform<U: Type>(callback: Func (U) -> U) {}\n\
         func transform<V: Type>(callback: Func (V) unsafe -> V) {}\n",
    );
    let NameLookup::Overloaded(overloads) = distinguished
        .declarations()
        .lookup(distinguished.module_scope(), "transform")
    else {
        panic!("outer and nested effect differences should distinguish generic overloads");
    };

    assert_eq!(overloads.candidates().len(), 3);
}

#[test]
fn generic_specialization_preserves_callable_effects() {
    let checked = check(
        "unsafe func identity<T: Type>(value: T) -> T { return value }\n\
         func use(value: Int32) -> Int32 { return unsafe identity<Int32>(value) }\n",
    );
    let call = returned_call(function_named(&checked, "use"));
    let signature = callable_signature(&checked, call.callee());

    assert_eq!(signature.effects(), CallableEffects::UNSAFE);
    assert_eq!(
        signature.parameters()[0].checked_type(),
        checked.types().int32()
    );
    assert_eq!(signature.return_type(), checked.types().int32());
}

#[test]
fn protocol_specialization_compares_and_preserves_nested_effects() {
    let checked = check(
        "interface Resource<Input: Type> {\n\
             unsafe func release(this, callback: Func (Input) unsafe -> Input) -> Unit\n\
         }\n\
         implement Resource<Int32> for Int32 {\n\
             unsafe func release(this, callback: Func (Int32) unsafe -> Int32) -> Unit {}\n\
         }\n",
    );
    let resource = unique_declaration_named(&checked, "Resource");
    let implementation = only_implementation_declaration(&checked, resource);
    let implementation_record = checked
        .semantic_database()
        .record(SemanticQuery::ImplementationSignature(implementation))
        .expect("checking should preserve the implementation signature");
    let SemanticFact::ImplementationSignature(implementation) = implementation_record.fact() else {
        panic!("the implementation query should retain an implementation signature");
    };
    let proposition = implementation
        .proposition()
        .expect("the implementation should retain its protocol proposition");
    let signature_record = checked
        .semantic_database()
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("checking should preserve the specialized protocol signature");
    let SemanticFact::SpecializedProtocolSignature(protocol) = signature_record.fact() else {
        panic!("the protocol query should retain a specialized signature");
    };
    let [requirement] = protocol.requirements() else {
        panic!("Resource should retain one callable requirement");
    };

    assert_eq!(
        requirement.contract().signature().effects(),
        CallableEffects::UNSAFE
    );
    let callback = requirement.contract().signature().parameters()[1].checked_type();
    let callback = function_type_data(&checked, callback);
    assert_eq!(callback.effects(), CallableEffects::UNSAFE);
    assert_eq!(
        callback.parameters()[0].checked_type(),
        checked.types().int32()
    );
    assert_eq!(callback.result_type(), checked.types().int32());
}

#[test]
fn protocol_matching_rejects_an_effect_mismatch() {
    let error = check_error(
        "interface Resource { unsafe func release(this) -> Unit }\n\
         implement Resource for Int32 { func release(this) -> Unit {} }\n",
    );
    assert_eq!(
        diagnostic_messages(&error),
        ["requirement `release` has no exact match"]
    );
}

#[test]
fn hir_calls_distinguish_unmarked_and_explicit_unsafe_authorization() {
    let text = "func ordinary() -> Int32 { return 0 }\n\
                unsafe func privileged() -> Int32 { return 0 }\n\
                func safe_use() -> Int32 { return ordinary() }\n\
                func marked_use() -> Int32 { return unsafe privileged() }\n";
    let checked = check(text);
    let ordinary = returned_call(function_named(&checked, "safe_use"));
    let privileged = returned_call(function_named(&checked, "marked_use"));

    assert_eq!(ordinary.authorization(), HIRCallAuthorization::Unmarked);
    let HIRCallAuthorization::ExplicitUnsafe { marker_span } = privileged.authorization() else {
        panic!("the privileged call should retain its explicit authorization marker");
    };
    assert_span_matches(marker_span, text, "unsafe", 1);
}

fn callable_signature(program: &CheckedProgram, declaration: DeclRef) -> &CallableSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("checking should preserve the callable signature");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("the callable query should retain a callable signature");
    };
    signature
}

fn alias_type(program: &CheckedProgram, name: &str) -> CheckedTypeTerm {
    let declaration = unique_declaration_named(program, name);
    let record = program
        .semantic_database()
        .record(SemanticQuery::AliasValue(declaration))
        .expect("checking should preserve the alias value");
    let SemanticFact::AliasValue(value) = record.fact() else {
        panic!("the alias query should retain a compile-time value");
    };
    program
        .types()
        .project_type_term(*value)
        .expect("the alias should denote a checked type")
}

fn function_type_data(
    program: &CheckedProgram,
    checked_type: CheckedTypeTerm,
) -> lace_sema::FunctionTypeData {
    program
        .types()
        .function_type_data(checked_type)
        .expect("the checked type should retain function-type data")
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };
    candidate.declaration()
}

fn only_implementation_declaration(program: &CheckedProgram, context: DeclRef) -> DeclRef {
    let [binding_id] = program.declarations().implementation_bindings() else {
        panic!("the fixture should contain exactly one implementation");
    };
    let binding = program
        .declarations()
        .binding(*binding_id)
        .expect("the implementation inventory should retain its binding");
    program
        .declarations()
        .select_content_under_substitutions(binding.outermost_content(), context.substitutions())
        .expect("the implementation should retain its source environment")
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

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the test function should contain one return statement");
    };
    let HIRExpression::Coercion(coercion) = statement.expression() else {
        panic!("the checked return should retain conversion evidence");
    };
    let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
        panic!("the focused return should use identity conversion");
    };
    let HIRExpression::Call(call) = coercion.operand() else {
        panic!("the return operand should be one checked call");
    };
    call
}

fn assert_span_matches(span: Span, text: &str, spelling: &str, ordinal: usize) {
    let start = text
        .match_indices(spelling)
        .nth(ordinal)
        .map(|(start, _)| start)
        .unwrap_or_else(|| panic!("fixture should contain occurrence {ordinal} of `{spelling}`"));
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}

fn diagnostic_messages(error: &SemanticError) -> Vec<&str> {
    error
        .diagnostics()
        .iter()
        .map(lace_diagnostics::Diagnostic::message)
        .collect()
}

fn check(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the unsafe-effects contract fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid unsafe-effects fixture should fail")
}
