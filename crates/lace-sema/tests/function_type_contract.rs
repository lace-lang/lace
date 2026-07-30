//! Public semantic contracts for function types.
//!
//! A function type is a canonical program-owned type whose parameter slots
//! retain optional external labels, canonical passing modes, and checked types,
//! followed by one checked result type. Its identity is structural,
//! label-exact, and mode-exact, but contains no source spans or internal
//! binding names. These tests follow that identity through compile-time aliases,
//! annotations, generic specialization, protocol matching, and diagnostic
//! display.
//!
//! Function-type identity does not imply that the prototype can materialize or
//! invoke function values. The final contracts keep runtime value use and
//! indirect calls at explicit semantic capability boundaries.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::format_diagnostic_display;
use lace_sema::{
    check_module, CallableSignature, CheckedProgram, CheckedTypeTerm, CompileTimeNormalForm,
    ConformanceTemplate, DeclRef, GenericSignature, HIRCallExpression, HIRDeclaration,
    HIRExpression, HIRFunction, HIRStatement, ImplementationSignature, NameLookup,
    ParameterPassingMode, ProtocolConstructorID, ProtocolPropositionID, ProtocolSignature,
    SemanticError, SemanticFact, SemanticQuery, SpecializedProtocolSignature,
    TypeConvertibilityWitness, TypeStoreError,
};
use lace_source::Span;

// ## Structural Identity
//
// Canonical interning compares every caller-visible component. Repeating the
// same structure at another source occurrence produces the same type, while a
// label insertion, label replacement, parameter reordering, or result change
// produces a distinct type.
//

#[test]
fn function_type_identity_is_structural_and_label_exact() {
    let checked = check(
        "alias Original = Func (Int32, to: Bool) -> Unit\n\
         alias Repeated = Func (Int32, to: Bool) -> Unit\n\
         alias InoutFirst = Func (inout Int32, to: Bool) -> Unit\n\
         alias AddedLabel = Func (from: Int32, to: Bool) -> Unit\n\
         alias ReplacedLabel = Func (Int32, into: Bool) -> Unit\n\
         alias Reordered = Func (to: Bool, Int32) -> Unit\n\
         alias DifferentResult = Func (Int32, to: Bool) -> Bool\n",
    );
    let original = alias_type(&checked, "Original");
    let repeated = alias_type(&checked, "Repeated");

    assert_eq!(original, repeated);
    for distinct_name in [
        "AddedLabel",
        "InoutFirst",
        "ReplacedLabel",
        "Reordered",
        "DifferentResult",
    ] {
        assert_ne!(
            original,
            alias_type(&checked, distinct_name),
            "{distinct_name} changes a component of function-type identity",
        );
    }

    let data = function_type_data(&checked, original);
    let [first, second] = data.parameters() else {
        panic!("Original should retain two canonical parameter slots");
    };
    assert_eq!(first.external_label(), None);
    assert_eq!(first.passing_mode(), ParameterPassingMode::Value);
    assert_eq!(first.checked_type(), checked.types().int32());
    assert_eq!(second.external_label(), Some("to"));
    assert_eq!(second.passing_mode(), ParameterPassingMode::Value);
    assert_eq!(second.checked_type(), checked.types().bool_type());
    assert_eq!(data.result_type(), checked.types().unit());

    let inout = function_type_data(&checked, alias_type(&checked, "InoutFirst"));
    assert_eq!(
        inout.parameters()[0].passing_mode(),
        ParameterPassingMode::Inout,
    );
    assert_eq!(
        format!(
            "{}",
            checked.types().display(alias_type(&checked, "InoutFirst"))
        ),
        "Func (inout Int32, to: Bool) -> Unit",
    );
}

#[test]
fn label_distinguished_function_types_create_distinct_overloads() {
    let checked = check(
        "func accept(callback: Func (Int32) -> Unit) {}\n\
         func accept(callback: Func (in: Int32) -> Unit) {}\n",
    );
    let overloads = overloaded_declarations_named(&checked, "accept");
    let mut callback_labels = overloads
        .iter()
        .map(|declaration| {
            let callback_type =
                callable_signature(&checked, *declaration).parameters()[0].checked_type();
            function_type_data(&checked, callback_type).parameters()[0]
                .external_label()
                .map(str::to_owned)
        })
        .collect::<Vec<_>>();
    callback_labels.sort_unstable();

    assert_eq!(callback_labels, [None, Some("in".to_owned())]);
}

#[test]
fn identifier_shaped_labels_survive_semantic_checking() {
    let checked =
        check("alias Classifier = Func (in: Int32, true: Bool, not: Bool, Bool) -> Unit\n");
    let classifier = alias_type(&checked, "Classifier");
    let data = function_type_data(&checked, classifier);
    let labels = data
        .parameters()
        .iter()
        .map(lace_sema::CallableParameterSignature::external_label)
        .collect::<Vec<_>>();
    let parameter_types = data
        .parameters()
        .iter()
        .map(lace_sema::CallableParameterSignature::checked_type)
        .collect::<Vec<_>>();

    assert_eq!(labels, [Some("in"), Some("true"), Some("not"), None]);
    assert_eq!(
        parameter_types,
        [
            checked.types().int32(),
            checked.types().bool_type(),
            checked.types().bool_type(),
            checked.types().bool_type(),
        ]
    );
    assert_eq!(data.result_type(), checked.types().unit());
}

#[test]
fn duplicate_function_type_labels_identify_both_source_occurrences() {
    let text = "alias Invalid = Func (to: Int32, to: Bool) -> Unit\n";
    let error = check_error(text);
    let [diagnostic] = error.diagnostics() else {
        panic!("one duplicate label should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "duplicate function-type parameter label `to`"
    );
    assert_span_matches(diagnostic.primary().span(), text, "to", 1);
    let [first_label] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first label");
    };
    assert_eq!(first_label.message(), "first declared here");
    assert_span_matches(first_label.span(), text, "to", 0);
}

// ## Type Positions and Display
//
// Function-type expressions produce ordinary compile-time type values. The
// same canonical identity therefore flows through aliases and source type
// annotations, and the type store renders nested structure recursively without
// depending on the source spelling that first interned it.
//

#[test]
fn parameter_and_result_annotations_accept_function_types() {
    let checked = check(
        "alias Callback = Func (in: Int32) -> Unit\n\
         func consume(callback: Func (in: Int32) -> Unit) {}\n\
         interface Factory {\n\
             func make(this) -> Func (in: Int32) -> Unit\n\
         }\n",
    );
    let callback = alias_type(&checked, "Callback");
    let consume = unique_declaration_named(&checked, "consume");

    assert_eq!(
        callable_signature(&checked, consume).parameters()[0].checked_type(),
        callback
    );
    assert_eq!(
        checked
            .types()
            .most_specific_type_of(callback)
            .expect("an owned function type should have a classifier"),
        checked.types().type_classifier()
    );

    let factory = unique_declaration_named(&checked, "Factory");
    let constructor = checked
        .protocols()
        .constructor_for_declaration(factory)
        .expect("Factory should retain a protocol constructor");
    let protocol = protocol_signature(&checked, constructor);
    let [requirement] = protocol.requirements() else {
        panic!("Factory should retain its make requirement");
    };
    assert_eq!(requirement.contract().signature().return_type(), callback);
}

#[test]
fn nested_function_types_have_recursive_deterministic_display() {
    let checked = check("alias Mapper = Func (Func () -> Int32) -> Func (in: Int32) -> Unit\n");
    let mapper = alias_type(&checked, "Mapper");
    let expected = "Func (Func () -> Int32) -> Func (in: Int32) -> Unit";

    assert_eq!(format!("{}", checked.types().display(mapper)), expected);
    assert_eq!(
        format_diagnostic_display(&checked.types().display(mapper)),
        expected
    );
    assert_eq!(format!("{}", checked.types().display(mapper)), expected);

    let outer = function_type_data(&checked, mapper);
    let [input] = outer.parameters() else {
        panic!("Mapper should retain one function input");
    };
    let input = function_type_data(&checked, input.checked_type());
    assert!(input.parameters().is_empty());
    assert_eq!(input.result_type(), checked.types().int32());
    let result = function_type_data(&checked, outer.result_type());
    assert_eq!(result.parameters()[0].external_label(), Some("in"));
    assert_eq!(result.result_type(), checked.types().unit());
}

// ## Generic Structure and Specialization
//
// A function type may contain rigid types in its parameter and result slots.
// Parametric checking preserves those exact binders; specialization recursively
// substitutes them so exact protocol matching sees the concrete callable type
// promised by the conformance member.
//

#[test]
fn generic_function_type_children_retain_rigid_identity() {
    let checked = check("func transform<T: Type>(callback: Func (using: T) -> T) {}\n");
    let transform = unique_declaration_named(&checked, "transform");
    let generic = generic_signature(&checked, transform);
    let rigid_t = generic.parameters()[0]
        .type_term()
        .expect("T should denote one rigid type");
    let callable = callable_signature(&checked, generic.inner_declaration());
    let callback = callable.parameters()[0].checked_type();
    let callback = function_type_data(&checked, callback);
    let [input] = callback.parameters() else {
        panic!("the callback should retain one generic input");
    };

    assert_eq!(input.external_label(), Some("using"));
    assert_eq!(input.checked_type(), rigid_t);
    assert_eq!(callback.result_type(), rigid_t);
    assert_eq!(
        format!(
            "{}",
            checked
                .types()
                .display(callable.parameters()[0].checked_type())
        ),
        "Func (using: T) -> T"
    );
}

#[test]
fn generic_function_type_identity_is_alpha_equivalent_and_label_exact() {
    let duplicate = check_error(
        "func apply<T: Type>(callback: Func (T) -> T) {}\n\
         func apply<U: Type>(callback: Func (U) -> U) {}\n",
    );
    assert_eq!(
        diagnostic_messages(&duplicate),
        ["duplicate declaration `apply`"]
    );

    let distinguished = check(
        "func apply<T: Type>(callback: Func (in: T) -> T) {}\n\
         func apply<U: Type>(callback: Func (to: U) -> U) {}\n",
    );
    assert_eq!(
        overloaded_declarations_named(&distinguished, "apply").len(),
        2
    );
}

#[test]
fn nested_function_types_preserve_telescope_visibility_rules() {
    let error = check_error("func invalid<T: Func (T) -> Unit>() {}\n");

    assert_eq!(
        diagnostic_messages(&error),
        ["generic parameter `T` cannot use itself in its declared type"]
    );
}

#[test]
fn protocol_specialization_recursively_substitutes_function_type_children() {
    let checked = check(
        "interface Handler<Input: Type> {\n\
             func install(this, using callback: Func (Input) -> Input)\n\
         }\n\
         implement Handler<Int32> for Int {\n\
             func install(receiver: Int, using callback: Func (Int32) -> Int32) {}\n\
         }\n",
    );
    let interface = unique_declaration_named(&checked, "Handler");
    let implementation = only_implementation_declaration(&checked, interface);
    let header = implementation_signature(&checked, implementation);
    let proposition = header
        .proposition()
        .expect("the conformance header should form a proposition");
    let specialized = specialized_protocol_signature(&checked, proposition);
    let [requirement] = specialized.requirements() else {
        panic!("Handler<Int32> should retain one specialized requirement");
    };
    let specialized_callback = requirement.contract().signature().parameters()[1].checked_type();
    let specialized_callback_data = function_type_data(&checked, specialized_callback);

    assert_eq!(
        specialized_callback_data.parameters()[0].checked_type(),
        checked.types().int32()
    );
    assert_eq!(
        specialized_callback_data.result_type(),
        checked.types().int32()
    );

    let template = conformance_template(&checked, implementation);
    let [mapping] = template.requirement_implementations() else {
        panic!("the recursively specialized member should satisfy the requirement");
    };
    let implementation_callback =
        callable_signature(&checked, mapping.implementation()).parameters()[1].checked_type();
    assert_eq!(implementation_callback, specialized_callback);
}

#[test]
fn function_types_are_accepted_as_compile_time_generic_arguments() {
    let checked = check(
        "alias Callback = Func () -> Unit\n\
         func select<T: Type>() -> Int32 { return 0 }\n\
         func main() -> Int32 { return select<Func () -> Unit>() }\n",
    );
    let expected = alias_type(&checked, "Callback");
    let call = returned_call(function_named(&checked, "main"));
    let frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected generic call should retain its argument frame");
    let [CompileTimeNormalForm::Concrete(argument)] = frame.arguments() else {
        panic!("the closed function type should normalize to one concrete type value");
    };

    assert_eq!(argument.as_type_value(), Some(expected.type_id()));
}

// ## Program Ownership
//
// Structurally equal function types in independent semantic revisions receive
// independent handles. A type store must reject the complete foreign handle
// rather than resolving the same interned address against local data.
//

#[test]
fn function_type_handles_belong_to_one_checked_program() {
    let first = check("alias Callback = Func (Int32) -> Unit\n");
    let second = check("alias Callback = Func (Int32) -> Unit\n");
    let first_callback = alias_type(&first, "Callback");
    let second_callback = alias_type(&second, "Callback");

    assert_ne!(first_callback.type_id(), second_callback.type_id());
    assert!(first.types().function_type_data(first_callback).is_some());
    assert!(first.types().function_type_data(second_callback).is_none());
    let lace_sema::TypeData::Function(second_function_type) = second
        .types()
        .data(second_callback.type_id())
        .expect("the second callback should have canonical type data")
    else {
        panic!("the second callback should denote a function type");
    };
    assert!(first.types().function_type(second_function_type).is_none());
    let error = first
        .types()
        .most_specific_type_of(second_callback)
        .expect_err("a foreign function type must fail ownership validation");
    let TypeStoreError::ForeignTypeID(error) = error else {
        panic!("the foreign outer type should retain its identity error");
    };
    assert_eq!(error.type_id(), second_callback.type_id());
    assert_eq!(
        format!("{}", first.types().display(second_callback)),
        "<foreign-type>"
    );
}

// ## Runtime Capability Boundaries
//
// Semantic type identity permits declarations to describe function-valued
// slots, but it does not fabricate an executable representation. Reading a
// function value or invoking one indirectly therefore receives a focused
// source diagnostic at the operation that requires the absent capability.
//

#[test]
fn function_parameter_value_use_receives_a_capability_diagnostic() {
    let error = check_error("func discard(callback: Func () -> Unit) { callback; }\n");

    assert_eq!(
        diagnostic_messages(&error),
        ["function values are not implemented yet"]
    );
}

#[test]
fn direct_function_reference_receives_a_capability_diagnostic() {
    let error = check_error(
        "func callback() {}\n\
         func inspect() { callback; }\n",
    );

    assert_eq!(
        diagnostic_messages(&error),
        ["function values are not implemented yet"]
    );
}

#[test]
fn overloaded_function_reference_receives_a_capability_diagnostic() {
    let error = check_error(
        "func callback(value: Int32) -> Int32 { return value }\n\
         func callback(value: Bool) -> Bool { return value }\n\
         func inspect() { callback; }\n",
    );

    assert_eq!(
        diagnostic_messages(&error),
        ["function values are not implemented yet"]
    );
}

#[test]
fn indirect_function_calls_receive_a_capability_diagnostic() {
    let error = check_error("func invoke(callback: Func () -> Unit) { callback() }\n");

    assert_eq!(
        diagnostic_messages(&error),
        ["indirect calls through function values are not implemented yet"]
    );
}

#[test]
fn generic_function_values_receive_the_indirect_call_capability_diagnostic() {
    let error = check_error("func invoke<F: Func () -> Unit>() { F() }\n");

    assert_eq!(
        diagnostic_messages(&error),
        ["indirect calls through function values are not implemented yet"]
    );
}

#[test]
fn labels_do_not_hide_the_indirect_call_capability_diagnostic() {
    let error =
        check_error("func invoke(callback: Func (in: Int32) -> Unit) { callback(in: 1) }\n");

    assert_eq!(
        diagnostic_messages(&error),
        ["indirect calls through function values are not implemented yet"]
    );
}

#[test]
fn function_typed_local_storage_receives_a_capability_diagnostic() {
    let error = check_error("func keep() { let callback: Func () -> Unit = () }\n");

    assert_eq!(
        diagnostic_messages(&error),
        ["binding storage for function values is not implemented yet"]
    );
}

#[test]
fn adjacent_func_parentheses_remain_an_ordinary_direct_call() {
    let checked = check(
        "func Func(value: Int32) -> Int32 { return value }\n\
         func main() -> Int32 { return Func(7) }\n",
    );
    let declaration = unique_declaration_named(&checked, "Func");
    let call = returned_call(function_named(&checked, "main"));

    assert_eq!(call.callee(), declaration);
    assert_eq!(call.callee_name(), "Func");
}

/// Returns the canonical function-type data for one owned semantic type.
///
fn function_type_data(
    program: &CheckedProgram,
    checked_type: CheckedTypeTerm,
) -> lace_sema::FunctionTypeData {
    program
        .types()
        .function_type_data(checked_type)
        .expect("the checked type should have canonical function-type data")
}

/// Returns the checked type value produced by one transparent alias.
///
fn alias_type(program: &CheckedProgram, name: &str) -> CheckedTypeTerm {
    let declaration = unique_declaration_named(program, name);
    let record = program
        .semantic_database()
        .record(SemanticQuery::AliasValue(declaration))
        .expect("checking should preserve the alias-value query");
    let SemanticFact::AliasValue(value) = record.fact() else {
        panic!("an alias-value query should preserve its compile-time term");
    };

    program
        .types()
        .project_type_term(*value)
        .expect("the alias should denote one checked type")
}

/// Returns the canonical callable signature memoized for one declaration.
///
fn callable_signature(program: &CheckedProgram, declaration: DeclRef) -> &CallableSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::CallableSignature(declaration))
        .expect("checking should preserve the callable-signature query");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("a callable-signature query should preserve its matching fact");
    };

    signature
}

/// Returns the generic signature memoized for one outer declaration.
///
fn generic_signature(program: &CheckedProgram, declaration: DeclRef) -> &GenericSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::GenericSignature(declaration))
        .expect("checking should preserve the generic-signature query");
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        panic!("a generic-signature query should preserve its matching fact");
    };

    signature
}

/// Returns the checked protocol signature for one constructor.
///
fn protocol_signature(
    program: &CheckedProgram,
    constructor: ProtocolConstructorID,
) -> &ProtocolSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::ProtocolSignature(constructor))
        .expect("checking should preserve the protocol-signature query");
    let SemanticFact::ProtocolSignature(signature) = record.fact() else {
        panic!("a protocol-signature query should preserve its matching fact");
    };

    signature
}

/// Returns every exact declaration in one overload set.
///
fn overloaded_declarations_named(program: &CheckedProgram, name: &str) -> Vec<DeclRef> {
    let NameLookup::Overloaded(overloads) =
        program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to an overload set");
    };

    overloads
        .candidates()
        .iter()
        .map(|candidate| candidate.declaration())
        .collect()
}

/// Returns one exact module declaration by source name.
///
fn unique_declaration_named(program: &CheckedProgram, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("`{name}` should resolve to one declaration");
    };

    candidate.declaration()
}

/// Returns the only indexed implementation under one interface environment.
///
fn only_implementation_declaration(program: &CheckedProgram, context: DeclRef) -> DeclRef {
    let [binding_id] = program.declarations().implementation_bindings() else {
        panic!("the fixture should contain exactly one implementation");
    };
    let binding = program
        .declarations()
        .binding(*binding_id)
        .expect("the implementation inventory should contain a valid binding");

    program
        .declarations()
        .select_content_under_substitutions(binding.outermost_content(), context.substitutions())
        .expect("the implementation should use the source substitution environment")
}

/// Returns the checked header for one implementation declaration.
///
fn implementation_signature(
    program: &CheckedProgram,
    implementation: DeclRef,
) -> &ImplementationSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::ImplementationSignature(implementation))
        .expect("checking should preserve the implementation-signature query");
    let SemanticFact::ImplementationSignature(signature) = record.fact() else {
        panic!("an implementation-signature query should preserve its matching fact");
    };

    signature
}

/// Returns the specialized protocol signature for one proposition.
///
fn specialized_protocol_signature(
    program: &CheckedProgram,
    proposition: ProtocolPropositionID,
) -> &SpecializedProtocolSignature {
    let record = program
        .semantic_database()
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("checking should preserve the specialized-protocol query");
    let SemanticFact::SpecializedProtocolSignature(signature) = record.fact() else {
        panic!("a specialized-protocol query should preserve its matching fact");
    };

    signature
}

/// Returns the completed requirement map for one conformance implementation.
///
fn conformance_template(program: &CheckedProgram, implementation: DeclRef) -> &ConformanceTemplate {
    let record = program
        .semantic_database()
        .record(SemanticQuery::ConformanceTemplate(implementation))
        .expect("checking should preserve the conformance-template query");
    let SemanticFact::ConformanceTemplate(Some(template)) = record.fact() else {
        panic!("the valid implementation should produce one conformance template");
    };

    template
}

/// Returns one ordinary HIR function by source name.
///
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

/// Returns the direct call produced by one focused return statement.
///
fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the function should contain exactly one return statement");
    };
    let HIRExpression::Call(call) = identity_operand(statement.expression()) else {
        panic!("the return statement should contain one checked direct call");
    };

    call
}

/// Removes the explicit identity-coercion evidence around one checked value.
///
fn identity_operand(expression: &HIRExpression) -> &HIRExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("the checked return value should retain coercion evidence");
    };
    let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
        panic!("the return value should satisfy its result type by identity");
    };

    coercion.operand()
}

/// Returns semantic diagnostic messages in publication order.
///
fn diagnostic_messages(error: &SemanticError) -> Vec<&str> {
    error
        .diagnostics()
        .iter()
        .map(lace_diagnostics::Diagnostic::message)
        .collect()
}

/// Proves that one span covers the selected spelling occurrence exactly.
///
fn assert_span_matches(span: Span, text: &str, spelling: &str, ordinal: usize) {
    let start = text
        .match_indices(spelling)
        .nth(ordinal)
        .map(|(start, _)| start)
        .unwrap_or_else(|| panic!("fixture should contain occurrence {ordinal} of `{spelling}`"));

    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}

/// Checks one focused module and requires semantic success.
///
fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the function-type contract fixture should check")
}

/// Checks one focused module and requires a source diagnostic.
///
fn check_error(text: &str) -> SemanticError {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid function-type fixture should fail")
}

/// Parses one ordinary module chunk for semantic contract testing.
///
fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
