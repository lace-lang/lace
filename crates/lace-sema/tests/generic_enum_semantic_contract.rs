//! Black-box contracts for generic nominal enum templates and applications.
//!
//! One source declaration owns the enum, case, and payload-slot inventories.
//! Its generic telescope is checked once under rigid parameters. Every explicit
//! closed application then selects one canonical declaration environment and
//! derives a substituted payload view without manufacturing application-local
//! case identities or rechecking source syntax.
//!
//! Matching carries the exact applied scrutinee type into its sealed decision,
//! substitutes payload bindings from that application, and computes coverage
//! from application-specific inhabitation. Generic LIR publication,
//! representation planning, and Core `Result` remain later checkpoints.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_diagnostics::Diagnostic;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, DeclContentKind, DeclarationVisibility,
    HIRDeclaration, HIREnumCaseConstructionExpression, HIREnumCasePayloadPattern, HIRExpression,
    HIRFunction, HIRMatchPattern, HIRStatement, NameLookup, SemanticError, SemanticFact,
    SemanticQuery, SyntaxID, TypeConvertibilityWitness, TypeData,
};

#[test]
fn one_rigid_template_owns_the_complete_case_and_payload_inventory() {
    let checked = check(
        "enum Result<Value, Error: Type> {\n\
             case Success(Value)\n\
             case Failure(error: Error)\n\
         }\n",
    );
    let (generic, enumeration) = generic_enum_named(&checked, "Result");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))
        .expect("the generic enum should publish its rigid telescope");
    let SemanticFact::GenericSignature(generic_signature) = record.fact() else {
        panic!("Result's outer declaration should retain a generic signature");
    };
    let signature = checked
        .enum_signature(enumeration)
        .expect("Result should publish one rigid source signature");
    let TypeData::Enum(template_type) = checked
        .types()
        .data(signature.checked_type().type_id())
        .expect("the template result should have checked type data")
    else {
        panic!("Result's template result should be a nominal enum application");
    };
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Result should retain one complete source definition");
    let [success, failure] = definition.cases() else {
        panic!("Result should retain its two source cases");
    };
    let [success_signature, failure_signature] = signature.cases() else {
        panic!("Result should retain two checked case signatures");
    };

    assert_eq!(generic_signature.parameters().len(), 2);
    assert_eq!(
        generic_signature.inner_declaration().content(),
        signature.declaration().content(),
    );
    assert_ne!(
        generic_signature.inner_declaration().substitutions(),
        signature.declaration().substitutions(),
        "the template signature selects the rigid application frame",
    );
    assert_eq!(template_type.enum_id(), enumeration);
    assert_eq!(template_type.declaration(), signature.declaration());
    assert_eq!(success_signature.case(), success.id());
    assert_eq!(failure_signature.case(), failure.id());
    assert_eq!(
        success_signature.payload()[0].checked_type(),
        generic_signature.parameters()[0]
            .type_term()
            .expect("Value should be type-valued"),
    );
    assert_eq!(
        failure_signature.payload()[0].checked_type(),
        generic_signature.parameters()[1]
            .type_term()
            .expect("Error should be type-valued"),
    );
}

#[test]
fn enum_telescopes_preserve_prefix_visibility_and_independent_failures() {
    let checked = check(
        "enum Ordered<Kind: Type, Value: Kind> {\n\
             case Marker\n\
         }\n",
    );
    let (generic, _) = generic_enum_named(&checked, "Ordered");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::GenericSignature(generic))
        .expect("the ordered enum telescope should be checked");
    let SemanticFact::GenericSignature(signature) = record.fact() else {
        panic!("Ordered should retain one generic signature");
    };
    assert_eq!(
        signature.parameters()[1].declared_type(),
        signature.parameters()[0]
            .type_term()
            .expect("the first parameter is type-valued"),
    );

    for (source, message) in [
        (
            "enum Broken<Value: Missing> { case Value(Value) }\n",
            "unknown type `Missing`",
        ),
        (
            "enum Forward<Value: Later, Later: Type> { case Marker }\n",
            "generic parameter `Value` cannot refer to later parameter `Later` in its declared type",
        ),
    ] {
        assert_eq!(only_diagnostic(&check_error(source)).message(), message);
    }
}

#[test]
fn explicit_applications_are_canonical_and_reuse_source_case_slot_identities() {
    let checked = check(
        "enum Result<Value, Error> {\n\
             case Success(Value)\n\
             case Failure(error: Error)\n\
         }\n\
         func first() -> Result<Int32, Bool> {\n\
             return Result<Int32, Bool>.Success(1)\n\
         }\n\
         func repeated() -> Result<Int32, Bool> {\n\
             return Result<Int32, Bool>.Failure(error: false)\n\
         }\n\
         func swapped() -> Result<Bool, Int32> {\n\
             return Result<Bool, Int32>.Success(true)\n\
         }\n",
    );
    let (_, enumeration) = generic_enum_named(&checked, "Result");
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Result should retain its source definition");
    let first = returned_construction(function_named(&checked, "first"));
    let repeated = returned_construction(function_named(&checked, "repeated"));
    let swapped = returned_construction(function_named(&checked, "swapped"));
    let TypeData::Enum(first_type) = checked
        .types()
        .data(first.checked_type().type_id())
        .expect("the first application should have enum type data")
    else {
        panic!("the first construction should have an applied enum type");
    };
    let TypeData::Enum(repeated_type) = checked
        .types()
        .data(repeated.checked_type().type_id())
        .expect("the repeated application should have enum type data")
    else {
        panic!("the repeated construction should have an applied enum type");
    };
    let TypeData::Enum(swapped_type) = checked
        .types()
        .data(swapped.checked_type().type_id())
        .expect("the swapped application should have enum type data")
    else {
        panic!("the swapped construction should have an applied enum type");
    };

    assert_eq!(first.checked_type(), repeated.checked_type());
    assert_ne!(first.checked_type(), swapped.checked_type());
    assert_eq!(first_type.enum_id(), enumeration);
    assert_eq!(repeated_type.enum_id(), enumeration);
    assert_eq!(swapped_type.enum_id(), enumeration);
    assert_eq!(first_type.declaration(), repeated_type.declaration());
    assert_ne!(first_type.declaration(), swapped_type.declaration());
    let first_environment = checked
        .declarations()
        .substitution_environment(first_type.declaration().substitutions())
        .expect("the first application should retain its exact canonical environment");
    let first_arguments = first_environment.arguments();
    let [CompileTimeNormalForm::Concrete(first_value_argument), CompileTimeNormalForm::Concrete(first_error_argument)] =
        first_arguments
    else {
        panic!("Result<Int32, Bool> should retain its two concrete type arguments");
    };
    assert_eq!(
        first_value_argument.as_type_value(),
        Some(checked.types().int32().type_id()),
    );
    assert_eq!(
        first_error_argument.as_type_value(),
        Some(checked.types().bool_type().type_id()),
    );
    assert_eq!(first.case(), definition.cases()[0].id());
    assert_eq!(repeated.case(), definition.cases()[1].id());
    assert_eq!(swapped.case(), definition.cases()[0].id());
    assert_eq!(
        first.initializers()[0].slot(),
        swapped.initializers()[0].slot(),
        "applications reuse the exact source payload slot",
    );
    assert_eq!(
        first.initializers()[0].value().checked_type(),
        checked.types().int32(),
    );
    assert_eq!(
        repeated.initializers()[0].value().checked_type(),
        checked.types().bool_type(),
    );
    assert_eq!(
        swapped.initializers()[0].value().checked_type(),
        checked.types().bool_type(),
    );
    assert_eq!(
        checked.types().display(first.checked_type()).to_string(),
        "Result<Int32, Bool>",
    );
    assert_eq!(
        checked.types().display(swapped.checked_type()).to_string(),
        "Result<Bool, Int32>",
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited(first.case()),
        None,
        "source case identity alone cannot select an applied inhabitation fact",
    );
    assert!(
        !checked.type_is_statically_uninhabited(first.checked_type()),
        "Result<Int32, Bool> has two concretely inhabited alternatives",
    );
}

#[test]
fn generic_callable_specialization_materializes_applied_enum_results() {
    let checked = check(
        "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func wrap<Value>(value: Value) -> Result<Value, Bool> {\n\
             return Result<Value, Bool>.Success(value)\n\
         }\n\
         func use() -> Result<Int32, Bool> { return wrap<Int32>(7) }\n",
    );
    let use_function = function_named(&checked, "use");

    assert_eq!(
        checked
            .types()
            .display(use_function.return_type())
            .to_string(),
        "Result<Int32, Bool>",
    );
    assert_eq!(
        use_function.return_type(),
        strip_identity_coercions(returned_expression(use_function)).checked_type(),
        "the selected callable result and the explicit annotation share one application",
    );
}

#[test]
fn generic_callable_specialization_substitutes_compound_nominal_arguments() {
    let checked = check(
        "enum Expand<Value> { case Next(Expand<(Value, Unit)>) }\n\
         func advance<Value>(value: Expand<(Value, Unit)>) -> Expand<Value> {\n\
             return Expand<Value>.Next(value)\n\
         }\n\
         func use(value: Expand<(Int32, Unit)>) -> Expand<Int32> {\n\
             return advance<Int32>(value)\n\
         }\n",
    );
    let use_function = function_named(&checked, "use");

    assert_eq!(
        strip_identity_coercions(returned_expression(use_function)).checked_type(),
        use_function.return_type(),
        "callable selection substitutes through compound nominal arguments before publication",
    );
}

#[test]
fn nested_payload_types_are_substituted_from_the_selected_application() {
    let checked = check(
        "struct Box<Value> { let value: Value }\n\
         enum Optional<Value> { case Some(Value); case None }\n\
         enum Nested<Value, Error> {\n\
             case Value(Box<Value>)\n\
             case Error((Error, Value))\n\
             case Optional(Optional<Value>)\n\
         }\n\
         func value(box: Box<Int32>) -> Nested<Int32, Bool> {\n\
             return Nested<Int32, Bool>.Value(box)\n\
         }\n\
         func error() -> Nested<Int32, Bool> {\n\
             return Nested<Int32, Bool>.Error((false, 4))\n\
         }\n\
         func optional() -> Nested<Int32, Bool> {\n\
             return Nested<Int32, Bool>.Optional(Optional<Int32>.Some(4))\n\
         }\n",
    );
    let value = returned_construction(function_named(&checked, "value"));
    let error = returned_construction(function_named(&checked, "error"));
    let optional = returned_construction(function_named(&checked, "optional"));

    assert_eq!(
        checked
            .types()
            .display(value.initializers()[0].value().checked_type())
            .to_string(),
        "Box<Int32>",
    );
    assert_eq!(
        checked
            .types()
            .display(error.initializers()[0].value().checked_type())
            .to_string(),
        "Tuple<Bool, Int32>",
    );
    assert_eq!(
        checked
            .types()
            .display(optional.initializers()[0].value().checked_type())
            .to_string(),
        "Optional<Int32>",
    );
}

#[test]
fn recursive_payload_applications_substitute_compound_generic_arguments() {
    let checked = check(
        "enum Expand<Value> { case Next(Expand<(Value, Unit)>) }\n\
         func make(value: Expand<(Int32, Unit)>) -> Expand<Int32> {\n\
             return Expand<Int32>.Next(value)\n\
         }\n",
    );
    let make = returned_construction(function_named(&checked, "make"));

    assert_eq!(
        make.initializers()[0].value().checked_type(),
        function_named(&checked, "make").parameters()[0].checked_type(),
        "recursive applications substitute through a tuple-valued generic argument",
    );
    assert_eq!(
        checked
            .types()
            .display(make.initializers()[0].value().checked_type())
            .to_string(),
        "Expand<Tuple<Int32, Unit>>",
    );
}

#[test]
fn a_recursive_payload_reuses_the_rigid_template_under_its_own_application() {
    let checked = check(
        "enum List<Value> { case Cons(Value, List<Value>); case Nil }\n\
         func singleton() -> List<Int32> {\n\
             return List<Int32>.Cons(1, List<Int32>.Nil())\n\
         }\n",
    );
    let singleton = returned_construction(function_named(&checked, "singleton"));

    assert_eq!(
        checked
            .types()
            .display(singleton.initializers()[1].value().checked_type())
            .to_string(),
        "List<Int32>",
    );
    assert_eq!(
        singleton.initializers()[1].value().checked_type(),
        singleton.checked_type(),
        "the recursive payload application shares its owning result type",
    );
}

#[test]
fn applied_matches_retain_the_exact_scrutinee_and_substituted_binding_types() {
    let checked = check(
        "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func inspect(result: Result<Int32, Bool>) -> Int32 {\n\
             return match result {\n\
             case .Success(let value): value\n\
             case .Failure(let error): 0\n\
             }\n\
         }\n",
    );
    let function = function_named(&checked, "inspect");
    let matched = returned_match_expression(function);
    let expected_scrutinee_type = function.parameters()[0].checked_type();
    let binding_types_and_ordinals = matched
        .arms()
        .iter()
        .map(|arm| {
            let HIRMatchPattern::EnumCase { payload, .. } = arm.pattern() else {
                panic!("each Result arm should retain one exact case pattern");
            };
            let [HIREnumCasePayloadPattern::Binding(binding)] = payload.as_ref() else {
                panic!("each Result arm should retain one payload binding");
            };
            (
                binding.binding().stored_type(),
                binding.binding().id().ordinal(),
            )
        })
        .collect::<Vec<_>>();

    assert_eq!(matched.scrutinee().checked_type(), expected_scrutinee_type);
    assert_eq!(matched.decision().scrutinee_type(), expected_scrutinee_type);
    assert_eq!(
        binding_types_and_ordinals,
        [
            (checked.types().int32(), 0),
            (checked.types().bool_type(), 1),
        ],
        "applied payload types change while function-local identity order stays source-stable",
    );
}

#[test]
fn application_specific_coverage_omits_only_proven_impossible_cases() {
    let checked = check(
        "enum Impossible {}\n\
         enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func unwrap(result: Result<Int32, Impossible>) -> Int32 {\n\
             match result { case .Success(let value): return value }\n\
         }\n\
         func inspect(result: Result<Int32, Bool>) -> Int32 {\n\
             match result {\n\
             case .Success(let value): return value\n\
             case .Failure(_): return 0\n\
             }\n\
         }\n",
    );
    let unwrap_function = function_named(&checked, "unwrap");
    let matched = match_statement(unwrap_function);
    let complete_match = match_statement(function_named(&checked, "inspect"));
    let (_, enumeration) = generic_enum_named(&checked, "Result");
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Result should retain its source cases");
    let [success, failure] = definition.cases() else {
        panic!("Result should retain Success and Failure");
    };
    let result_type = unwrap_function.parameters()[0].checked_type();
    let complete_result_type = complete_match.scrutinee().checked_type();

    assert_eq!(matched.decision().scrutinee_type(), result_type);
    assert_eq!(matched.decision().exact_decisions().len(), 1);
    assert_eq!(matched.decision().exact_decisions()[0].case(), success.id());
    assert_eq!(matched.decision().fallback_arm(), None);
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(result_type, success.id()),
        Some(true),
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(result_type, failure.id()),
        Some(false),
    );
    assert_ne!(result_type, complete_result_type);
    assert_eq!(
        complete_match.decision().scrutinee_type(),
        complete_result_type,
    );
    assert_eq!(complete_match.decision().exact_decisions().len(), 2);
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(complete_result_type, failure.id()),
        Some(true),
        "a case result cached for one application must not leak through its source case identity",
    );
}

#[test]
fn a_fully_impossible_application_admits_a_contextual_empty_match() {
    let checked = check(
        "enum Impossible {}\n\
         enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func absurd(result: Result<Impossible, Impossible>) -> Int32 {\n\
             return match result {}\n\
         }\n",
    );
    let function = function_named(&checked, "absurd");
    let result_type = function.parameters()[0].checked_type();
    let matched = returned_match_expression(function);

    assert!(checked.type_is_statically_uninhabited(result_type));
    assert_eq!(matched.decision().scrutinee_type(), result_type);
    assert!(matched.arms().is_empty());
    assert!(matched.decision().exact_decisions().is_empty());
    assert_eq!(matched.decision().fallback_arm(), None);
    assert_eq!(matched.checked_type(), checked.types().int32());
    let flow = checked
        .expression_control_flow_summary(strip_identity_coercions(returned_expression(function)));
    assert!(!flow.has_normal_continuation());
    assert!(flow.transfers().is_empty());
    assert!(
        flow.has_untargeted_noncontinuation(),
        "the checked empty match must retain its semantic proof of noncontinuation",
    );
}

#[test]
fn rigid_generic_payloads_remain_possible_and_require_every_case() {
    let error = check_error(
        "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func invalid<Value, Error>(result: Result<Value, Error>) -> Unit {\n\
             match result { case .Success(_): return }\n\
         }\n",
    );

    assert_eq!(only_diagnostic(&error).message(), "non-exhaustive match");

    let checked = check(
        "enum Impossible {}\n\
         enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func valid<Value>(result: Result<Value, Impossible>) -> Unit {\n\
             match result { case .Success(_): return }\n\
         }\n",
    );
    let matched = match_statement(generic_function_named(&checked, "valid"));

    assert_eq!(
        matched.decision().exact_decisions().len(),
        1,
        "a rigid payload remains possible without masking another case's proven impossible payload",
    );
}

#[test]
fn an_exact_arm_for_an_impossible_applied_case_is_unreachable() {
    let error = check_error(
        "enum Impossible {}\n\
         enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func invalid(result: Result<Int32, Impossible>) -> Unit {\n\
             match result {\n\
             case .Success(_): return\n\
             case .Failure(_): return\n\
             }\n\
         }\n",
    );
    let diagnostic = only_diagnostic(&error);

    assert_eq!(diagnostic.message(), "unreachable match arm");
    assert!(diagnostic
        .primary()
        .message()
        .contains("has an uninhabited payload"));
}

#[test]
fn hidden_applied_cases_contribute_only_an_opaque_possible_remainder() {
    let checked = check(
        "enum Impossible {}\n\
         enum Choice<Value, Hidden> { case Public(Value); case Secret(Hidden) }\n\
         func live(value: Choice<Int32, Bool>) -> Unit { return }\n\
         func dead(value: Choice<Int32, Impossible>) -> Unit { return }\n",
    );
    let (_, enumeration) = generic_enum_named(&checked, "Choice");
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Choice should retain its complete private inventory");
    let [public, secret] = definition.cases() else {
        panic!("Choice should retain Public and Secret");
    };
    let visibility = SelectedSyntaxVisibility::new([definition.syntax(), public.source().syntax()]);
    let live_type = function_named(&checked, "live").parameters()[0].checked_type();
    let dead_type = function_named(&checked, "dead").parameters()[0].checked_type();
    let live_inventory = checked
        .enum_case_use_site_inventory_for_type(live_type, &visibility)
        .expect("the live application should produce a visibility-safe inventory");
    let dead_inventory = checked
        .enum_case_use_site_inventory_for_type(dead_type, &visibility)
        .expect("the dead application should produce a visibility-safe inventory");

    assert_eq!(
        live_inventory.visible_potentially_inhabited_cases(),
        [public.id()],
    );
    assert!(live_inventory.has_additional_potentially_inhabited_cases());
    assert!(!live_inventory
        .visible_potentially_inhabited_cases()
        .contains(&secret.id()));
    assert_eq!(
        dead_inventory.visible_potentially_inhabited_cases(),
        [public.id()],
    );
    assert!(
        !dead_inventory.has_additional_potentially_inhabited_cases(),
        "one hidden impossible case contributes neither identity nor an opaque remainder",
    );
    assert!(!dead_inventory
        .visible_potentially_inhabited_cases()
        .contains(&secret.id()));
}

#[test]
fn an_enum_application_remains_distinct_and_not_convertible_to_its_payload() {
    let error = check_error(
        "enum Impossible {}\n\
         enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         func invalid(result: Result<Int32, Impossible>) -> Int32 {\n\
             return result\n\
         }\n",
    );

    assert_eq!(
        only_diagnostic(&error).message(),
        "expected `Int32`, found `Result<Int32, Impossible>`",
    );
}

#[test]
fn recursive_applications_follow_the_finite_construction_fixed_point() {
    let checked = check(
        "enum Impossible {}\n\
         enum List<Value> { case Cons(Value, List<Value>); case Nil }\n\
         enum Endless<Value> { case Loop(Endless<Value>) }\n\
         func list(value: List<Impossible>) -> Unit { return }\n\
         func endless(value: Endless<Int32>) -> Int32 {\n\
             return match value {}\n\
         }\n",
    );
    let list_type = function_named(&checked, "list").parameters()[0].checked_type();
    let endless_function = function_named(&checked, "endless");
    let endless_type = endless_function.parameters()[0].checked_type();

    assert!(
        !checked.type_is_statically_uninhabited(list_type),
        "the Nil base case constructs a finite List even when Cons is impossible",
    );
    assert!(
        checked.type_is_statically_uninhabited(endless_type),
        "a recursive case without a finite base never enters the least fixed point",
    );
    assert!(returned_match_expression(endless_function)
        .decision()
        .exact_decisions()
        .is_empty(),);
}

#[test]
fn changing_recursive_applications_terminate_without_masking_impossible_cases() {
    let checked = check(
        "enum Impossible {}\n\
         enum Expand<Value> {\n\
             case Stop\n\
             case Next(Expand<(Value, Unit)>)\n\
             case Never(Impossible)\n\
         }\n\
         func classify(value: Expand<Int32>) -> Int32 {\n\
             return match value {\n\
             case .Stop: 0\n\
             case .Next(_): 1\n\
             }\n\
         }\n",
    );
    let classify = function_named(&checked, "classify");
    let matched = returned_match_expression(classify);
    let (_, enumeration) = generic_enum_named(&checked, "Expand");
    let definition = checked
        .enums()
        .definition(enumeration)
        .expect("Expand should retain its source cases");
    let [stop, next, never] = definition.cases() else {
        panic!("Expand should retain Stop, Next, and Never");
    };
    let expand_type = classify.parameters()[0].checked_type();

    assert_eq!(matched.decision().exact_decisions().len(), 2);
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(expand_type, stop.id()),
        Some(true),
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(expand_type, next.id()),
        Some(true),
        "a changing recursive branch remains conservatively possible",
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(expand_type, never.id()),
        Some(false),
        "the recursive cutoff must not mask an independently impossible case",
    );
}

#[test]
fn application_aware_queries_reject_mismatched_and_foreign_case_identities() {
    let checked = check(
        "enum Result<Value, Error> { case Success(Value); case Failure(Error) }\n\
         enum Other { case Value }\n\
         func use(result: Result<Int32, Bool>) -> Unit { return }\n",
    );
    let result_type = function_named(&checked, "use").parameters()[0].checked_type();
    let (_, result) = generic_enum_named(&checked, "Result");
    let result_case = checked
        .enums()
        .definition(result)
        .expect("Result should retain its cases")
        .cases()[0]
        .id();
    let NameLookup::Unique(other) = checked
        .declarations()
        .lookup(checked.module_scope(), "Other")
    else {
        panic!("Other should have one direct declaration");
    };
    let DeclContentKind::Enum(other) = checked
        .declarations()
        .content(other.declaration().content())
        .expect("Other should resolve")
        .kind()
    else {
        panic!("Other should be a direct enum");
    };
    let other_case = checked
        .enums()
        .definition(other.enum_id())
        .expect("Other should retain its case")
        .cases()[0]
        .id();
    let foreign = check("enum Foreign { case Value }\n");
    let NameLookup::Unique(foreign_enum) = foreign
        .declarations()
        .lookup(foreign.module_scope(), "Foreign")
    else {
        panic!("Foreign should have one direct declaration");
    };
    let DeclContentKind::Enum(foreign_enum) = foreign
        .declarations()
        .content(foreign_enum.declaration().content())
        .expect("Foreign should resolve")
        .kind()
    else {
        panic!("Foreign should be a direct enum");
    };
    let foreign_case = foreign
        .enums()
        .definition(foreign_enum.enum_id())
        .expect("Foreign should retain its case")
        .cases()[0]
        .id();

    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(result_type, result_case),
        Some(true),
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(result_type, other_case),
        None,
    );
    assert_eq!(
        checked.enum_case_may_be_inhabited_for_type(result_type, foreign_case),
        None,
    );
}

#[test]
fn direct_applied_enum_value_results_do_not_supply_lowering_evidence_yet() {
    let error = check_error(
        "enum Empty<Value> {}\n\
         func invalid(value: Empty<Int32>) -> Unit {\n\
             value\n\
         }\n",
    );

    assert_eq!(
        only_diagnostic(&error).message(),
        "expression statement must have type `Unit`",
    );
}

#[test]
fn construction_requires_an_explicit_complete_generic_owner() {
    struct Case {
        source: &'static str,
        message: &'static str,
    }
    let cases = [
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad() -> Result<Int32, Bool> { return Result.Success(1) }\n",
            message: "generic enum `Result` requires type arguments for case construction",
        },
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad(value: Result) -> Unit { return () }\n",
            message: "generic enum `Result` requires type arguments",
        },
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad() -> Result<Int32, Bool> { return Result<Int32>.Success(1) }\n",
            message: "generic `Result` expects 2 arguments, but 1 was provided",
        },
        Case {
            source: "enum Result<Value, Error> { case Success(Value) }\n\
                     func bad() -> Result<Int32, Bool> { return Result<4, Bool>.Success(1) }\n",
            message: "expected a type, found an integer literal",
        },
    ];

    for case in cases {
        let error = check_error(case.source);
        assert_eq!(only_diagnostic(&error).message(), case.message);
    }
}

#[test]
fn applied_cases_retain_strict_case_and_payload_diagnostics() {
    struct Case {
        expression: &'static str,
        message: &'static str,
    }
    let cases = [
        Case {
            expression: "Result<Int32, Bool>.Missing(1)",
            message: "enum `Result` has no visible case named `Missing`",
        },
        Case {
            expression: "Result<Int32, Bool>.Success()",
            message: "enum case `Result.Success` expects 1 argument, but 0 were provided",
        },
        Case {
            expression: "Result<Int32, Bool>.Failure(false)",
            message: "missing argument label `error`",
        },
        Case {
            expression: "Result<Int32, Bool>.Success(true)",
            message: "expected `Int32`, found `Bool`",
        },
    ];

    for case in cases {
        let error = check_error(&format!(
            "enum Result<Value, Error> {{\n\
                 case Success(Value)\n\
                 case Failure(error: Error)\n\
             }}\n\
             func bad() -> Result<Int32, Bool> {{ return {} }}\n",
            case.expression,
        ));
        assert_eq!(only_diagnostic(&error).message(), case.message);
    }
}

fn check(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic enum contract fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid generic enum fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one generic enum defect should produce one focused diagnostic: {:#?}",
            error.diagnostics(),
        );
    };
    diagnostic
}

fn generic_enum_named(
    program: &CheckedProgram,
    name: &str,
) -> (lace_sema::DeclRef, lace_sema::EnumID) {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one declaration named `{name}`");
    };
    let generic = candidate.declaration();
    let DeclContentKind::Generic(generic_content) = program
        .declarations()
        .content(generic.content())
        .expect("the generic enum binding should resolve")
        .kind()
    else {
        panic!("`{name}` should expose generic content");
    };
    let DeclContentKind::Enum(enumeration) = program
        .declarations()
        .content(generic_content.inner_content())
        .expect("the generic wrapper's inner content should resolve")
        .kind()
    else {
        panic!("`{name}` should wrap nominal enum content");
    };
    (generic, enumeration.enum_id())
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
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn generic_function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == expected_name => {
                let HIRDeclaration::Function(function) = generic.inner_declaration() else {
                    panic!("generic `{expected_name}` should wrap one function");
                };
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain generic function `{expected_name}`"))
}

fn returned_construction(function: &HIRFunction) -> &HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(statement.expression())
    else {
        panic!("the fixture function should return an enum construction");
    };
    construction
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    statement.expression()
}

fn match_statement(function: &HIRFunction) -> &lace_sema::HIRMatchStatement {
    let [HIRStatement::Match(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one match statement");
    };
    statement
}

fn returned_match_expression(function: &HIRFunction) -> &lace_sema::HIRMatchExpression {
    let expression = strip_identity_coercions(returned_expression(function));
    let HIRExpression::Match(expression) = expression else {
        panic!("the fixture function should return one match expression");
    };
    expression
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

struct SelectedSyntaxVisibility {
    visible: Vec<SyntaxID>,
}

impl SelectedSyntaxVisibility {
    fn new(visible: impl IntoIterator<Item = SyntaxID>) -> Self {
        Self {
            visible: visible.into_iter().collect(),
        }
    }
}

impl DeclarationVisibility for SelectedSyntaxVisibility {
    fn is_declaration_visible(&self, syntax: SyntaxID) -> bool {
        self.visible.contains(&syntax)
    }
}
