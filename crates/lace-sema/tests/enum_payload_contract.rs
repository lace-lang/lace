//! Black-box semantic contracts for non-generic enum payloads.
//!
//! Payload slots are checked meaning owned by an enum signature, not fields or
//! lexical declarations. Each slot therefore has an owner-qualified identity,
//! an optional external construction label, and one checked data type. Direct
//! case construction must match that exact ordered label shape before checking
//! any operand. Successful HIR then retains one checked initializer per exact
//! slot in declaration and left-to-right evaluation order.
//!
//! Exact match patterns retain the same slot identities with positional
//! immutable bindings or explicit wildcards. Coverage uses a central recursive
//! inhabitation proof so impossible payload alternatives disappear without
//! leaking hidden case details. These contracts exercise both statement and
//! expression arm scopes, function-wide local identity order, and shared
//! product graphs.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_modules_with_scrap_input, dump_hir_program, CheckedProgram,
    DeclContentKind, DeclarationVisibility, EnumID, HIRDeclaration, HIREnumCasePayloadPattern,
    HIRExpression, HIRFunction, HIRMatchPattern, HIRStatement, ModuleSyntaxInput, NameLookup,
    ParsedScrapSyntaxInput, SemanticError, SyntaxID, TypeConvertibilityWitness,
};
use lace_source::BytePosition;
use lace_syntax::{DeclarationSyntax, EnumBodyElementSyntax};

#[test]
fn signatures_and_hir_retain_exact_owner_qualified_payload_slots() {
    let checked = check(
        "enum First {\n\
             case Same(value: Int32, Bool, _: Int32)\n\
             case Empty\n\
         }\n\
         enum Second { case Same(value: Int32) }\n\
         func first() -> Int32 { return 1 }\n\
         func flag() -> Bool { return true }\n\
         func makeFirst() -> First {\n\
             return First.Same(value: first(), flag(), 3)\n\
         }\n\
         func makeSecond() -> Second { return Second.Same(value: 4) }\n",
    );
    let first = enum_named(&checked, "First");
    let second = enum_named(&checked, "Second");
    let first_signature = checked
        .enum_signature(first)
        .expect("First should retain one checked signature");
    let second_signature = checked
        .enum_signature(second)
        .expect("Second should retain one checked signature");
    let first_same = checked
        .enums()
        .definition(first)
        .expect("First should retain its cases")
        .cases()[0]
        .id();
    let second_same = checked
        .enums()
        .definition(second)
        .expect("Second should retain its cases")
        .cases()[0]
        .id();
    let first_slots = first_signature
        .payload_for_case(first_same)
        .expect("First.Same should belong to the signature");
    let second_slots = second_signature
        .payload_for_case(second_same)
        .expect("Second.Same should belong to the signature");

    assert_eq!(first_slots.len(), 3);
    assert_eq!(second_slots.len(), 1);
    assert_eq!(
        first_slots
            .iter()
            .map(|slot| slot.external_label())
            .collect::<Vec<_>>(),
        [Some("value"), None, None],
    );
    assert_eq!(
        first_slots
            .iter()
            .map(|slot| slot.checked_type())
            .collect::<Vec<_>>(),
        [
            checked.types().int32(),
            checked.types().bool_type(),
            checked.types().int32(),
        ],
    );
    for (ordinal, slot) in first_slots.iter().enumerate() {
        assert_eq!(slot.id().case(), first_same);
        assert_eq!(slot.id().owner(), first);
        assert_eq!(slot.id().ordinal(), ordinal);
    }
    assert_ne!(first_slots[0].id(), second_slots[0].id());
    assert!(
        first_signature.payload_for_case(second_same).is_none(),
        "a signature must reject a same-named case owned by another enum",
    );
    assert!(
        first_signature
            .payload_for_case(
                checked
                    .enums()
                    .definition(first)
                    .expect("First should retain Empty")
                    .cases()[1]
                    .id(),
            )
            .expect("First.Empty belongs to the signature")
            .is_empty(),
        "a payload-free case has an empty semantic slot sequence",
    );

    let construction = returned_construction(function_named(&checked, "makeFirst"));
    assert_eq!(construction.case(), first_same);
    assert_eq!(construction.initializers().len(), 3);
    for (initializer, slot) in construction.initializers().iter().zip(first_slots) {
        assert_eq!(initializer.slot(), slot.id());
        assert_eq!(initializer.value().checked_type(), slot.checked_type());
    }
    let HIRExpression::Call(first_call) =
        strip_identity_coercions(construction.initializers()[0].value())
    else {
        panic!("the first payload initializer should remain one call");
    };
    let HIRExpression::Call(flag_call) =
        strip_identity_coercions(construction.initializers()[1].value())
    else {
        panic!("the second payload initializer should remain one call");
    };
    assert_eq!(first_call.callee_name(), "first");
    assert_eq!(flag_call.callee_name(), "flag");

    let dump = dump_hir_program(&checked);
    let payload_zero = dump
        .find("payload 0")
        .expect("HIR dump should render the first exact slot");
    let first_call = dump[payload_zero..]
        .find("call first")
        .map(|offset| payload_zero + offset)
        .expect("the first payload should contain its one call");
    let payload_one = dump[first_call..]
        .find("payload 1")
        .map(|offset| first_call + offset)
        .expect("the second payload should follow the first");
    let flag_call = dump[payload_one..]
        .find("call flag")
        .map(|offset| payload_one + offset)
        .expect("the second payload should contain its one call");
    let payload_two = dump[flag_call..]
        .find("payload 2")
        .map(|offset| flag_call + offset)
        .expect("the final payload should follow both calls");
    assert!(
        payload_zero < first_call
            && first_call < payload_one
            && payload_one < flag_call
            && flag_call < payload_two,
        "HIR presentation must preserve exact left-to-right payload evaluation order",
    );
}

#[test]
fn statement_payload_patterns_retain_ordered_slots_and_function_owned_bindings() {
    let checked = check(
        "enum Shape {\n\
             case Rectangle(width: Int32, height: Int32)\n\
             case Circle(radius: Int32)\n\
             case Empty\n\
         }\n\
         func inspect(shape: Shape, fallback: Int32) -> Int32 {\n\
             let outer = fallback\n\
             match shape {\n\
             case .Rectangle(let width, _):\n\
                 let adjusted = width\n\
                 return adjusted\n\
             case .Circle(let radius): return radius\n\
             case .Empty: return outer\n\
             }\n\
         }\n",
    );
    let function = function_named(&checked, "inspect");
    let [HIRStatement::Binding(outer), HIRStatement::Match(matched)] = function.body().statements()
    else {
        panic!("inspect should retain its outer binding and match");
    };
    let outer = outer
        .pattern()
        .introduced_local()
        .expect("outer should introduce one local");
    let [rectangle, circle, empty] = matched.arms() else {
        panic!("the match should retain all three exact arms");
    };
    let HIRMatchPattern::EnumCase { case, payload, .. } = rectangle.pattern() else {
        panic!("Rectangle should retain one exact semantic pattern");
    };
    let slots = checked
        .enum_signature(case.owner())
        .expect("Shape should retain one signature")
        .payload_for_case(*case)
        .expect("Rectangle should belong to Shape");
    let [HIREnumCasePayloadPattern::Binding(width), HIREnumCasePayloadPattern::Wildcard { slot: height, .. }] =
        payload.as_ref()
    else {
        panic!("Rectangle should retain one binding and one explicit wildcard");
    };
    assert_eq!(width.slot(), slots[0].id());
    assert_eq!(*height, slots[1].id());
    assert_eq!(width.binding().name(), "width");
    assert_eq!(width.binding().stored_type(), checked.types().int32());
    assert_eq!(outer.id().ordinal(), 0);
    assert_eq!(width.binding().id().ordinal(), 1);
    assert_eq!(width.binding().id().owner(), outer.id().owner());

    let [HIRStatement::Binding(adjusted), HIRStatement::Return(returned)] =
        rectangle.body().statements()
    else {
        panic!("Rectangle should bind and return an adjusted width");
    };
    let adjusted = adjusted
        .pattern()
        .introduced_local()
        .expect("adjusted should introduce one local");
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(returned.expression()) else {
        panic!("the arm result should read the adjusted local");
    };
    assert_eq!(
        read.place().root_local().binding(),
        adjusted.id(),
        "the arm result must retain its body-local identity",
    );

    let HIRMatchPattern::EnumCase { payload, .. } = circle.pattern() else {
        panic!("Circle should retain one exact semantic pattern");
    };
    let [HIREnumCasePayloadPattern::Binding(radius)] = payload.as_ref() else {
        panic!("Circle should retain its radius binding");
    };
    assert_eq!(adjusted.id().ordinal(), 2);
    assert_eq!(
        radius.binding().id().ordinal(),
        3,
        "the next arm pattern follows the complete preceding arm body",
    );

    let HIRMatchPattern::EnumCase { payload, .. } = empty.pattern() else {
        panic!("Empty should retain one exact semantic pattern");
    };
    assert!(payload.is_empty());
    let [HIRStatement::Return(returned)] = empty.body().statements() else {
        panic!("Empty should return the outer local");
    };
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(returned.expression()) else {
        panic!("the second arm should retain visibility of the outer local");
    };
    assert_eq!(read.place().root_local().binding(), outer.id());

    let dump = dump_hir_program(&checked);
    assert!(dump.contains("payload 0 -> local#1 width : Int32"));
    assert!(dump.contains("payload 1 -> _"));
}

#[test]
fn match_expression_payload_bindings_are_isolated_siblings_in_function_order() {
    let checked = check(
        "enum Either { case Left(Int32); case Right(Int32) }\n\
         func unwrap(value: Either, fallback: Int32) -> Int32 {\n\
             let before = fallback\n\
             return match value {\n\
             case .Left(let item): item\n\
             case .Right(let item): item\n\
             }\n\
         }\n",
    );
    let function = function_named(&checked, "unwrap");
    let [HIRStatement::Binding(before), HIRStatement::Return(returned)] =
        function.body().statements()
    else {
        panic!("unwrap should bind one outer local and return one match");
    };
    let before = before
        .pattern()
        .introduced_local()
        .expect("before should introduce one local");
    let HIRExpression::Match(matched) = strip_identity_coercions(returned.expression()) else {
        panic!("the return operand should remain a match expression");
    };
    let ids = matched
        .arms()
        .iter()
        .map(|arm| {
            let HIRMatchPattern::EnumCase { payload, .. } = arm.pattern() else {
                panic!("each arm should retain one exact case pattern");
            };
            let [HIREnumCasePayloadPattern::Binding(item)] = payload.as_ref() else {
                panic!("each arm should retain one named payload binding");
            };
            let HIRExpression::PlaceRead(read) = strip_identity_coercions(arm.expression()) else {
                panic!("each result should directly read its own pattern local");
            };
            assert_eq!(read.place().root_local().binding(), item.binding().id());
            item.binding().id()
        })
        .collect::<Vec<_>>();
    assert_eq!(before.id().ordinal(), 0);
    assert_eq!(
        ids.iter()
            .map(|binding| binding.ordinal())
            .collect::<Vec<_>>(),
        [1, 2],
    );
    assert_ne!(ids[0], ids[1]);
}

#[test]
fn payload_bindings_shadow_outer_locals_and_nested_expression_arms_link_outward() {
    let checked = check(
        "enum Boxed { case Value(Int32) }\n\
         enum Inner { case Value(Int32) }\n\
         enum Outer { case Wrapped(Inner, Int32) }\n\
         func statementShadow(value: Boxed, fallback: Int32) -> Int32 {\n\
             let item = fallback\n\
             match value { case .Value(let item): return item }\n\
         }\n\
         func expressionShadow(value: Boxed, fallback: Int32) -> Int32 {\n\
             let item = fallback\n\
             return match value { case .Value(let item): item }\n\
         }\n\
         func nested(value: Outer) -> Int32 {\n\
             return match value {\n\
             case .Wrapped(let inner, let item):\n\
                 match inner { case .Value(let nestedItem): item }\n\
             }\n\
         }\n",
    );

    let statement = function_named(&checked, "statementShadow");
    let [HIRStatement::Binding(outer), HIRStatement::Match(matched)] =
        statement.body().statements()
    else {
        panic!("statementShadow should retain its outer local and match");
    };
    let outer = outer
        .pattern()
        .introduced_local()
        .expect("the outer statement local should have one identity");
    let [arm] = matched.arms() else {
        panic!("statementShadow should retain one exact arm");
    };
    let item = only_payload_binding(arm.pattern());
    let [HIRStatement::Return(returned)] = arm.body().statements() else {
        panic!("the statement arm should return its payload binding");
    };
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(returned.expression()) else {
        panic!("the statement arm should read one local");
    };
    assert_ne!(item.id(), outer.id());
    assert_eq!(read.place().root_local().binding(), item.id());

    let expression = function_named(&checked, "expressionShadow");
    let [HIRStatement::Binding(outer), HIRStatement::Return(returned)] =
        expression.body().statements()
    else {
        panic!("expressionShadow should retain its outer local and return");
    };
    let outer = outer
        .pattern()
        .introduced_local()
        .expect("the outer expression local should have one identity");
    let HIRExpression::Match(matched) = strip_identity_coercions(returned.expression()) else {
        panic!("expressionShadow should return a match expression");
    };
    let [arm] = matched.arms() else {
        panic!("expressionShadow should retain one exact arm");
    };
    let item = only_payload_binding(arm.pattern());
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(arm.expression()) else {
        panic!("the expression arm should read one local");
    };
    assert_ne!(item.id(), outer.id());
    assert_eq!(read.place().root_local().binding(), item.id());

    let nested = function_named(&checked, "nested");
    let [HIRStatement::Return(returned)] = nested.body().statements() else {
        panic!("nested should return its outer match");
    };
    let HIRExpression::Match(outer_match) = strip_identity_coercions(returned.expression()) else {
        panic!("nested should retain an outer match expression");
    };
    let [outer_arm] = outer_match.arms() else {
        panic!("the outer match should retain one arm");
    };
    let HIRMatchPattern::EnumCase { payload, .. } = outer_arm.pattern() else {
        panic!("the outer arm should retain its exact payload");
    };
    let [HIREnumCasePayloadPattern::Binding(_inner), HIREnumCasePayloadPattern::Binding(item)] =
        payload.as_ref()
    else {
        panic!("the outer arm should bind inner and item");
    };
    let HIRExpression::Match(inner_match) = strip_identity_coercions(outer_arm.expression()) else {
        panic!("the outer result should retain its nested match");
    };
    let [inner_arm] = inner_match.arms() else {
        panic!("the inner match should retain one arm");
    };
    let nested_item = only_payload_binding(inner_arm.pattern());
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(inner_arm.expression()) else {
        panic!("the inner result should read the enclosing arm binding");
    };
    assert_ne!(nested_item.id(), item.binding().id());
    assert_eq!(read.place().root_local().binding(), item.binding().id());
}

#[test]
fn payload_bindings_are_immutable_and_expression_arm_names_do_not_escape() {
    let immutable = check_error(
        "enum Boxed { case Value(Int32) }\n\
         func invalid(value: Boxed) {\n\
             match value { case .Value(let item): item = 1; return }\n\
         }\n",
    );
    assert!(immutable
        .diagnostics()
        .iter()
        .any(|diagnostic| { diagnostic.message() == "cannot assign to immutable local `item`" }));

    let escaped = check_error(
        "enum Boxed { case Value(Int32) }\n\
         func invalid(value: Boxed) -> Int32 {\n\
             let result = match value { case .Value(let item): item }\n\
             return item\n\
         }\n",
    );
    assert!(escaped
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "unknown name `item`"));
}

#[test]
fn inhabitation_ignores_impossible_payload_cases_and_propagates_through_structs() {
    let checked = check(
        "enum Impossible {}\n\
         enum Endless { case Loop(Endless) }\n\
         struct Wrapped { let impossible: Impossible }\n\
         enum Outcome {\n\
             case Direct(Impossible)\n\
             case Nested(Wrapped)\n\
             case Tupled((Impossible, Int32))\n\
             case Recursive(Endless)\n\
             case Value(Int32)\n\
         }\n\
         enum OnlyImpossible { case Value(Impossible) }\n\
         func get(outcome: Outcome) -> Int32 {\n\
             match outcome { case .Value(let value): return value }\n\
         }\n\
         func absurd(value: OnlyImpossible) -> Int32 { match value {} }\n",
    );
    let outcome = enum_named(&checked, "Outcome");
    let outcome_definition = checked
        .enums()
        .definition(outcome)
        .expect("Outcome should retain all source cases");
    let [direct, nested, tupled, recursive, value] = outcome_definition.cases() else {
        panic!("Outcome should retain its complete source inventory");
    };
    assert_eq!(checked.enum_case_may_be_inhabited(direct.id()), Some(false));
    assert_eq!(checked.enum_case_may_be_inhabited(nested.id()), Some(false));
    assert_eq!(checked.enum_case_may_be_inhabited(tupled.id()), Some(false));
    assert_eq!(
        checked.enum_case_may_be_inhabited(recursive.id()),
        Some(false)
    );
    assert_eq!(checked.enum_case_may_be_inhabited(value.id()), Some(true));

    let matched = match_statement(function_named(&checked, "get"));
    assert_eq!(matched.decision().exact_decisions().len(), 1);
    assert_eq!(matched.decision().exact_decisions()[0].case(), value.id());
    assert_eq!(matched.decision().fallback_arm(), None);

    let absurd = match_statement(function_named(&checked, "absurd"));
    assert!(absurd.arms().is_empty());
    assert!(!absurd.control_flow_summary().has_normal_continuation());
}

#[test]
fn inhabitation_memoizes_inhabited_shared_product_dependencies_before_coverage() {
    let mut source = String::from("struct Layer0 { let value: Int32 }\n");
    for depth in 1..=40 {
        source.push_str(&format!(
            "struct Layer{depth} {{ let left: Layer{}; let right: Layer{} }}\n",
            depth - 1,
            depth - 1,
        ));
    }
    source.push_str(
        "enum Outcome { case Shared(Layer40); case Live }\n\
         func get(outcome: Outcome) {\n\
             match outcome {\n\
             case .Shared(_): return\n\
             case .Live: return\n\
             }\n\
         }\n",
    );

    let checked = check(&source);
    let outcome = checked
        .enums()
        .definition(enum_named(&checked, "Outcome"))
        .expect("Outcome should retain its source inventory");
    let [shared, live] = outcome.cases() else {
        panic!("Outcome should retain Shared and Live");
    };
    assert_eq!(checked.enum_case_may_be_inhabited(shared.id()), Some(true));
    assert_eq!(checked.enum_case_may_be_inhabited(live.id()), Some(true));
    assert_eq!(
        match_statement(function_named(&checked, "get"))
            .decision()
            .exact_decisions()
            .len(),
        2,
    );
}

#[test]
fn generic_struct_payload_applications_remain_conservatively_in_coverage() {
    let checked = check(
        "enum Impossible {}\n\
         struct Wrapper<T> { let value: T }\n\
         enum Outcome { case Wrapped(Wrapper<Impossible>); case Live }\n\
         func inspect(outcome: Outcome) {\n\
             match outcome {\n\
             case .Wrapped(_): return\n\
             case .Live: return\n\
             }\n\
         }\n",
    );
    let outcome = checked
        .enums()
        .definition(enum_named(&checked, "Outcome"))
        .expect("Outcome should retain its source inventory");
    let [wrapped, live] = outcome.cases() else {
        panic!("Outcome should retain Wrapped and Live");
    };
    assert_eq!(
        checked.enum_case_may_be_inhabited(wrapped.id()),
        Some(true),
        "an unmaterialized generic field substitution remains a conservative unknown",
    );
    assert_eq!(checked.enum_case_may_be_inhabited(live.id()), Some(true));
    assert_eq!(
        match_statement(function_named(&checked, "inspect"))
            .decision()
            .exact_decisions()
            .len(),
        2,
        "conservative uncertainty must not erase a source arm from coverage",
    );
}

#[test]
fn impossible_exact_and_general_payload_arms_are_diagnosed_as_unreachable() {
    let impossible_exact = check_error(
        "enum Impossible {}\n\
         enum Outcome { case Dead(Impossible); case Live }\n\
         func invalid(value: Outcome) {\n\
             match value {\n\
             case .Dead(_): return\n\
             case .Live: return\n\
             }\n\
         }\n",
    );
    assert!(impossible_exact.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "unreachable match arm"
            && diagnostic
                .primary()
                .message()
                .contains("has an uninhabited payload")
    }));

    let impossible_general = check_error(
        "enum Impossible {}\n\
         enum Outcome { case Dead(Impossible); case Live }\n\
         func invalid(value: Outcome) {\n\
             match value {\n\
             case .Live: return\n\
             case _: return\n\
             }\n\
         }\n",
    );
    assert!(impossible_general.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "unreachable match arm"
            && diagnostic
                .primary()
                .message()
                .contains("no inhabited `Outcome` value")
    }));
}

#[test]
fn payload_pattern_arity_duplicates_and_scope_fail_at_their_own_boundaries() {
    let arity = check_error(
        "enum Pair { case Values(Int32, Int32) }\n\
         func invalid(value: Pair) {\n\
             match value { case .Values(let only): return }\n\
         }\n",
    );
    assert!(arity.diagnostics().iter().any(|diagnostic| {
        diagnostic.message()
            == "enum case pattern `.Values` expects 2 payload positions, but 1 were provided"
    }));

    let duplicate = check_error(
        "enum Pair { case Values(Int32, Int32) }\n\
         func invalid(value: Pair) {\n\
             match value { case .Values(let item, let item): return }\n\
         }\n",
    );
    assert!(duplicate.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "duplicate match-pattern binding `item`"
            && diagnostic.secondary_labels().len() == 1
    }));

    let escaped = check_error(
        "enum Pair { case Values(Int32, Int32) }\n\
         func invalid(value: Pair) -> Int32 {\n\
             match value { case .Values(let item, _): return item }\n\
             return item\n\
         }\n",
    );
    assert!(escaped
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "unknown name `item`"));

    let redeclared = check_error(
        "enum Pair { case Values(Int32, Int32) }\n\
         func invalid(value: Pair) {\n\
             match value {\n\
             case .Values(let item, _): let item = 1\n\
             }\n\
         }\n",
    );
    assert!(redeclared
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message() == "duplicate local binding `item`"));
}

#[test]
fn inhabited_visibility_projection_keeps_hidden_payload_details_opaque() {
    let checked = check(
        "enum Impossible {}\n\
         enum Message {\n\
             case Public(Int32)\n\
             case HiddenDead(Impossible)\n\
             case HiddenLive(Bool)\n\
         }\n",
    );
    let message = enum_named(&checked, "Message");
    let definition = checked
        .enums()
        .definition(message)
        .expect("Message should retain every compiler-private case");
    let [public, hidden_dead, hidden_live] = definition.cases() else {
        panic!("Message should retain all three source cases");
    };
    let visibility = SelectedSyntaxVisibility::new([definition.syntax(), public.source().syntax()]);
    let inventory = checked
        .enum_case_use_site_inventory(message, &visibility)
        .expect("the visible enum should produce an inhabited projection");

    assert_eq!(
        inventory.visible_potentially_inhabited_cases(),
        [public.id()]
    );
    assert!(inventory.has_additional_potentially_inhabited_cases());
    assert!(!inventory
        .visible_potentially_inhabited_cases()
        .contains(&hidden_dead.id()));
    assert!(!inventory
        .visible_potentially_inhabited_cases()
        .contains(&hidden_live.id()));

    let live_visible = SelectedSyntaxVisibility::new([
        definition.syntax(),
        public.source().syntax(),
        hidden_live.source().syntax(),
    ]);
    let inventory = checked
        .enum_case_use_site_inventory(message, &live_visible)
        .expect("the refined use site should produce a coverage projection");
    assert_eq!(
        inventory.visible_potentially_inhabited_cases(),
        [public.id(), hidden_live.id()],
    );
    assert!(
        !inventory.has_additional_potentially_inhabited_cases(),
        "a hidden impossible case alone contributes no opaque remainder",
    );
    assert!(!inventory
        .visible_potentially_inhabited_cases()
        .contains(&hidden_dead.id()));
}

#[test]
fn label_shape_is_decided_before_any_payload_operand_is_elaborated() {
    let text = "enum Message { case Routed(from: Int32, to: Int32) }\n\
                func invalid() -> Message {\n\
                    return Message.Routed(to: missing, from: unknown)\n\
                }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "argument labels are out of declaration order"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "label `to` appears before required label `from`"
    );
    assert_label_text(diagnostic.primary(), text, "to");
    let [slot] = diagnostic.secondary_labels() else {
        panic!("the diagnostic should retain the blocking payload declaration");
    };
    assert_eq!(slot.message(), "required enum payload slot declared here");
    assert_label_text(slot, text, "from");
}

#[test]
fn enum_payload_diagnostics_keep_call_and_declaration_evidence() {
    struct Case {
        call: &'static str,
        message: &'static str,
        primary: &'static str,
        secondary: &'static str,
    }

    let cases = [
        Case {
            call: "Message.Routed(1, true)",
            message: "missing argument label `from`",
            primary: "1",
            secondary: "from",
        },
        Case {
            call: "Message.Routed(from: 1, extra: true)",
            message: "unexpected argument label `extra`",
            primary: "extra",
            secondary: "Bool",
        },
        Case {
            call: "Message.Routed(from: true, false)",
            message: "expected `Int32`, found `Bool`",
            primary: "true",
            secondary: "Int32",
        },
    ];

    for case in cases {
        let text = format!(
            "enum Message {{ case Routed(from: Int32, Bool) }}\n\
             func invalid() -> Message {{ return {} }}\n",
            case.call,
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.severity(), Severity::Error);
        assert_eq!(diagnostic.message(), case.message);
        assert_label_text(diagnostic.primary(), &text, case.primary);
        let [declaration] = diagnostic.secondary_labels() else {
            panic!(
                "`{}` should retain payload declaration evidence",
                case.message
            );
        };
        assert_label_text(declaration, &text, case.secondary);
    }
}

#[test]
fn enum_payload_arity_diagnostics_distinguish_missing_and_excess_arguments() {
    let cases = [
        (
            "Message.Routed(from: 1)",
            "enum case `Message.Routed` expects 2 arguments, but 1 was provided",
            ")",
            "Bool",
        ),
        (
            "Message.Routed(from: 1, true, 3)",
            "enum case `Message.Routed` expects 2 arguments, but 3 were provided",
            "3",
            "Routed",
        ),
        (
            "Message.Empty(1)",
            "enum case `Message.Empty` expects 0 arguments, but 1 was provided",
            "1",
            "Empty",
        ),
    ];

    for (call, expected_message, primary, secondary) in cases {
        let text = format!(
            "enum Message {{ case Routed(from: Int32, Bool)\n case Empty }}\n\
             func invalid() -> Message {{ return {call} }}\n",
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        assert_eq!(diagnostic.message(), expected_message);
        assert_label_text(diagnostic.primary(), &text, primary);
        let [declaration] = diagnostic.secondary_labels() else {
            panic!("arity diagnostics should retain declaration evidence");
        };
        assert_label_text(declaration, &text, secondary);
    }
}

#[test]
fn bare_payload_case_access_does_not_suggest_an_invalid_empty_call() {
    let text = "enum Message { case Value(value: Int32) }\n\
                func invalid() -> Message { return Message.Value }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "enum case construction requires a direct call"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "call this enum case with its declared payload values"
    );
    assert!(
        !diagnostic.primary().message().contains("()"),
        "guidance for a payload-bearing case must not propose an empty call",
    );
}

#[test]
fn payload_annotation_checking_supports_forward_nominal_and_alias_types() {
    let checked = check(
        "enum Event { case Moved(destination: Point, PointAlias) }\n\
         alias PointAlias = Point\n\
         struct Point { let coordinate: Int32 }\n",
    );
    let event = enum_named(&checked, "Event");
    let event_case = checked
        .enums()
        .definition(event)
        .expect("Event should retain one case")
        .cases()[0]
        .id();
    let point = checked
        .structs()
        .definitions()
        .find(|definition| definition.name() == "Point")
        .expect("Point should retain one definition")
        .id();
    let point_type = checked
        .struct_signature(point)
        .expect("Point should retain one signature")
        .checked_type();
    let slots = checked
        .enum_signature(event)
        .expect("Event should retain one signature")
        .payload_for_case(event_case)
        .expect("Event.Moved should retain its payload");

    assert_eq!(slots.len(), 2);
    assert!(slots.iter().all(|slot| slot.checked_type() == point_type));
}

#[test]
fn invalid_and_duplicate_payload_declarations_keep_independent_source_evidence() {
    let duplicate_text = "enum Message { case Repeated(value: Int32, value: Bool) }\n";
    let duplicate = check_error(duplicate_text);
    let diagnostic = only_diagnostic(&duplicate);
    assert_eq!(diagnostic.message(), "duplicate enum payload label `value`");
    assert_eq!(
        diagnostic.primary().message(),
        "this construction label is already used by the same case"
    );
    let [first] = diagnostic.secondary_labels() else {
        panic!("a duplicate payload label should point to the first declaration");
    };
    assert_eq!(first.message(), "first declared here");
    assert_ne!(first.span(), diagnostic.primary().span());

    let invalid_text = "enum Broken { case Value(unknown: Missing, nonData: Type) }\n";
    let invalid = check_error(invalid_text);
    let [unknown, non_data] = invalid.diagnostics() else {
        panic!("both independently invalid payload annotations should be diagnosed");
    };
    assert_eq!(unknown.message(), "unknown type `Missing`");
    assert_label_text(unknown.primary(), invalid_text, "Missing");
    assert_eq!(
        non_data.message(),
        "enum payload annotation must denote a data type"
    );
    assert_eq!(non_data.primary().message(), "`Type` is not a data type");
    assert_label_text(non_data.primary(), invalid_text, "Type");
}

#[test]
fn function_types_remain_outside_the_enum_payload_data_boundary() {
    let text = "enum Deferred { case Value(Func (Int32) -> Int32) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);

    assert_eq!(
        diagnostic.message(),
        "enum payload annotation must denote a data type",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "`Func (Int32) -> Int32` is not a data type",
    );
    assert_label_text(diagnostic.primary(), text, "Func (Int32) -> Int32");
}

#[test]
fn use_site_case_visibility_never_projects_hidden_payload_shape() {
    let checked = check(
        "enum Message {\n\
             case Public(value: Int32)\n\
             case Secret(code: Int32, Bool)\n\
         }\n",
    );
    let message = enum_named(&checked, "Message");
    let definition = checked
        .enums()
        .definition(message)
        .expect("Message should retain its complete compiler-private definition");
    let [public, secret] = definition.cases() else {
        panic!("Message should retain both cases internally");
    };
    let visibility = SelectedSyntaxVisibility::new([definition.syntax(), public.source().syntax()]);
    let inventory = checked
        .enums()
        .case_use_site_inventory(message, &visibility)
        .expect("the local enum should produce one use-site projection");

    assert_eq!(
        inventory.visible_potentially_inhabited_cases(),
        [public.id()]
    );
    assert!(inventory.has_additional_potentially_inhabited_cases());
    assert!(checked
        .enums()
        .visible_case_named(message, "Secret", &visibility)
        .expect("the enum owner belongs to this program")
        .is_none());
    assert!(
        !inventory
            .visible_potentially_inhabited_cases()
            .contains(&secret.id()),
        "the projection retains neither hidden case identity nor payload facts",
    );
}

#[test]
fn scrap_defined_payload_slots_join_their_flattened_case_identity() {
    let texts = [
        "enum Message { <<message cases>> }\n",
        "<<message cases>>=\ncase Value(value: Int32, Bool)\ncase Empty\n",
    ];
    let mut environment = StandardKernelEnvironment::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = environment
                .sources_mut()
                .add_source(format!("enum-payload-scrap-{index}.lace"), *text);
            let source = environment
                .sources()
                .source(source_id)
                .expect("the scrap source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the complete source should form one code block");
            lace_lex::lex_code_block(source, span).expect("the scrap source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed
        .iter()
        .map(lace_literate::chunk_code_block)
        .collect::<Vec<_>>();
    let graph = lace_literate::resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("the enum-body scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain the module"),
    )
    .expect("the enum module should parse");
    let [DeclarationSyntax::Enum(message)] = module.declarations() else {
        panic!("the module should contain one enum");
    };
    let [EnumBodyElementSyntax::ScrapReference(reference)] = message.body().elements() else {
        panic!("Message should retain one case-position scrap");
    };
    let parsed =
        lace_syntax::parse_resolved_enum_body_scrap_reference(&lexed, &graph, 0, reference)
            .expect("the payload cases should parse under enum-body grammar");
    let modules = [ModuleSyntaxInput::new(0, &module)];
    let scraps = [parsed];
    let checked = check_modules_with_scrap_input(
        environment.kernel_input(),
        &modules,
        ParsedScrapSyntaxInput::empty().with_enum_body_references(&scraps),
    )
    .expect("scrap-defined payload slots should check");
    let message = enum_named(&checked, "Message");
    let definition = checked
        .enums()
        .definition(message)
        .expect("Message should retain flattened cases");
    let [value, empty] = definition.cases() else {
        panic!("the scrap should contribute Value and Empty");
    };
    assert_eq!(value.id().ordinal(), 0);
    assert_eq!(empty.id().ordinal(), 1);
    let signature = checked
        .enum_signature(message)
        .expect("Message should retain one checked signature");
    assert_eq!(
        signature
            .payload_for_case(value.id())
            .expect("Value belongs to Message")
            .iter()
            .map(|slot| (slot.id().ordinal(), slot.external_label()))
            .collect::<Vec<_>>(),
        [(0, Some("value")), (1, None)],
    );
    assert!(signature
        .payload_for_case(empty.id())
        .expect("Empty belongs to Message")
        .is_empty());
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("the valid enum-payload fixture should check")
}

fn check_error(text: &str) -> SemanticError {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect_err("the invalid enum-payload fixture should be diagnosed")
}

fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one payload defect should produce one focused diagnostic");
    };
    diagnostic
}

fn enum_named(program: &CheckedProgram, name: &str) -> EnumID {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("the fixture should contain one nominal enum named `{name}`");
    };
    let content = program
        .declarations()
        .content(candidate.declaration().content())
        .expect("the enum lookup result should resolve");
    let DeclContentKind::Enum(enumeration) = content.kind() else {
        panic!("`{name}` should denote nominal enum content");
    };
    enumeration.enum_id()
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

fn returned_construction(function: &HIRFunction) -> &lace_sema::HIREnumCaseConstructionExpression {
    let [HIRStatement::Return(returned)] = function.body().statements() else {
        panic!("the fixture function should contain one return");
    };
    let HIRExpression::EnumCaseConstruction(construction) =
        strip_identity_coercions(returned.expression())
    else {
        panic!("the returned operand should be one enum construction");
    };
    construction
}

fn match_statement(function: &HIRFunction) -> &lace_sema::HIRMatchStatement {
    function
        .body()
        .statements()
        .iter()
        .find_map(|statement| match statement {
            HIRStatement::Match(matched) => Some(matched),
            _ => None,
        })
        .expect("the fixture function should retain one match statement")
}

fn only_payload_binding(pattern: &HIRMatchPattern) -> &lace_sema::HIRLocalBinding {
    let HIRMatchPattern::EnumCase { payload, .. } = pattern else {
        panic!("the arm should retain one exact case pattern");
    };
    let [HIREnumCasePayloadPattern::Binding(binding)] = payload.as_ref() else {
        panic!("the exact pattern should retain one payload binding");
    };
    binding.binding()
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

fn assert_label_text(label: &Label, source: &str, expected: &str) {
    let start = label.span().start().offset();
    let end = label.span().end().offset();
    assert_eq!(&source[start..end], expected);
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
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
