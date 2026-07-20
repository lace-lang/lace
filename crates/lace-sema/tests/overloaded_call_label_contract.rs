//! Black-box contracts for labels across overload and generic selection.
//!
//! An overloaded named call contributes one ordered label vector before any
//! candidate opens inference, prepares conversions, or searches for conformance
//! evidence. Exact label compatibility is a viability condition: it can reject
//! a declaration, but it contributes no quality that could rank two viable
//! declarations. The selected HIR call therefore retains the exact declaration
//! and label-free positional operands produced by the ordinary overload path.
//!
//! Operator notation deliberately uses the complementary policy. Its left and
//! right positions satisfy operand labels implicitly, so external labels neither
//! reject nor rank operator candidates. Two operator implementations that differ
//! only in labels remain equally viable and ambiguous regardless of declaration
//! order.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, CompileTimeNormalForm, ConformanceEvidence, HIRCallExpression,
    HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement, SemanticError,
    TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

// ## Label Viability Selects Named Overloads
//
// Label-only overloads have identical runtime parameter and result types. An
// exact label vector is therefore the sole viability distinction, and reversing
// source declarations cannot change the stable declaration retained by HIR.
//

#[test]
fn exact_labels_select_an_ordinary_overload_in_both_declaration_orders() {
    for declarations in [
        "func choose(left value: Int32) -> Int32 { return value }\n\
         func choose(right value: Int32) -> Int32 { return value }\n",
        "func choose(right value: Int32) -> Int32 { return value }\n\
         func choose(left value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(right: value) }}\n"
        ));
        let caller = function_named(&checked, "caller");
        let call = returned_call(caller);
        let selected = ordinary_function_with_labels(&checked, "choose", &[Some("right")]);

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(call.checked_type(), checked.types().int32());
        assert_parameter_arguments(call, caller);
    }
}

// ## Generic Selection Carries Labels Into Specialization
//
// Inferred and explicit applications consume the same candidate-independent
// label evidence. Once `to` selects one generic declaration, both routes commit
// the same canonical `Int32` specialization instead of publishing speculative
// frames for the label-incompatible overload.
//

#[test]
fn inferred_and_explicit_labeled_calls_select_one_generic_specialization() {
    for declarations in [
        "func choose<T>(from value: T) -> T { return value }\n\
         func choose<T>(to value: T) -> T { return value }\n",
        "func choose<T>(to value: T) -> T { return value }\n\
         func choose<T>(from value: T) -> T { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}\
             func inferred(value: Int32) -> Int32 {{ return choose(to: value) }}\n\
             func explicit(value: Int32) -> Int32 {{ return choose<Int32>(to: value) }}\n"
        ));
        let inferred_owner = function_named(&checked, "inferred");
        let explicit_owner = function_named(&checked, "explicit");
        let inferred = returned_call(inferred_owner);
        let explicit = returned_call(explicit_owner);
        let selected = generic_function_with_labels(&checked, "choose", &[Some("to")]);
        let frame = selected_frame(&checked, inferred);

        assert_eq!(inferred.callee(), explicit.callee());
        assert_eq!(
            inferred.callee().content(),
            inner_function(selected).declaration_content()
        );
        assert_eq!(frame.generic(), Some(selected.declaration()));
        assert_concrete_int32_type_argument(&checked, frame.arguments());
        assert_parameter_arguments(inferred, inferred_owner);
        assert_parameter_arguments(explicit, explicit_owner);
    }
}

#[test]
fn a_labeled_constrained_call_retains_its_selected_conformance_evidence() {
    let checked = check(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func retain<T: Marker>(using value: T) -> T { return value }\n\
         func retain<T: Type>(without value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return retain(using: value) }\n",
    );
    let caller = function_named(&checked, "caller");
    let call = returned_call(caller);
    let selected = generic_function_with_labels(&checked, "retain", &[Some("using")]);
    let frame = selected_frame(&checked, call);
    let [ConformanceEvidence::Concrete(witness)] = call.evidence_arguments() else {
        panic!("the selected constrained overload should retain one concrete witness");
    };

    assert_eq!(
        call.callee().content(),
        inner_function(selected).declaration_content()
    );
    assert_eq!(frame.generic(), Some(selected.declaration()));
    assert_concrete_int32_type_argument(&checked, frame.arguments());
    assert_eq!(frame.evidence(), call.evidence_arguments());
    assert!(checked.protocols().witness(*witness).is_some());
    assert_eq!(checked.protocols().witness_count(), 1);
    assert_parameter_arguments(call, caller);
}

#[test]
fn a_label_rejected_constrained_candidate_publishes_no_evidence_or_frame() {
    for declarations in [
        "func retain<T: Marker>(using value: T) -> T { return value }\n\
         func retain<T: Type>(without value: T) -> T { return value }\n",
        "func retain<T: Type>(without value: T) -> T { return value }\n\
         func retain<T: Marker>(using value: T) -> T { return value }\n",
    ] {
        let checked = check(&format!(
            "interface Marker {{}}\n\
             implement Marker for Int32 {{}}\n\
             {declarations}\
             func caller(value: Int32) -> Int32 {{ return retain(without: value) }}\n"
        ));
        let caller = function_named(&checked, "caller");
        let call = returned_call(caller);
        let selected = generic_function_with_labels(&checked, "retain", &[Some("without")]);
        let frame = selected_frame(&checked, call);

        assert_eq!(
            call.callee().content(),
            inner_function(selected).declaration_content()
        );
        assert_eq!(frame.generic(), Some(selected.declaration()));
        assert!(call.evidence_arguments().is_empty());
        assert_eq!(checked.protocols().witness_count(), 0);
        assert_eq!(
            checked.declarations().substitution_environment_count(),
            4,
            "declaration contexts plus the selected specialization must exclude a rejected frame",
        );
        assert_parameter_arguments(call, caller);
    }
}

// ## Candidate Rejections Aggregate At The Call
//
// One malformed label vector may fail candidates for different reasons. The
// call emits one deterministic no-applicable-overload diagnostic, while each
// declaration label explains its own mismatch. Candidate order changes source
// positions but not either explanation or the call-wide classification.
//

#[test]
fn label_mismatches_aggregate_once_in_both_declaration_orders() {
    for declarations in [
        "func choose(from value: Int32) -> Int32 { return value }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(from value: Int32) -> Int32 { return value }\n",
    ] {
        let text = format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(using: value) }}\n"
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        let call_text = "choose(using: value)";
        let call_start = text
            .rfind(call_text)
            .expect("the fixture should contain its malformed call");

        assert_error_diagnostic(
            diagnostic,
            "no overload of `choose` accepts these arguments",
            "call has no applicable declaration",
        );
        assert_label_source(diagnostic.primary(), &text, call_start, call_text);
        let [_, _] = diagnostic.secondary_labels() else {
            panic!("each of the two candidates should explain its label mismatch");
        };
        assert_candidate_diagnostic(
            diagnostic,
            &text,
            "func choose(from",
            "choose",
            "candidate argument 1 requires label `from`, but `using` was written",
        );
        assert_candidate_diagnostic(
            diagnostic,
            &text,
            "func choose(value",
            "choose",
            "candidate argument 1 is positional, but label `using` was written",
        );
        assert!(
            diagnostic.notes().is_empty(),
            "label viability contributes no ranking evidence or ambiguity notes"
        );
    }
}

// A compatible vector advances to type checking as the complete viable
// inventory. A later type rejection therefore explains only that declaration;
// the discarded label mismatch cannot reappear as a competing diagnostic.
//

#[test]
fn mismatching_candidates_disappear_after_one_label_vector_matches() {
    for declarations in [
        "func choose(from value: Int32) -> Int32 { return value }\n\
         func choose(to value: Bool) -> Bool { return value }\n",
        "func choose(to value: Bool) -> Bool { return value }\n\
         func choose(from value: Int32) -> Int32 { return value }\n",
    ] {
        let text = format!(
            "{declarations}func caller(value: Int32) -> Bool {{ return choose(to: value) }}\n"
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);

        assert_error_diagnostic(
            diagnostic,
            "no overload of `choose` accepts these arguments",
            "call has no applicable declaration",
        );
        let [rejection] = diagnostic.secondary_labels() else {
            panic!("only the label-compatible candidate should reach type checking");
        };
        assert_eq!(
            rejection.message(),
            "argument 1 `Int32` is not convertible to `Bool`"
        );
        assert_candidate_diagnostic(
            diagnostic,
            &text,
            "func choose(to",
            "choose",
            "argument 1 `Int32` is not convertible to `Bool`",
        );
        let rejected_name = text
            .find("func choose(from")
            .expect("the fixture should contain its label-incompatible candidate")
            + "func ".len();
        assert_ne!(rejection.span().start().offset(), rejected_name);
    }
}

// Duplicate labels belong to the written call rather than any declaration.
// Even an overload set therefore reports the repeated token once, before
// candidate matching could multiply the defect.
//

#[test]
fn duplicate_labels_are_rejected_once_before_overload_matching() {
    let text = "func choose(in value: Int32) -> Int32 { return value }\n\
                func choose(in value: Bool) -> Bool { return value }\n\
                func caller(value: Int32) -> Int32 { return choose(in: value, in: value) }\n";
    let error = check_error(text);
    let diagnostic = only_diagnostic(&error);
    let call_start = text
        .rfind("choose(in: value, in: value)")
        .expect("the fixture should contain its duplicate-labeled call");
    let first_label_start = call_start + "choose(".len();
    let repeated_label_start = call_start + "choose(in: value, ".len();

    assert_error_diagnostic(
        diagnostic,
        "duplicate written label `in`",
        "this label is written more than once",
    );
    assert_label_source(diagnostic.primary(), text, repeated_label_start, "in");
    let [first] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the first written label");
    };
    assert_eq!(first.message(), "first written here");
    assert_label_source(first, text, first_label_start, "in");
}

// ## Unlabeled Calls Preserve Existing Evidence
//
// Introducing label vectors does not reinterpret a call that writes and expects
// no labels. Runtime types continue to select ordinary overloads, and inferred
// generic calls continue to publish their canonical specialization frame.
//

#[test]
fn unlabeled_ordinary_and_generic_calls_keep_their_existing_meaning() {
    let checked = check(
        "func choose(value: Type) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func ordinary(value: Int32) -> Int32 { return choose(value) }\n\
         func generic(value: Int32) -> Int32 { return identity(value) }\n",
    );
    let ordinary_owner = function_named(&checked, "ordinary");
    let ordinary = returned_call(ordinary_owner);
    let ordinary_selected =
        ordinary_function_with_parameter_type(&checked, "choose", checked.types().int32());
    let generic_owner = function_named(&checked, "generic");
    let generic = returned_call(generic_owner);
    let generic_selected = generic_function_with_labels(&checked, "identity", &[None]);
    let frame = selected_frame(&checked, generic);

    assert_eq!(ordinary.callee(), ordinary_selected.declaration());
    assert_eq!(
        generic.callee().content(),
        inner_function(generic_selected).declaration_content()
    );
    assert_concrete_int32_type_argument(&checked, frame.arguments());
    assert_parameter_arguments(ordinary, ordinary_owner);
    assert_parameter_arguments(generic, generic_owner);
}

// ## Operator Positions Waive Labels
//
// Infix syntax supplies exactly two positional operands. A unique labeled
// implementation remains callable and retains its source labels on the selected
// declaration, but those labels disappear from the HIR operand vector.
//

#[test]
fn operator_notation_implicitly_satisfies_external_operand_labels() {
    let text = "precedence Choice {}\n\
                infix operator <+> : Choice\n\
                infix func <+>(left lhs: Int32, right rhs: Int32) -> Int32 { return lhs }\n\
                func caller(lhs: Int32, rhs: Int32) -> Int32 { return lhs <+> rhs }\n";
    let checked = check(text);
    let caller = function_named(&checked, "caller");
    let call = returned_call(caller);
    let selected = ordinary_function_with_labels(&checked, "<+>", &[Some("left"), Some("right")]);
    let operator_start = text
        .rfind("lhs <+> rhs")
        .expect("the fixture should contain its operator application")
        + "lhs ".len();

    assert_eq!(call.callee(), selected.declaration());
    assert_eq!(call.call_site().spelling(), "<+>");
    assert!(call.call_site().operator_declaration().is_some());
    assert_eq!(
        call.call_site().source_span().start().offset(),
        operator_start
    );
    assert_eq!(call.call_site().source_span().len(), "<+>".len());
    assert_parameter_arguments(call, caller);
}

#[test]
fn label_only_operator_overloads_are_ambiguous_in_both_declaration_orders() {
    for declarations in [
        "infix func <+>(left lhs: Int32, right rhs: Int32) -> Int32 { return lhs }\n\
         infix func <+>(first lhs: Int32, second rhs: Int32) -> Int32 { return lhs }\n",
        "infix func <+>(first lhs: Int32, second rhs: Int32) -> Int32 { return lhs }\n\
         infix func <+>(left lhs: Int32, right rhs: Int32) -> Int32 { return lhs }\n",
    ] {
        let text = format!(
            "precedence Choice {{}}\n\
             infix operator <+> : Choice\n\
             {declarations}\
             func caller(lhs: Int32, rhs: Int32) -> Int32 {{ return lhs <+> rhs }}\n"
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        let application_text = "lhs <+> rhs";
        let application_start = text
            .rfind(application_text)
            .expect("the fixture should contain its ambiguous operator application");

        assert_error_diagnostic(
            diagnostic,
            "call to `<+>` is ambiguous",
            "more than one declaration accepts these arguments",
        );
        assert_label_source(
            diagnostic.primary(),
            &text,
            application_start,
            application_text,
        );
        let [_, _] = diagnostic.secondary_labels() else {
            panic!("both label-only operator overloads should remain viable");
        };
        assert_candidate_diagnostic(
            diagnostic,
            &text,
            "infix func <+>(left",
            "<+>",
            "viable candidate declared here",
        );
        assert_candidate_diagnostic(
            diagnostic,
            &text,
            "infix func <+>(first",
            "<+>",
            "viable candidate declared here",
        );
        let [ordering, first_candidate, second_candidate] = diagnostic.notes() else {
            panic!("ambiguity should retain its ordering rule and both evidence vectors");
        };
        assert_eq!(
            ordering.message(),
            "no candidate is better on every available conversion criterion"
        );
        for candidate in [first_candidate, second_candidate] {
            assert!(candidate.message().ends_with(
                "argument 1 uses identity; argument 2 uses identity; result uses identity"
            ));
        }
    }
}

// ## Label Filtering Precedes Generic Inference
//
// The `other` candidate has a generic parameter with no argument or result
// evidence. Reaching its inference transaction would make the call
// underconstrained. The keyword-shaped `in` label instead selects the ordinary
// declaration before that transaction exists, in either declaration order.
//

#[test]
fn a_label_rejected_uninferable_generic_cannot_mask_an_ordinary_winner() {
    for declarations in [
        "func choose<N: Int32>(other value: Int32) -> Int32 { return value }\n\
         func choose(in value: Int32) -> Int32 { return value }\n",
        "func choose(in value: Int32) -> Int32 { return value }\n\
         func choose<N: Int32>(other value: Int32) -> Int32 { return value }\n",
    ] {
        let checked = check(&format!(
            "{declarations}func caller(value: Int32) -> Int32 {{ return choose(in: value) }}\n"
        ));
        let caller = function_named(&checked, "caller");
        let call = returned_call(caller);
        let selected = ordinary_function_with_labels(&checked, "choose", &[Some("in")]);

        assert_eq!(call.callee(), selected.declaration());
        assert!(selected_frame(&checked, call).generic().is_none());
        assert_parameter_arguments(call, caller);
    }
}

// ## Singleton Generic Paths Retain Focused Label Semantics
//
// A one-candidate deferred call is still matched through the same preflight as
// an overload set. Successful inferred and explicit applications converge on
// one specialization, while a malformed label retains the focused token-level
// diagnostic of a unique nongeneric call.
//

#[test]
fn unique_inferred_and_explicit_generic_calls_share_label_matching() {
    let checked = check(
        "func identity<T>(in value: T) -> T { return value }\n\
         func inferred(value: Int32) -> Int32 { return identity(in: value) }\n\
         func explicit(value: Int32) -> Int32 { return identity<Int32>(in: value) }\n",
    );
    let inferred_owner = function_named(&checked, "inferred");
    let explicit_owner = function_named(&checked, "explicit");
    let inferred = returned_call(inferred_owner);
    let explicit = returned_call(explicit_owner);

    assert_eq!(inferred.callee(), explicit.callee());
    assert_concrete_int32_type_argument(&checked, selected_frame(&checked, inferred).arguments());
    assert_parameter_arguments(inferred, inferred_owner);
    assert_parameter_arguments(explicit, explicit_owner);

    for malformed_call in ["identity(wrong: value)", "identity<Int32>(wrong: value)"] {
        let text = format!(
            "func identity<T>(in value: T) -> T {{ return value }}\n\
             func caller(value: Int32) -> Int32 {{ return {malformed_call} }}\n"
        );
        let error = check_error(&text);
        let diagnostic = only_diagnostic(&error);
        let label_start = text
            .rfind("wrong")
            .expect("the fixture should contain its malformed label");

        assert_error_diagnostic(
            diagnostic,
            "unexpected argument label `wrong`",
            "this argument must use label `in`",
        );
        assert_label_source(diagnostic.primary(), &text, label_start, "wrong");
        assert!(diagnostic.secondary_labels().is_empty());
    }
}

// ## Nested Operator Context Uses The Same Ordinals
//
// A unique ordinary operator contextualizes a deferred operand before the
// general transactional selector runs. Its implicit positional match must still
// feed the left parameter type into the labeled inner call and preserve both
// selected declarations in canonical parameter order.
//

#[test]
fn a_unique_operator_contextualizes_a_deferred_labeled_operand() {
    let checked = check(
        "precedence Choice {}\n\
         infix operator <+> : Choice\n\
         infix func <+>(left lhs: Int32, right rhs: Int32) -> Int32 { return lhs }\n\
         func choose(from value: Int32) -> Int { return 0 }\n\
         func choose(from value: Int32) -> Int32 { return value }\n\
         func caller(lhs: Int32, rhs: Int32) -> Int32 { return choose(from: lhs) <+> rhs }\n",
    );
    let caller = function_named(&checked, "caller");
    let outer = returned_call(caller);
    let selected_operator =
        ordinary_function_with_labels(&checked, "<+>", &[Some("left"), Some("right")]);
    let HIRExpression::Call(inner) = strip_identity_coercions(&outer.arguments()[0]) else {
        panic!("the operator's left operand should retain the selected inner call");
    };
    let selected_inner =
        ordinary_function_with_return_type(&checked, "choose", checked.types().int32());

    assert_eq!(outer.callee(), selected_operator.declaration());
    assert_eq!(inner.callee(), selected_inner.declaration());
    assert_eq!(inner.arguments().len(), 1);
    assert_eq!(outer.arguments().len(), 2);
}

/// Checks one source fixture through the public kernel-only semantic boundary.
///
fn check(text: &str) -> CheckedProgram {
    check_module(&parse_module(text)).expect("the overloaded label fixture should check")
}

/// Returns the semantic failure produced by one invalid source fixture.
///
fn check_error(text: &str) -> SemanticError {
    check_module(&parse_module(text)).expect_err("the invalid overloaded call should be diagnosed")
}

/// Returns the only diagnostic from a fixture designed around one call defect.
///
fn only_diagnostic(error: &SemanticError) -> &Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one overloaded-call defect should produce one focused diagnostic");
    };

    diagnostic
}

/// Proves one error's stable severity and reader-facing explanation.
///
fn assert_error_diagnostic(diagnostic: &Diagnostic, message: &str, primary_message: &str) {
    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), primary_message);
}

/// Proves that one candidate explanation points at its exact declaration name.
///
fn assert_candidate_diagnostic(
    diagnostic: &Diagnostic,
    text: &str,
    declaration_anchor: &str,
    name: &str,
    expected_message: &str,
) {
    let declaration_start = text
        .find(declaration_anchor)
        .unwrap_or_else(|| panic!("the fixture should contain declaration `{declaration_anchor}`"));
    let expected_start = declaration_start
        + declaration_anchor
            .find(name)
            .expect("the declaration anchor should contain its function name");
    let label = diagnostic
        .secondary_labels()
        .iter()
        .find(|label| label.span().start().offset() == expected_start)
        .unwrap_or_else(|| panic!("the diagnostic should identify `{declaration_anchor}`"));

    assert_eq!(label.message(), expected_message);
    assert_label_source(label, text, expected_start, name);
}

/// Proves that one diagnostic label covers exactly the intended source text.
///
fn assert_label_source(label: &Label, text: &str, expected_start: usize, expected_text: &str) {
    let expected_end = expected_start + expected_text.len();

    assert_eq!(label.span().start().offset(), expected_start);
    assert_eq!(label.span().end().offset(), expected_end);
    assert_eq!(&text[expected_start..expected_end], expected_text);
}

/// Returns the unique ordinary source function with one name.
///
fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    let mut functions = ordinary_functions_named(program, expected_name).into_iter();
    let function = functions
        .next()
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"));
    assert!(
        functions.next().is_none(),
        "`{expected_name}` should identify one ordinary function"
    );

    function
}

/// Returns every ordinary source function with one overloaded name.
///
fn ordinary_functions_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> Vec<&'program HIRFunction> {
    program.modules()[0]
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

/// Selects one ordinary declaration by its complete external-label vector.
///
fn ordinary_function_with_labels<'program>(
    program: &'program CheckedProgram,
    name: &str,
    expected_labels: &[Option<&str>],
) -> &'program HIRFunction {
    let mut functions = ordinary_functions_named(program, name)
        .into_iter()
        .filter(|function| parameter_labels(function) == expected_labels);
    let selected = functions
        .next()
        .unwrap_or_else(|| panic!("`{name}` should have the requested label vector"));
    assert!(
        functions.next().is_none(),
        "the requested label vector should identify one `{name}` declaration"
    );

    selected
}

/// Selects one ordinary declaration by its sole checked parameter type.
///
fn ordinary_function_with_parameter_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    expected_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| {
            matches!(
                function.parameters(),
                [parameter] if parameter.checked_type() == expected_type
            )
        })
        .unwrap_or_else(|| panic!("`{name}` should have a parameter of the requested type"))
}

/// Selects one ordinary declaration by its checked result type.
///
fn ordinary_function_with_return_type<'program>(
    program: &'program CheckedProgram,
    name: &str,
    expected_type: lace_sema::CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(program, name)
        .into_iter()
        .find(|function| function.return_type() == expected_type)
        .unwrap_or_else(|| panic!("`{name}` should have the requested result type"))
}

/// Returns one ordinary function's external labels in parameter order.
///
fn parameter_labels(function: &HIRFunction) -> Vec<Option<&str>> {
    function
        .parameters()
        .iter()
        .map(|parameter| parameter.external_label().map(|label| label.spelling()))
        .collect()
}

/// Selects one generic declaration by its inner function's label vector.
///
fn generic_function_with_labels<'program>(
    program: &'program CheckedProgram,
    name: &str,
    expected_labels: &[Option<&str>],
) -> &'program HIRGenericDeclaration {
    let mut generics = program.modules()[0]
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Generic(generic) if generic.name() == name => Some(generic),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .filter(|generic| parameter_labels(inner_function(generic)) == expected_labels);
    let selected = generics
        .next()
        .unwrap_or_else(|| panic!("`{name}` should have the requested generic label vector"));
    assert!(
        generics.next().is_none(),
        "the requested label vector should identify one `{name}` generic declaration"
    );

    selected
}

/// Returns the function declaration wrapped by one generic declaration.
///
fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic declaration should wrap function content");
    };

    function
}

/// Returns the checked direct call in one function's sole return statement.
///
fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    let HIRExpression::Call(call) = strip_identity_coercions(statement.expression()) else {
        panic!("the function should return one checked direct call");
    };

    call
}

/// Proves that HIR operands retain the caller's parameter order without labels.
///
fn assert_parameter_arguments(call: &HIRCallExpression, caller: &HIRFunction) {
    assert_eq!(call.arguments().len(), caller.parameters().len());
    for (argument, parameter) in call.arguments().iter().zip(caller.parameters()) {
        let HIRExpression::ParameterReference(reference) = strip_identity_coercions(argument)
        else {
            panic!("each fixture operand should retain its caller parameter reference");
        };

        assert_eq!(reference.declaration(), parameter.declaration());
    }
}

/// Removes identity conversions introduced by contextual expression checking.
///
fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("the fixture should require only identity conversions");
        };

        assert_eq!(coercion.operand().checked_type(), identity.type_term());
        assert_eq!(coercion.checked_type(), identity.type_term());
        expression = coercion.operand();
    }

    expression
}

/// Returns the committed substitution frame selected by one generic call.
///
fn selected_frame<'program>(
    program: &'program CheckedProgram,
    call: &HIRCallExpression,
) -> &'program lace_sema::SubstitutionEnvironment {
    program
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected generic call should retain its substitution frame")
}

/// Proves that one selected specialization binds its type parameter to `Int32`.
///
fn assert_concrete_int32_type_argument(
    program: &CheckedProgram,
    arguments: &[CompileTimeNormalForm],
) {
    let [CompileTimeNormalForm::Concrete(argument)] = arguments else {
        panic!("the selected specialization should contain one concrete argument");
    };

    assert_eq!(
        argument.as_type_value(),
        Some(program.types().int32().type_id())
    );
}

/// Parses one focused source string through the public syntax boundary.
///
fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("overloaded-call-label-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span: Span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
