//! Public semantic contracts for infix operators elaborated as ordinary calls.
//!
//! Precedence association fixes an operator expression's tree before semantic
//! checking. Each application in that tree then contributes two positional
//! arguments and an expected result to the ordinary overload machinery. These
//! contracts protect both sides of that boundary: ordinary evidence chooses
//! the callable without source-order preference, while checked HIR retains the
//! exact declaration, conversions, conformance evidence, and operator
//! occurrence that justified the call.

#[path = "support/operator_metadata.rs"]
mod support;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_sema::{
    check_module, CheckedProgram, CheckedTypeTerm, ConformanceEvidence, HIRCallExpression,
    HIRCallSite, HIRDeclaration, HIRExpression, HIRFunction, HIRGenericDeclaration, HIRStatement,
    OperatorCallableRole, OperatorDeclarationID, SemanticFact, SemanticQuery,
    TypeConvertibilityWitness,
};
use lace_source::SourceManager;
use lace_syntax::OperatorFixity;

#[test]
fn operand_types_select_one_operator_overload_in_either_declaration_order() {
    for declarations in [
        "infix func +(left: Type, right: Type) -> Type { return left }\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        "infix func +(left: Int32, right: Int32) -> Int32 { return left }\n\
         infix func +(left: Type, right: Type) -> Type { return left }\n",
    ] {
        let text = operator_fixture(
            "+",
            declarations,
            "func caller(left: Int32, right: Int32) -> Int32 { return left + right }\n",
        );
        let checked = check(&text);
        let call = returned_call(function_named(&checked, "caller"));
        let selected = ordinary_operator_function(
            &checked,
            "+",
            &[checked.types().int32(), checked.types().int32()],
            checked.types().int32(),
        );

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(call.checked_type(), checked.types().int32());
        assert_identity_arguments(call, checked.types().int32());
        assert_operator_call_site(
            call.call_site(),
            operator_declaration(&checked, "+"),
            "+",
            operator_occurrence_offset(&text, "left + right", "+"),
        );
    }
}

#[test]
fn expected_result_selects_one_operator_overload_in_either_declaration_order() {
    for declarations in [
        "func type_value<T: Type>() -> Type { return T }\n\
         infix func +(left: Int32, right: Int32) -> Type { return type_value<Int32>() }\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
        "func type_value<T: Type>() -> Type { return T }\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n\
         infix func +(left: Int32, right: Int32) -> Type { return type_value<Int32>() }\n",
    ] {
        let text = operator_fixture(
            "+",
            declarations,
            "func caller(left: Int32, right: Int32) -> Int32 { return left + right }\n",
        );
        let checked = check(&text);
        let call = returned_call(function_named(&checked, "caller"));
        let selected = ordinary_operator_function(
            &checked,
            "+",
            &[checked.types().int32(), checked.types().int32()],
            checked.types().int32(),
        );

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(call.checked_type(), checked.types().int32());
        assert_identity_arguments(call, checked.types().int32());
    }
}

#[test]
fn a_generic_operator_retains_its_specialization_and_conformance_evidence() {
    let text = "precedence Addition {}\n\
                infix operator + : Addition\n\
                interface Marker {}\n\
                implement Marker for Int32 {}\n\
                infix func +<T: Marker>(left lhs: T, right rhs: T) -> T { return lhs }\n\
                func relay<U: Marker>(left: U, right: U) -> U { return left + right }\n\
                func caller(left: Int32, right: Int32) -> Int32 { return left + right }\n";
    let checked = check(text);
    let call = returned_call(function_named(&checked, "caller"));
    let relay = generic_named(&checked, "relay");
    let relay_call = returned_call(inner_function(relay));
    let generic = generic_named(&checked, "+");
    let selected_frame = checked
        .declarations()
        .substitution_environment(call.callee().substitutions())
        .expect("the selected generic operator should retain a specialization frame");
    let [ConformanceEvidence::Concrete(witness)] = call.evidence_arguments() else {
        panic!("the selected operator call should retain its concrete Marker evidence");
    };

    assert_eq!(selected_frame.generic(), Some(generic.declaration()));
    assert_eq!(selected_frame.evidence(), call.evidence_arguments());
    assert!(checked.protocols().witness(*witness).is_some());
    let [relay_requirement] = relay.requirements() else {
        panic!("relay should retain one abstract Marker requirement");
    };
    let [ConformanceEvidence::Abstract(forwarded)] = relay_call.evidence_arguments() else {
        panic!("the parametric operator call should forward abstract Marker evidence");
    };
    assert_eq!(*forwarded, relay_requirement.reference());
    let relay_frame = checked
        .declarations()
        .substitution_environment(relay_call.callee().substitutions())
        .expect("the parametric operator call should retain a specialization frame");
    assert_eq!(relay_frame.evidence(), relay_call.evidence_arguments());
    assert_eq!(
        specialized_parameter_labels(&checked, call),
        ["left", "right"]
    );
    assert_eq!(
        specialized_parameter_labels(&checked, relay_call),
        ["left", "right"]
    );
    assert_eq!(
        relay_call.call_site().operator_declaration(),
        Some(operator_declaration(&checked, "+"))
    );
    assert_identity_arguments(call, checked.types().int32());
    assert_operator_call_site(
        call.call_site(),
        operator_declaration(&checked, "+"),
        "+",
        operator_occurrence_offset(text, "left + right", "+"),
    );
}

/// Returns the labels retained by one selected specialized callable fact.
///
fn specialized_parameter_labels<'program>(
    checked: &'program CheckedProgram,
    call: &HIRCallExpression,
) -> Vec<&'program str> {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::CallableSignature(call.callee()))
        .expect("the selected generic operator should retain its specialized signature");
    let SemanticFact::CallableSignature(signature) = record.fact() else {
        panic!("the callable-signature query should retain its matching fact");
    };

    signature
        .parameters()
        .iter()
        .map(|parameter| {
            parameter
                .external_label()
                .expect("each generic operator operand should retain its source label")
        })
        .collect()
}

/// Returns the concrete function wrapped by one generic declaration.
fn inner_function(generic: &HIRGenericDeclaration) -> &HIRFunction {
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("the generic operator contract should wrap a function");
    };
    function
}

#[test]
fn parentheses_form_nested_ordinary_operator_calls_without_hir_grouping_nodes() {
    for (function_name, expression, nested_argument) in [
        ("left_grouped", "(left + middle) + right", 0),
        ("right_grouped", "left + (middle + right)", 1),
    ] {
        let text = operator_fixture(
            "+",
            "infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
            &format!(
                "func {function_name}(left: Int32, middle: Int32, right: Int32) -> Int32 {{\n\
                     return {expression}\n\
                 }}\n"
            ),
        );
        let checked = check(&text);
        let selected = ordinary_operator_function(
            &checked,
            "+",
            &[checked.types().int32(), checked.types().int32()],
            checked.types().int32(),
        );
        let outer = returned_call(function_named(&checked, function_name));
        let nested = expression_as_call(outer.arguments()[nested_argument].value());
        let operator = operator_declaration(&checked, "+");

        assert_eq!(outer.callee(), selected.declaration());
        assert_eq!(nested.callee(), selected.declaration());
        assert_eq!(outer.call_site().operator_declaration(), Some(operator));
        assert_eq!(nested.call_site().operator_declaration(), Some(operator));
        assert_eq!(outer.call_site().spelling(), "+");
        assert_eq!(nested.call_site().spelling(), "+");
    }
}

#[test]
fn a_concrete_implementation_member_joins_the_exact_operator_inventory() {
    let text = "precedence Addition {}\n\
                infix operator + : Addition\n\
                implement Int32 {\n\
                    infix func +(this, right: Int32) -> Int32 { return right }\n\
                }\n\
                func caller(left: Int32, right: Int32) -> Int32 { return left + right }\n";
    let checked = check(text);
    let call = returned_call(function_named(&checked, "caller"));
    let operator = operator_declaration(&checked, "+");
    let implementation_members = checked
        .operator_metadata()
        .callables(primary_closure(&checked), operator)
        .expect("the operator identity should resolve")
        .iter()
        .filter(|candidate| candidate.role() == OperatorCallableRole::ImplementationMember)
        .collect::<Vec<_>>();
    let [implementation] = implementation_members.as_slice() else {
        panic!("the concrete implementation should contribute one operator function");
    };

    assert_eq!(call.callee(), implementation.exposed_declaration());
    assert_eq!(call.call_site().operator_declaration(), Some(operator));
    assert_identity_arguments(call, checked.types().int32());
}

/// Builds the provider metadata shared by compact single-operator fixtures.
fn operator_fixture(operator: &str, declarations: &str, use_site: &str) -> String {
    format!(
        "precedence OperatorPrecedence {{}}\n\
         infix operator {operator} : OperatorPrecedence\n\
         {declarations}{use_site}"
    )
}

/// Checks one complete module through the public kernel-only semantic seam.
fn check(text: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let module = support::parse_module(&mut sources, "operator-call-contract.lace", text);

    check_module(KernelSyntaxInput::new(kernel.module()), &module)
        .expect("the operator call fixture should check")
}

/// Returns the one ordinary source function with the requested name.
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

/// Returns the generic wrapper for the requested operator spelling.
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
        .unwrap_or_else(|| panic!("expected a generic function named `{name}`"))
}

/// Identifies one ordinary overload by its complete callable signature.
fn ordinary_operator_function<'program>(
    program: &'program CheckedProgram,
    name: &str,
    parameter_types: &[CheckedTypeTerm],
    result_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    let mut matches = program
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function)
                if function.name() == name
                    && function.return_type() == result_type
                    && function
                        .parameters()
                        .iter()
                        .map(|parameter| parameter.checked_type())
                        .eq(parameter_types.iter().copied()) =>
            {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        });
    let function = matches
        .next()
        .unwrap_or_else(|| panic!("expected an ordinary `{name}` overload with that signature"));
    assert!(
        matches.next().is_none(),
        "the requested operator signature should identify one declaration"
    );

    function
}

/// Returns the selected call beneath the return context's identity coercion.
fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the contract function should contain exactly one return statement");
    };

    expression_as_call(statement.expression())
}

/// Removes explicit coercion evidence to expose an ordinary checked call.
fn expression_as_call(expression: &HIRExpression) -> &HIRCallExpression {
    let expression = match expression {
        HIRExpression::Coercion(coercion) => coercion.operand(),
        expression => expression,
    };
    let HIRExpression::Call(call) = expression else {
        panic!("the checked expression should contain an ordinary call");
    };

    call
}

/// Proves that both positional operands retain ordinary identity evidence.
fn assert_identity_arguments(call: &HIRCallExpression, expected_type: CheckedTypeTerm) {
    let [left, right] = call.arguments() else {
        panic!("an infix operator call should retain exactly two operands");
    };
    for argument in [left, right] {
        let HIRExpression::Coercion(coercion) = argument.value() else {
            panic!("each checked operand should retain explicit conversion evidence");
        };
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("these same-typed operands should use identity conversion evidence");
        };
        assert_eq!(identity.type_term(), expected_type);
    }
}

/// Resolves the exact stable identity declared for one infix spelling.
fn operator_declaration(program: &CheckedProgram, spelling: &str) -> OperatorDeclarationID {
    program
        .operator_metadata()
        .operator_declared(primary_closure(program), OperatorFixity::Infix, spelling)
        .expect("the metadata query should belong to this checked program")
        .unwrap_or_else(|| panic!("the fixture should declare infix operator `{spelling}`"))
}

fn primary_closure(program: &CheckedProgram) -> lace_sema::ModuleProviderClosureID {
    program
        .provider_visibility_context(program.module_scope())
        .expect("the primary module scope owns one provider closure")
        .module_closure()
}

/// Checks the coherent source-facing provenance attached to an operator call.
fn assert_operator_call_site(
    call_site: &HIRCallSite,
    expected_operator: OperatorDeclarationID,
    expected_spelling: &str,
    expected_start: usize,
) {
    assert_eq!(call_site.operator_declaration(), Some(expected_operator));
    assert_eq!(call_site.spelling(), expected_spelling);
    assert_eq!(call_site.source_span().start().offset(), expected_start);
    assert_eq!(
        call_site.source_span().end().offset(),
        expected_start + expected_spelling.len()
    );
}

/// Finds the operator token at the selected expression's final source use.
fn operator_occurrence_offset(text: &str, expression: &str, operator: &str) -> usize {
    let expression_start = text
        .rfind(expression)
        .unwrap_or_else(|| panic!("the fixture should contain expression `{expression}`"));
    expression_start
        + expression
            .find(operator)
            .unwrap_or_else(|| panic!("the expression should contain operator `{operator}`"))
}
