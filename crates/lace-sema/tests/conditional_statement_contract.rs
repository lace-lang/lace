//! Public checked-HIR contracts for statement conditionals.
//!
//! A checked conditional is one structured statement with ordered conditional
//! arms and an optional final else block. Each condition is an ordinary HIR
//! expression coerced to the program's canonical `Bool`, so the selected
//! convertibility evidence remains available to downstream phases. Arm bodies
//! remain source-ordered blocks, while their joined flow belongs to the
//! conditional statement as a whole.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, CheckedProgram, HIRBindingPattern, HIRDeclaration, HIRExpression, HIRFunction,
    HIRFunctionCompletion, HIRStatement, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn a_generic_conditional_checks_once_and_retains_both_returning_paths() {
    let source = "func choose<T>(condition: Bool, left: T, right: T) -> T {\n\
                      if condition { return left } else { return right }\n\
                  }\n\
                  func choose_bool(condition: Bool) -> Bool {\n\
                      return choose<Bool>(condition, true, false)\n\
                  }\n\
                  func choose_int(condition: Bool) -> Int32 {\n\
                      return choose<Int32>(condition, 1, 2)\n\
                  }\n";
    let checked = check(source);
    let choose = function_named(&checked, "choose");
    let [HIRStatement::Conditional(conditional)] = choose.body().statements() else {
        panic!("choose<T> should retain one structured conditional statement");
    };
    let [arm] = conditional.arms() else {
        panic!("a direct if/else should retain one condition-bearing arm");
    };
    let final_else = conditional
        .else_block()
        .expect("a written final else should remain explicit in checked HIR");

    assert_identity_bool_condition(&checked, arm.condition(), "condition");
    assert_single_return(arm.body());
    assert_single_return(final_else);
    assert!(!conditional.control_flow_summary().has_normal_continuation());
    assert_eq!(conditional.control_flow_summary().transfers().len(), 1);
    assert!(matches!(
        choose.completion(),
        HIRFunctionCompletion::ClosingBraceUnreachable
    ));

    let if_start = source.find("if condition").unwrap();
    let else_spelling = "else { return right }";
    let else_end = source.find(else_spelling).unwrap() + else_spelling.len();
    assert_source_extent(conditional.span(), if_start, else_end - if_start);
}

#[test]
fn else_if_conditions_and_bodies_remain_in_source_order_with_bool_evidence() {
    let source = "func classify(first: Bool, second: Bool) -> Int32 {\n\
                      if first { return 1 }\n\
                      else if second { return 2 }\n\
                      else { return 3 }\n\
                  }\n";
    let checked = check(source);
    let classify = function_named(&checked, "classify");
    let [HIRStatement::Conditional(conditional)] = classify.body().statements() else {
        panic!("the source chain should become one flattened HIR conditional");
    };
    let [first, second] = conditional.arms() else {
        panic!("the leading if and else-if should become two ordered arms");
    };

    assert_identity_bool_condition(&checked, first.condition(), "first");
    assert_identity_bool_condition(&checked, second.condition(), "second");
    assert!(first.span().start().offset() < second.span().start().offset());
    assert!(first.body().span().end().offset() < second.body().span().start().offset());
    assert_single_return(first.body());
    assert_single_return(second.body());
    assert_single_return(
        conditional
            .else_block()
            .expect("the final else should remain distinct from condition-bearing arms"),
    );
}

#[test]
fn sibling_arm_locals_receive_distinct_function_owned_identities() {
    let checked = check(
        "func choose(condition: Bool) -> Int32 {\n\
             if condition {\n\
                 let value: Int32 = 1\n\
                 return value\n\
             } else {\n\
                 let value: Int32 = 2\n\
                 return value\n\
             }\n\
         }\n",
    );
    let choose = function_named(&checked, "choose");
    let [HIRStatement::Conditional(conditional)] = choose.body().statements() else {
        panic!("choose should retain one structured conditional");
    };
    let [arm] = conditional.arms() else {
        panic!("a direct if/else should retain one condition-bearing arm");
    };
    let [HIRStatement::Binding(true_binding), HIRStatement::Return(_)] = arm.body().statements()
    else {
        panic!("the true arm should bind and return its local");
    };
    let [HIRStatement::Binding(false_binding), HIRStatement::Return(_)] = conditional
        .else_block()
        .expect("the fixture should retain its final else")
        .statements()
    else {
        panic!("the false arm should bind and return its local");
    };
    let HIRBindingPattern::Named(true_local) = true_binding.pattern() else {
        panic!("the true-arm binding should retain one named local");
    };
    let HIRBindingPattern::Named(false_local) = false_binding.pattern() else {
        panic!("the false-arm binding should retain one named local");
    };

    assert_eq!(true_local.id().owner(), choose.declaration());
    assert_eq!(false_local.id().owner(), choose.declaration());
    assert_ne!(true_local.id(), false_local.id());
    assert_eq!(true_local.id().ordinal(), 0);
    assert_eq!(false_local.id().ordinal(), 1);
}

#[test]
fn a_non_bool_condition_is_diagnosed_at_the_condition_expression() {
    let source = "func invalid(value: Int32) -> Unit { if value {} }\n";
    let error = check_module(&parse_module(source))
        .expect_err("an Int32 expression is not an admissible Bool condition");
    let [diagnostic] = error.diagnostics() else {
        panic!("one invalid condition should produce one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "expected `Bool`, found `Int32`");
    assert_eq!(
        diagnostic.primary().message(),
        "expression has the wrong type"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("value").unwrap(),
        "value".len(),
    );
}

#[test]
fn independent_conditional_arms_continue_checking_after_an_earlier_error() {
    let source = "func invalid(first: Bool, second: Bool) -> Unit {\n\
                      if first { let _ = missing_first }\n\
                      else if second { let _ = missing_second }\n\
                      else { let _ = missing_else }\n\
                  }\n";
    let error = check_module(&parse_module(source))
        .expect_err("every independently invalid arm should be diagnosed");
    let messages = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.message())
        .collect::<Vec<_>>();

    assert_eq!(
        messages,
        [
            "unknown name `missing_first`",
            "unknown name `missing_second`",
            "unknown name `missing_else`",
        ]
    );
}

fn assert_identity_bool_condition(
    checked: &CheckedProgram,
    condition: &HIRExpression,
    expected_parameter: &str,
) {
    let HIRExpression::Coercion(coercion) = condition else {
        panic!("a checked condition should retain its conversion to canonical Bool");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("an already-Bool parameter should retain identity evidence");
    };
    assert_eq!(identity.type_term(), checked.types().bool_type());
    assert_eq!(coercion.checked_type(), checked.types().bool_type());
    let HIRExpression::ParameterReference(parameter) = coercion.operand() else {
        panic!("the tested condition should still name its source parameter");
    };
    assert_eq!(parameter.name(), expected_parameter);
}

fn assert_single_return(block: &lace_sema::HIRBlock) {
    let [HIRStatement::Return(_)] = block.statements() else {
        panic!("the tested conditional arm should contain one return");
    };
}

fn function_named<'program>(
    checked: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    checked.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Generic(generic) if generic.name() == expected_name => {
                let HIRDeclaration::Function(function) = generic.inner_declaration() else {
                    panic!("the generic wrapper should contain its checked function");
                };
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn check(source: &str) -> CheckedProgram {
    check_module(&parse_module(source)).expect("the conditional semantic contract should check")
}

fn assert_source_extent(span: Span, expected_start: usize, expected_length: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_length);
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("conditional-semantic-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
