//! Public checked-HIR contracts for condition-controlled `while` statements.
//!
//! Semantic checking retains a loop as structured condition/body HIR with one
//! stable function-owned target. The condition follows ordinary contextual
//! conversion to canonical `Bool`; the body has a nested lexical scope while
//! retaining access to writable outer locals. Flow remains conservative: every
//! normally evaluated condition may be false, even when its body returns.

use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::{
    check_module, check_module_with_scraps, CheckedProgram, HIRBindingPattern,
    HIRControlTransferKind, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement,
    TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ModuleSyntax, StatementSyntax};

#[test]
fn checked_while_retains_structure_target_bool_evidence_and_conservative_flow() {
    let source = "func choose(condition: Bool, value: Int32) -> Int32 {\n\
                      while condition { return value }\n\
                      return value\n\
                  }\n";
    let checked = check(source);
    let choose = function_named(&checked, "choose");
    let [HIRStatement::While(loop_statement), HIRStatement::Return(after_loop)] =
        choose.body().statements()
    else {
        panic!("choose should retain one loop followed by its conservative continuation");
    };

    assert_eq!(loop_statement.target().owner(), choose.declaration());
    assert_eq!(choose.exit_target().ordinal(), 0);
    assert_eq!(loop_statement.target().ordinal(), 1);
    assert_identity_bool_parameter(&checked, loop_statement.condition(), "condition");
    let [HIRStatement::Return(body_return)] = loop_statement.body().statements() else {
        panic!("the loop body should retain its direct return");
    };
    assert_eq!(body_return.target(), choose.exit_target());
    assert_eq!(after_loop.target(), choose.exit_target());

    let flow = loop_statement.control_flow_summary();
    assert!(flow.has_normal_continuation());
    assert!(!flow.has_untargeted_noncontinuation());
    let [transfer] = flow.transfers() else {
        panic!("the loop should retain its body's one return outcome");
    };
    assert_eq!(transfer.kind(), HIRControlTransferKind::Return);
    assert_eq!(transfer.target(), choose.exit_target());

    let loop_start = source.find("while condition").unwrap();
    let loop_text = "while condition { return value }";
    assert_source_extent(loop_statement.span(), loop_start, loop_text.len());
}

#[test]
fn while_body_scope_allows_outer_writes_and_shadowing_without_leaking() {
    let checked = check(
        "func update(condition: Bool, old: Int32, replacement: Int32) -> Int32 {\n\
             var current = old\n\
             while condition {\n\
                 let condition = false\n\
                 current = replacement\n\
             }\n\
             return current\n\
         }\n",
    );
    let update = function_named(&checked, "update");
    let [HIRStatement::Binding(outer), HIRStatement::While(loop_statement), HIRStatement::Return(returned)] =
        update.body().statements()
    else {
        panic!("update should retain its outer local, loop, and final return");
    };
    let HIRBindingPattern::Named(outer_local) = outer.pattern() else {
        panic!("current should be a named local");
    };
    let [HIRStatement::Binding(shadow), HIRStatement::Assignment(assignment)] =
        loop_statement.body().statements()
    else {
        panic!("the loop body should retain its shadow and outer assignment");
    };
    let HIRBindingPattern::Named(shadow_local) = shadow.pattern() else {
        panic!("the body condition shadow should be named");
    };
    let Some(destination) = assignment.destination().as_local() else {
        panic!("the loop assignment should still target an unprojected local");
    };

    assert_eq!(outer_local.id().ordinal(), 0);
    assert_eq!(shadow_local.id().ordinal(), 1);
    assert_ne!(outer_local.id(), shadow_local.id());
    assert_eq!(destination.binding(), outer_local.id());
    assert_identity_bool_parameter(&checked, loop_statement.condition(), "condition");
    assert_local_read(returned.expression(), outer_local.id());

    let source = "func invalid(condition: Bool, value: Int32) -> Int32 {\n\
                      while condition { let body_only = value }\n\
                      return body_only\n\
                  }\n";
    let error = check_module(&parse_module(source))
        .expect_err("a binding introduced in a loop body must not escape");
    let [diagnostic] = error.diagnostics() else {
        panic!("the escaping body name should produce one focused diagnostic");
    };
    assert_eq!(diagnostic.message(), "unknown name `body_only`");
    assert_source_extent(
        diagnostic.primary().span(),
        source.rfind("body_only").unwrap(),
        "body_only".len(),
    );
}

#[test]
fn a_non_bool_while_condition_is_diagnosed_at_the_condition_expression() {
    let source = "func invalid(value: Int32) -> Unit { while value {} }\n";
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
fn nested_loops_allocate_targets_in_effective_source_order() {
    let checked = check(
        "func nested(first: Bool, second: Bool) -> Unit {\n\
             while first { while second {} }\n\
             while second {}\n\
         }\n",
    );
    let nested = function_named(&checked, "nested");
    let [HIRStatement::While(outer), HIRStatement::While(later)] = nested.body().statements()
    else {
        panic!("the function should retain its two source loops");
    };
    let [HIRStatement::While(inner)] = outer.body().statements() else {
        panic!("the first loop should retain its nested loop");
    };

    assert_eq!(outer.target().ordinal(), 1);
    assert_eq!(inner.target().ordinal(), 2);
    assert_eq!(later.target().ordinal(), 3);
    for target in [outer.target(), inner.target(), later.target()] {
        assert_eq!(target.owner(), nested.declaration());
    }
}

#[test]
fn a_loop_inside_a_statement_scrap_follows_its_reference_site_target() {
    let source = "func nested(first: Bool, second: Bool) -> Unit {\n\
                      while first { <<nested loop>> }\n\
                  }\n\
                  <<nested loop>>=\n\
                      while second {}\n";
    let checked = check_with_scraps(source);
    let nested = function_named(&checked, "nested");
    let [HIRStatement::While(outer)] = nested.body().statements() else {
        panic!("nested should retain the outer source loop");
    };
    let [HIRStatement::ScrapReference(reference)] = outer.body().statements() else {
        panic!("the outer body should retain its statement-scrap wrapper");
    };
    let [definition] = reference.definition_bodies() else {
        panic!("the statement scrap should retain one definition body");
    };
    let [HIRStatement::While(inner)] = definition.statements() else {
        panic!("the scrap definition should retain its nested loop");
    };

    assert_eq!(outer.target().ordinal(), 1);
    assert_eq!(inner.target().ordinal(), 2);
    assert_eq!(outer.target().owner(), nested.declaration());
    assert_eq!(inner.target().owner(), nested.declaration());
}

#[test]
fn a_returning_body_does_not_eliminate_the_condition_false_completion() {
    let source = "func invalid(condition: Bool) -> Int32 {\n\
                      while condition { return 1 }\n\
                  }\n";
    let error =
        check_module(&parse_module(source)).expect_err("the loop condition may initially be false");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable closing brace should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "function body may reach its closing brace without producing `Int32`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this closing brace is reachable"
    );
}

fn assert_identity_bool_parameter(
    checked: &CheckedProgram,
    condition: &HIRExpression,
    expected_parameter: &str,
) {
    let HIRExpression::Coercion(coercion) = condition else {
        panic!("a loop condition should retain its conversion to canonical Bool");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("an already-Bool condition should retain identity evidence");
    };
    assert_eq!(identity.type_term(), checked.types().bool_type());
    let HIRExpression::ParameterReference(parameter) = coercion.operand() else {
        panic!("the tested condition should retain its source parameter");
    };
    assert_eq!(parameter.name(), expected_parameter);
}

fn assert_local_read(expression: &HIRExpression, expected: lace_sema::LocalBindingID) {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("the checked return should retain its identity conversion");
    };
    let HIRExpression::PlaceRead(read) = coercion.operand() else {
        panic!("the final return should read the outer local");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the final return should read an unprojected local");
    };
    assert_eq!(place.binding(), expected);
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
    check_module(&parse_module(source)).expect("the while semantic contract should check")
}

fn check_with_scraps(source: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("while-semantic-scrap-contract.lace", source);
    let source_file = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source_file
        .span(BytePosition::new(0), source_file.text().end_position())
        .expect("the complete fixture should form one source span");
    let lexed = lace_lex::lex_code_block(source_file, whole_file_span).expect("fixture should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain a module chunk");
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the fixture scrap should resolve");
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the module chunk should parse");
    let reference = module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            DeclarationSyntax::Function(function) if function.name().text() == "nested" => {
                let [StatementSyntax::While(loop_statement)] = function.body().statements() else {
                    panic!("nested should contain one source loop");
                };
                let [StatementSyntax::ScrapReference(reference)] =
                    loop_statement.body().statements()
                else {
                    panic!("the source loop should contain one statement scrap reference");
                };
                Some(reference)
            }
            _ => None,
        })
        .expect("the fixture should contain its loop scrap reference");
    let parsed_reference = lace_syntax::parse_resolved_statement_scrap_reference(
        std::slice::from_ref(&lexed),
        &graph,
        0,
        reference,
    )
    .expect("the nested-loop scrap definition should parse");

    check_module_with_scraps(0, &module, &[], std::slice::from_ref(&parsed_reference))
        .expect("the resolved scrap loop should pass semantic analysis")
}

fn assert_source_extent(span: Span, expected_start: usize, expected_length: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_length);
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("while-semantic-contract.lace", source);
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
