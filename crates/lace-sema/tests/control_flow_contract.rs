//! Public checked-HIR contracts for function completion and structural flow.
//!
//! Semantic checking, rather than lowering, decides whether execution may
//! continue to the next statement or closing brace. The resulting summaries
//! retain resolved transfer targets, while function completion records the
//! distinct implicit Unit return supplied by a reachable closing brace.
//! Statement scraps remain visible HIR wrappers but compose flow in their
//! effective definition order.

use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::{
    check_module, check_module_with_scraps, CheckedProgram, HIRControlFlowSummary,
    HIRControlTransferKind, HIRDeclaration, HIRExpression, HIRFunction, HIRFunctionCompletion,
    HIRStatement, SemanticError,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    DeclarationSyntax, ModuleSyntax, ParsedStatementScrapReference, StatementSyntax,
};

#[test]
fn implicit_unit_completion_retains_its_origin_value_target_and_flow() {
    let source = "alias Done = Unit\n\
                  func finish() -> Done\n\
                  {\n\
                      ()\n\
                  }\n";
    let checked = check(source).expect("a Unit alias should admit closing-brace completion");
    let finish = function_named(&checked, "finish");
    let exit_target = finish.exit_target();

    let [statement] = finish.body().statements() else {
        panic!("the source Unit expression should remain the only body statement");
    };
    assert_normal_flow(statement.control_flow_summary());
    assert_normal_flow(finish.body().control_flow_summary());

    let HIRFunctionCompletion::ImplicitUnitReturn(completion) = finish.completion() else {
        panic!("a reachable Unit closing brace should retain implicit completion HIR");
    };
    let closing_brace = source
        .rfind('}')
        .expect("the fixture should contain its closing brace");
    assert_source_extent(completion.span(), closing_brace, 1);
    assert_eq!(completion.target(), exit_target);
    assert_single_return_transfer(completion.control_flow_summary(), exit_target);

    let HIRExpression::Unit(unit) = completion.expression() else {
        panic!("implicit completion should carry a direct canonical Unit value");
    };
    assert_eq!(unit.checked_type(), checked.types().unit());
    assert_source_extent(unit.span(), closing_brace, 1);
}

#[test]
fn explicit_return_uses_the_function_exit_and_makes_the_brace_unreachable() {
    let source = "func answer() -> Int32\n{\n    return 0\n}\n";
    let checked = check(source).expect("an explicit return should complete the function");
    let answer = function_named(&checked, "answer");
    let exit_target = answer.exit_target();
    let [statement @ HIRStatement::Return(returned)] = answer.body().statements() else {
        panic!("answer should retain its explicit return statement");
    };

    assert_eq!(returned.target(), exit_target);
    assert_single_return_transfer(statement.control_flow_summary(), exit_target);
    assert_single_return_transfer(answer.body().control_flow_summary(), exit_target);
    assert!(matches!(
        answer.completion(),
        HIRFunctionCompletion::ClosingBraceUnreachable
    ));

    let independent = check(source).expect("the same source should check independently");
    assert_ne!(
        exit_target,
        function_named(&independent, "answer").exit_target(),
        "control-transfer identities must include their semantic-program owner"
    );
}

#[test]
fn a_conditional_without_else_preserves_its_all_false_continuation() {
    let source = "func choose(condition: Bool) -> Int32 {\n\
                      if condition { return 1 }\n\
                      return 2\n\
                  }\n";
    let checked = check(source).expect("the final return should complete the all-false path");
    let choose = function_named(&checked, "choose");
    let [conditional @ HIRStatement::Conditional(_), returned @ HIRStatement::Return(_)] =
        choose.body().statements()
    else {
        panic!("choose should retain its conditional followed by the final return");
    };

    assert!(conditional.control_flow_summary().has_normal_continuation());
    assert_eq!(conditional.control_flow_summary().transfers().len(), 1);
    assert_single_return_transfer(returned.control_flow_summary(), choose.exit_target());
    assert_single_return_transfer(choose.body().control_flow_summary(), choose.exit_target());
}

#[test]
fn boolean_literal_values_do_not_prune_written_conditional_outcomes() {
    let checked = check(
        "func truth() -> Unit { if true { return } }\n\
         func falsehood() -> Unit { if false { return } }\n",
    )
    .expect("both literal conditions should retain structural true and false outcomes");

    for name in ["truth", "falsehood"] {
        let function = function_named(&checked, name);
        let [conditional @ HIRStatement::Conditional(_)] = function.body().statements() else {
            panic!("{name} should retain its source-written conditional");
        };

        assert!(
            conditional.control_flow_summary().has_normal_continuation(),
            "the omitted else contributes a structural all-false path even for `{name}`"
        );
        let [transfer] = conditional.control_flow_summary().transfers() else {
            panic!("{name} should retain the written true-path return outcome");
        };
        assert_eq!(transfer.kind(), HIRControlTransferKind::Return);
        assert_eq!(transfer.target(), function.exit_target());
        assert!(!conditional
            .control_flow_summary()
            .has_untargeted_noncontinuation());
        assert!(matches!(
            function.completion(),
            HIRFunctionCompletion::ImplicitUnitReturn(_)
        ));
    }
}

#[test]
fn a_final_else_with_only_returning_arms_makes_the_closing_brace_unreachable() {
    let checked = check(
        "func choose(condition: Bool) -> Int32 {\n\
             if condition { return 1 } else { return 2 }\n\
         }\n",
    )
    .expect("both written outcomes should return");
    let choose = function_named(&checked, "choose");
    let [conditional @ HIRStatement::Conditional(_)] = choose.body().statements() else {
        panic!("choose should retain one structured conditional");
    };

    assert_single_return_transfer(conditional.control_flow_summary(), choose.exit_target());
    assert!(matches!(
        choose.completion(),
        HIRFunctionCompletion::ClosingBraceUnreachable
    ));
}

#[test]
fn an_all_returning_conditional_starts_one_unreachable_suffix() {
    let source = "func invalid(condition: Bool) -> Int32 {\n\
                      if condition { return 1 } else { return 2 }\n\
                      return 3\n\
                  }\n";
    let error = check(source).expect_err("the statement after an exhaustive return cannot run");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unreachable suffix should own one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "statement is unreachable");
    assert_eq!(
        diagnostic.primary().message(),
        "control cannot reach this statement"
    );
    let unreachable_return = source.rfind("return 3").unwrap();
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        unreachable_return
    );
}

#[test]
fn else_if_chains_join_returning_and_continuing_written_outcomes() {
    let checked = check(
        "func mixed(first: Bool, second: Bool) -> Unit {\n\
             if first { return }\n\
             else if second { () }\n\
             else { return }\n\
         }\n",
    )
    .expect("the continuing else-if arm should reach implicit Unit completion");
    let mixed = function_named(&checked, "mixed");
    let [conditional @ HIRStatement::Conditional(_)] = mixed.body().statements() else {
        panic!("mixed should retain one flattened conditional chain");
    };

    assert!(conditional.control_flow_summary().has_normal_continuation());
    assert_eq!(conditional.control_flow_summary().transfers().len(), 1);
    assert!(matches!(
        mixed.completion(),
        HIRFunctionCompletion::ImplicitUnitReturn(_)
    ));
}

#[test]
fn one_sided_return_reports_the_reachable_non_unit_closing_brace() {
    let source = "func incomplete(condition: Bool) -> Int32 {\n\
                      if condition { return 1 }\n\
                  }\n";
    let error = check(source).expect_err("the all-false path reaches a non-Unit closing brace");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable closing brace should produce one completion diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "function body may reach its closing brace without producing `Int32`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this closing brace is reachable"
    );
    assert_source_extent(diagnostic.primary().span(), source.rfind('}').unwrap(), 1);
}

#[test]
fn reachable_appended_scrap_definitions_compose_as_one_sequence() {
    let source = "func answer() -> Int32\n\
                  {\n\
                      <<answer body>>\n\
                  }\n\
                  <<answer body>>+=\n\
                      ()\n\
                  <<answer body>>+=\n\
                      return 0\n";
    let checked = check_with_scraps(source)
        .expect("reachable appended definitions should compose before function completion");
    let answer = function_named(&checked, "answer");
    let exit_target = answer.exit_target();
    let [wrapper @ HIRStatement::ScrapReference(reference)] = answer.body().statements() else {
        panic!("the source body should retain its statement-scrap wrapper");
    };
    let [continuing, returning] = reference.definition_bodies() else {
        panic!("the wrapper should retain both appending definitions in order");
    };

    assert_normal_flow(continuing.control_flow_summary());
    assert_single_return_transfer(returning.control_flow_summary(), exit_target);
    let [HIRStatement::Return(returned)] = returning.statements() else {
        panic!("the second definition should retain its return statement");
    };
    assert_eq!(returned.target(), exit_target);
    assert_single_return_transfer(wrapper.control_flow_summary(), exit_target);
    assert_single_return_transfer(answer.body().control_flow_summary(), exit_target);
    assert!(matches!(
        answer.completion(),
        HIRFunctionCompletion::ClosingBraceUnreachable
    ));
}

#[test]
fn reachable_non_unit_closing_braces_name_the_required_result_and_exact_brace() {
    let source = "func concrete() -> Int32\n\
                  {\n\
                  }\n\
                  func generic<T>() -> T\n\
                  {\n\
                  }\n";
    let error = check(source).expect_err("neither non-Unit result may complete implicitly");
    let [concrete, generic] = error.diagnostics() else {
        panic!("each reachable non-Unit closing brace should own one diagnostic");
    };

    assert_eq!(
        concrete.message(),
        "function body may reach its closing brace without producing `Int32`"
    );
    assert_eq!(
        concrete.primary().message(),
        "this closing brace is reachable"
    );
    let concrete_brace = source
        .find("}\nfunc generic")
        .expect("the concrete function should have a closing brace");
    assert_source_extent(concrete.primary().span(), concrete_brace, 1);

    assert_eq!(
        generic.message(),
        "function body may reach its closing brace without producing `T`"
    );
    assert_eq!(
        generic.primary().message(),
        "this closing brace is reachable"
    );
    let generic_brace = source
        .rfind('}')
        .expect("the generic function should have a closing brace");
    assert_source_extent(generic.primary().span(), generic_brace, 1);
}

#[test]
fn one_unreachable_suffix_diagnostic_does_not_suppress_later_name_errors() {
    let source = "func invalid() -> Int32\n\
                  {\n\
                      return 0\n\
                      return missing\n\
                      return also_missing\n\
                  }\n";
    let error = check(source).expect_err("the unreachable suffix and unknown names should fail");
    let messages = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.message())
        .collect::<Vec<_>>();

    assert_eq!(
        messages,
        [
            "statement is unreachable",
            "unknown name `missing`",
            "unknown name `also_missing`",
        ]
    );
    let unreachable = &error.diagnostics()[0];
    assert_eq!(
        unreachable.primary().message(),
        "control cannot reach this statement"
    );
    let first_unreachable = source
        .find("return missing")
        .expect("the fixture should contain its first unreachable statement");
    assert_eq!(
        unreachable.primary().span().start().offset(),
        first_unreachable
    );
    assert_eq!(
        error
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.message() == "statement is unreachable")
            .count(),
        1
    );
}

#[test]
fn an_unreachable_empty_scrap_reference_owns_the_suffix_diagnostic() {
    let source = "func invalid() -> Int32\n\
                  {\n\
                      return 0\n\
                      <<dead body>>\n\
                      return outer_missing\n\
                  }\n\
                  <<dead body>>=\n";
    let error = check_with_scraps(source)
        .expect_err("an unreachable scrap wrapper should fail even when it expands to nothing");
    let [unreachable, unknown] = error.diagnostics() else {
        panic!("the wrapper should own reachability while later source still checks");
    };

    assert_eq!(unreachable.message(), "statement is unreachable");
    assert_eq!(
        unreachable.primary().message(),
        "control cannot reach this statement"
    );
    let reference = source
        .find("<<dead body>>")
        .expect("the fixture should contain its scrap reference");
    assert_source_extent(
        unreachable.primary().span(),
        reference,
        "<<dead body>>".len(),
    );
    assert_eq!(unknown.message(), "unknown name `outer_missing`");
}

#[test]
fn unreachable_scrap_definitions_still_check_without_restarting_the_suffix() {
    let source = "func invalid() -> Int32\n\
                  {\n\
                      return 0\n\
                      <<dead body>>\n\
                      return outer_missing\n\
                  }\n\
                  <<dead body>>=\n\
                      return inner_missing\n";
    let error = check_with_scraps(source)
        .expect_err("unreachable definitions and later outer source should still be checked");
    let messages = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.message())
        .collect::<Vec<_>>();

    assert_eq!(
        messages,
        [
            "statement is unreachable",
            "unknown name `inner_missing`",
            "unknown name `outer_missing`",
        ]
    );
    let reference = source
        .find("<<dead body>>")
        .expect("the fixture should contain its scrap reference");
    assert_source_extent(
        error.diagnostics()[0].primary().span(),
        reference,
        "<<dead body>>".len(),
    );
    assert_eq!(
        error
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.message() == "statement is unreachable")
            .count(),
        1
    );
}

fn assert_normal_flow(summary: &HIRControlFlowSummary) {
    assert!(summary.has_normal_continuation());
    assert!(summary.transfers().is_empty());
    assert!(!summary.has_untargeted_noncontinuation());
}

fn assert_single_return_transfer(
    summary: &HIRControlFlowSummary,
    expected_target: lace_sema::HIRControlTransferTargetID,
) {
    assert!(!summary.has_normal_continuation());
    assert!(!summary.has_untargeted_noncontinuation());
    let [transfer] = summary.transfers() else {
        panic!("the summary should retain one explicit transfer");
    };
    assert_eq!(transfer.kind(), HIRControlTransferKind::Return);
    assert_eq!(transfer.target(), expected_target);
}

fn check(source: &str) -> Result<CheckedProgram, SemanticError> {
    check_module(&parse_module(source))
}

fn check_with_scraps(source: &str) -> Result<CheckedProgram, SemanticError> {
    let parsed = parse_source_with_scraps(source);
    check_module_with_scraps(0, &parsed.module, &[], &parsed.statement_scraps)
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
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn assert_source_extent(span: Span, expected_start: usize, expected_length: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_length);
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("control-flow-contract.lace", source);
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

struct ParsedSourceWithScraps {
    module: ModuleSyntax,
    statement_scraps: Vec<ParsedStatementScrapReference>,
}

fn parse_source_with_scraps(source: &str) -> ParsedSourceWithScraps {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("control-flow-scrap-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain a module chunk");
    let graph =
        lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
            .expect("the fixture scraps should resolve");
    let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the module chunk should parse");
    let mut statement_scraps = Vec::new();

    for declaration in module.declarations() {
        let DeclarationSyntax::Function(function) = declaration else {
            continue;
        };
        for statement in function.body().statements() {
            let StatementSyntax::ScrapReference(reference) = statement else {
                continue;
            };
            statement_scraps.push(
                lace_syntax::parse_resolved_statement_scrap_reference(
                    std::slice::from_ref(&lexed),
                    &graph,
                    0,
                    reference,
                )
                .expect("the statement scrap reference should parse"),
            );
        }
    }

    ParsedSourceWithScraps {
        module,
        statement_scraps,
    }
}
