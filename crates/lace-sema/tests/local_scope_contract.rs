//! Public contracts for sequential local scope and diagnostic recovery.
//!
//! A function body presents one effective statement sequence even when a
//! literate scrap supplies some of those statements from distant source text.
//! Name lookup sees only the active prefix of that sequence: initializers use
//! the environment before their own binding, duplicate names are rejected
//! without replacing the first binding, and an otherwise-unknown use may point
//! forward to the later binding that would have covered it.
//!
//! These tests deliberately keep every scrap in one source document. They
//! specify lexical flow through definitions, not the independent
//! document-provenance rules that govern module-declaration visibility.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{StandardKernelEnvironment, StandardKernelModule};
use lace_literate::DocumentCodeBlock;
use lace_sema::{
    check_module, check_module_with_scraps, check_modules_with_scraps, CheckedProgram,
    HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, ModuleSyntaxInput, SemanticError,
};
use lace_source::{BytePosition, Span};
use lace_syntax::{
    DeclarationSyntax, ModuleSyntax, ParsedStatementScrapReference, StatementSyntax,
};

#[test]
fn a_body_local_may_shadow_its_parameter_without_changing_its_initializer() {
    let source = "func preserve(value: Int32) -> Int32 {\n\
                      let value = value\n\
                      return value\n\
                  }\n";

    let module = parse_module(source);
    check_module(module.kernel_input(), module.module())
        .expect("a function body is a nested scope relative to its parameters");
}

#[test]
fn nested_conditional_arms_see_outer_prefixes_and_may_shadow_them() {
    let source = "func choose(outer: Bool, inner: Bool, value: Int32) -> Int32 {\n\
                      let selected = value\n\
                      if outer {\n\
                          let selected = selected\n\
                          if inner {\n\
                              let selected = selected\n\
                              return selected\n\
                          } else {\n\
                              return selected\n\
                          }\n\
                      } else {\n\
                          return selected\n\
                      }\n\
                  }\n";

    let module = parse_module(source);
    check_module(module.kernel_input(), module.module()).expect(
        "each nested arm should inherit the active outer prefix and add its own shadowing scope",
    );
}

#[test]
fn duplicates_remain_confined_to_one_nested_arm_scope() {
    let source = "func invalid(outer: Bool, inner: Bool) -> Unit {\n\
                      if outer {\n\
                          if inner {\n\
                              let repeated = 1\n\
                              let repeated = 2\n\
                          }\n\
                      }\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("one arm scope cannot introduce the same local twice");

    assert_one_duplicate_diagnostic(
        &error,
        source.find("repeated = 1").unwrap(),
        source.find("repeated = 2").unwrap(),
        "repeated",
    );
}

#[test]
fn use_before_binding_lookahead_stays_inside_the_current_arm() {
    let source = "func invalid(outer: Bool, inner: Bool) -> Unit {\n\
                      if outer {\n\
                          if inner {\n\
                              let _ = later\n\
                              let later = 1\n\
                          }\n\
                      }\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a later binding in the same nested arm is not yet active");

    assert_one_use_before_binding_diagnostic(
        &error,
        source.find("later\n").unwrap(),
        source.find("later = 1").unwrap(),
        "later",
    );
}

#[test]
fn arm_bindings_escape_to_neither_siblings_nor_the_continuation() {
    let source = "func invalid(condition: Bool) -> Unit {\n\
                      if condition {\n\
                          let true_only = 1\n\
                      } else {\n\
                          let _ = true_only\n\
                          let false_only = 2\n\
                      }\n\
                      let _ = true_only\n\
                      let _ = false_only\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("branch-local names must not leak across the alternative join");
    let messages = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.message())
        .collect::<Vec<_>>();

    assert_eq!(
        messages,
        [
            "unknown name `true_only`",
            "unknown name `true_only`",
            "unknown name `false_only`",
        ]
    );
    for diagnostic in error.diagnostics() {
        assert_eq!(
            diagnostic.primary().message(),
            "name is not bound in this scope"
        );
        assert!(diagnostic.secondary_labels().is_empty());
    }
}

#[test]
fn a_direct_duplicate_points_from_the_later_name_to_the_first_binding() {
    let source = "func invalid(input: Int32) -> Int32 {\n\
                      let value = input\n\
                      let value = 1\n\
                      return value\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("one sequential statement scope cannot bind `value` twice");

    assert_one_duplicate_diagnostic(
        &error,
        source.find("value = input").unwrap(),
        source.find("value = 1").unwrap(),
        "value",
    );
    assert_eq!(
        error.diagnostics().len(),
        1,
        "the duplicate must not replace the earlier Int32 local and cause a return-type cascade",
    );
}

#[test]
fn an_unresolved_earlier_use_points_to_its_later_binding() {
    let source = "func invalid() -> Int {\n\
                      let _ = answer\n\
                      let answer = 42\n\
                      return answer\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the first statement uses `answer` before it enters scope");
    assert_one_use_before_binding_diagnostic(
        &error,
        source.find("answer\n").unwrap(),
        source.find("answer = 42").unwrap(),
        "answer",
    );
}

#[test]
fn a_binding_is_future_during_its_own_initializer() {
    let source = "func invalid() -> Int {\n\
                      let recursive = recursive\n\
                      return 0\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a binding cannot resolve its own initializer retroactively");
    let introduction_start = source.find("recursive =").unwrap();
    let use_start = source.rfind("recursive").unwrap();

    assert_one_use_before_binding_diagnostic(&error, use_start, introduction_start, "recursive");
}

#[test]
fn direct_and_explicit_generic_callees_observe_future_bindings() {
    for source in [
        "func invalid() -> Int { let _ = callable()\nlet callable = 1\nreturn 0 }\n",
        "func invalid() -> Int { let _ = callable<Int>()\nlet callable = 1\nreturn 0 }\n",
    ] {
        let module = parse_module(source);
        let error = check_module(module.kernel_input(), module.module())
            .expect_err("a future local callee should not fall through to unknown-function lookup");
        assert_one_use_before_binding_diagnostic(
            &error,
            source.find("callable").unwrap(),
            source.rfind("callable =").unwrap(),
            "callable",
        );
    }
}

#[test]
fn a_compile_time_generic_argument_observes_a_future_binding() {
    let source = "func choose<N: Int32>() -> Int { return 0 }\n\
                  func invalid() -> Int {\n\
                      let _ = choose<later>()\n\
                      let later = 1\n\
                      return 0\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("compile-time argument lookup should diagnose its future local");
    assert_one_use_before_binding_diagnostic(
        &error,
        source.find("later>").unwrap(),
        source.find("later =").unwrap(),
        "later",
    );
}

#[test]
fn a_future_local_does_not_change_a_use_that_already_resolves_to_a_parameter() {
    let source = "func preserve(value: Int32) -> Int32 {\n\
                      let _ = value\n\
                      let value = 1\n\
                      return 0\n\
                  }\n";

    let module = parse_module(source);
    check_module(module.kernel_input(), module.module()).expect(
        "use-before-binding lookahead must run only after ordinary lexical lookup has failed",
    );
}

#[test]
fn a_future_local_does_not_change_a_call_that_already_resolves_to_a_declaration() {
    let source = "func source() -> Int32 { return 7 }\n\
                  func preserve() -> Int32 {\n\
                      let _ = source()\n\
                      let source = 1\n\
                      return 0\n\
                  }\n";

    let module = parse_module(source);
    check_module(module.kernel_input(), module.module()).expect(
        "future-local lookahead must not replace an ordinary declaration resolved at the use",
    );
}

#[test]
fn a_local_never_escapes_into_an_unrelated_function() {
    let source = "func owner() -> Unit {\n\
                      let private_to_owner = ()\n\
                  }\n\
                  func unrelated() -> Unit {\n\
                      let _ = private_to_owner\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("an unrelated function cannot observe another function's local environment");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unrelated use should produce one ordinary unknown-name diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown name `private_to_owner`");
    assert_eq!(
        diagnostic.primary().message(),
        "name is not bound in this scope"
    );
    let use_start = source.rfind("private_to_owner").unwrap();
    assert_source_extent(
        diagnostic.primary().span(),
        use_start,
        "private_to_owner".len(),
    );
    assert!(diagnostic.secondary_labels().is_empty());
}

#[test]
fn an_inference_failure_publishes_a_poisoned_local_for_following_recovery() {
    let source = "func invalid() -> Int32 {\n\
                      let recovered = []\n\
                      let _ = recovered\n\
                      return 0\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the empty array has no element-type context");
    let [diagnostic] = error.diagnostics() else {
        panic!("the failed initializer should not turn the following use into an unknown name");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("[]").unwrap(),
        "[]".len(),
    );
}

#[test]
fn a_solved_non_data_failure_publishes_recovery_for_following_uses() {
    let source = "func invalid<T>() -> Int32 {\n\
                      let recovered_type = T\n\
                      let _ = recovered_type\n\
                      return 0\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a type value cannot initialize a named data place");
    let [diagnostic] = error.diagnostics() else {
        panic!("the non-data failure should not cascade into an unknown local");
    };

    assert_eq!(
        diagnostic.message(),
        "binding initializer must produce a data value"
    );
    assert_eq!(diagnostic.primary().message(), "`Type` is not a data type");
    assert_source_extent(
        diagnostic.primary().span(),
        source.find("= T").unwrap() + 2,
        "T".len(),
    );
}

#[test]
fn an_unreachable_binding_still_enters_lexical_recovery() {
    let source = "func main() -> Int {\n\
                      return 0\n\
                      let after_return = 1\n\
                      let _ = after_return\n\
                  }\n";
    let module = parse_module(source);
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("the unreachable suffix should still receive its one flow diagnostic");
    let [diagnostic] = error.diagnostics() else {
        panic!("a resolved recovery use should not add an unknown-name cascade");
    };

    assert_eq!(diagnostic.message(), "statement is unreachable");
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("let after_return = 1").unwrap()
    );
}

#[test]
fn a_direct_binding_and_a_scrap_definition_share_duplicate_scope() {
    let source = "func invalid() -> Int {\n\
                      let shared = 1\n\
                      <<repeat shared>>\n\
                      return shared\n\
                  }\n\
                  <<repeat shared>>=\n\
                      let shared = 2\n";
    let error = check_with_scraps(source)
        .expect_err("a sole definition adds no scope around its statements");

    assert_one_duplicate_diagnostic(
        &error,
        source.find("shared = 1").unwrap(),
        source.find("shared = 2").unwrap(),
        "shared",
    );
}

#[test]
fn use_before_a_scrap_definition_observes_effective_expansion_order() {
    let source = "func invalid() -> Int32 {\n\
                      let _ = later\n\
                      <<introduce later>>\n\
                      return 0\n\
                  }\n\
                  <<introduce later>>=\n\
                      let later = 42\n";
    let error = check_with_scraps(source)
        .expect_err("a later definition binding is not retroactively visible before its reference");

    assert_one_use_before_binding_diagnostic(
        &error,
        source.find("later\n").unwrap(),
        source.find("later = 42").unwrap(),
        "later",
    );
}

#[test]
fn two_bindings_inside_one_scrap_definition_share_duplicate_scope() {
    let source = "func invalid() -> Int32 {\n\
                      <<repeat shared>>\n\
                      return 0\n\
                  }\n\
                  <<repeat shared>>=\n\
                      let shared = 1\n\
                      let shared = 2\n";
    let error = check_with_scraps(source)
        .expect_err("a definition body preserves the surrounding sequential scope");

    assert_one_duplicate_diagnostic(
        &error,
        source.find("shared = 1").unwrap(),
        source.find("shared = 2").unwrap(),
        "shared",
    );
}

#[test]
fn appended_definitions_share_one_duplicate_scope_in_definition_order() {
    let source = "func invalid() -> Int32 {\n\
                      <<repeat shared>>\n\
                      return 0\n\
                  }\n\
                  <<repeat shared>>+=\n\
                      let shared = 1\n\
                  <<repeat shared>>+=\n\
                      let shared = 2\n";
    let error = check_with_scraps(source)
        .expect_err("appending definitions concatenate into one effective statement sequence");

    assert_one_duplicate_diagnostic(
        &error,
        source.find("shared = 1").unwrap(),
        source.find("shared = 2").unwrap(),
        "shared",
    );
}

#[test]
fn a_binding_after_a_reference_conflicts_with_the_expanded_prefix() {
    let source = "func invalid() -> Int {\n\
                      <<introduce shared>>\n\
                      let shared = 2\n\
                      return shared\n\
                  }\n\
                  <<introduce shared>>=\n\
                      let shared = 1\n";
    let error = check_with_scraps(source)
        .expect_err("the expanded definition precedes following direct source semantically");

    assert_one_duplicate_diagnostic(
        &error,
        source.find("shared = 1").unwrap(),
        source.find("shared = 2").unwrap(),
        "shared",
    );
}

#[test]
fn colliding_document_local_scrap_coordinates_remain_source_specific() {
    let first_source = "func first() -> Int {\n\
                            <<body>>\n\
                        }\n\
                        <<body>>=\n\
                            let selected = 1\n\
                            return selected\n";
    let second_source = "func second() -> Int {\n\
                             <<body>>\n\
                         }\n\
                         <<body>>=\n\
                             let selected = 2\n\
                             return selected\n";
    let mut environment = StandardKernelEnvironment::new();
    let sources = environment.sources_mut();
    let first_source_id = sources.add_source("first-scrap.lace", first_source);
    let second_source_id = sources.add_source("second-scrap.lace", second_source);
    let parse = |source_id| {
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the complete source should form one span");
        let lexed =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .expect("each source should contain one module chunk");
        let graph =
            lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(&lexed, &chunks)])
                .expect("each source-local scrap should resolve");
        let module = lace_syntax::parse_module_chunk(&lexed, module_chunk)
            .expect("each module chunk should parse");
        let [DeclarationSyntax::Function(function)] = module.declarations() else {
            panic!("each source should contain one function");
        };
        let [StatementSyntax::ScrapReference(reference)] = function.body().statements() else {
            panic!("each function should contain one statement scrap reference");
        };
        let parsed = lace_syntax::parse_resolved_statement_scrap_reference(
            std::slice::from_ref(&lexed),
            &graph,
            0,
            reference,
        )
        .expect("each statement scrap should parse");
        (module, parsed)
    };
    let (first_module, first_scrap) = parse(first_source_id);
    let (second_module, second_scrap) = parse(second_source_id);
    let modules = [
        ModuleSyntaxInput::new(0, &first_module),
        ModuleSyntaxInput::new(0, &second_module),
    ];
    let checked = check_modules_with_scraps(
        environment.kernel_input(),
        &modules,
        &[],
        &[first_scrap, second_scrap],
    )
    .expect("source identity should disambiguate colliding local coordinates");

    assert_scrap_initializer(function_named(&checked, "first"), "1", first_source_id);
    assert_scrap_initializer(function_named(&checked, "second"), "2", second_source_id);
}

fn assert_scrap_initializer(
    function: &HIRFunction,
    expected_text: &str,
    expected_source: lace_source::SourceID,
) {
    let [HIRStatement::ScrapReference(reference)] = function.body().statements() else {
        panic!("the function should retain its statement-scrap wrapper");
    };
    let [definition] = reference.definition_bodies() else {
        panic!("the wrapper should retain its source-specific definition");
    };
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = definition.statements() else {
        panic!("the selected definition should bind and return its local");
    };
    let HIRExpression::IntegerLiteral(initializer) = binding.initializer() else {
        panic!("the selected binding should retain its integer initializer");
    };

    assert_eq!(initializer.text(), expected_text);
    assert_eq!(initializer.span().source_id(), expected_source);
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == expected_name => {
                Some(function)
            }
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("checked HIR should contain `{expected_name}`"))
}

fn assert_one_use_before_binding_diagnostic(
    error: &SemanticError,
    use_start: usize,
    introduction_start: usize,
    name: &str,
) {
    let [diagnostic] = error.diagnostics() else {
        panic!("use-before-binding should produce one focused diagnostic without a later cascade");
    };

    assert_eq!(
        diagnostic.message(),
        format!("use of local binding `{name}` before its introduction")
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this use occurs before the local enters scope"
    );
    assert_source_extent(diagnostic.primary().span(), use_start, name.len());
    let [introduction] = diagnostic.secondary_labels() else {
        panic!("the diagnostic should identify the later binding");
    };
    assert_eq!(introduction.message(), "the local is introduced here");
    assert_source_extent(introduction.span(), introduction_start, name.len());
}

fn assert_one_duplicate_diagnostic(
    error: &SemanticError,
    earlier_name_start: usize,
    later_name_start: usize,
    name: &str,
) {
    let [diagnostic] = error.diagnostics() else {
        panic!("one duplicate pair should produce one diagnostic without cascades");
    };

    assert_eq!(
        diagnostic.message(),
        format!("duplicate local binding `{name}`")
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this name is already bound in this sequential statement scope"
    );
    assert_source_extent(diagnostic.primary().span(), later_name_start, name.len());
    let [earlier] = diagnostic.secondary_labels() else {
        panic!("the duplicate diagnostic should identify the active earlier binding");
    };
    assert_eq!(earlier.message(), "first bound here");
    assert_source_extent(earlier.span(), earlier_name_start, name.len());
    assert_eq!(
        earlier.span().source_id(),
        diagnostic.primary().span().source_id(),
        "this single-document contract should retain both source labels",
    );
}

fn assert_source_extent(span: Span, expected_start: usize, expected_length: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_length);
}

fn check_with_scraps(source: &str) -> Result<lace_sema::CheckedProgram, SemanticError> {
    let parsed = parse_source_with_scraps(source);
    check_module_with_scraps(
        parsed.environment.kernel_input(),
        0,
        &parsed.module,
        &[],
        &parsed.statement_scraps,
    )
}

fn parse_module(source: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), source)
}

struct ParsedSourceWithScraps {
    environment: StandardKernelEnvironment,
    module: ModuleSyntax,
    statement_scraps: Vec<ParsedStatementScrapReference>,
}

fn parse_source_with_scraps(source: &str) -> ParsedSourceWithScraps {
    let mut environment = StandardKernelEnvironment::new();
    let sources = environment.sources_mut();
    let source_id = sources.add_source("local-scope-scrap-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .expect("the fixture should contain one module chunk");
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
        environment,
        module,
        statement_scraps,
    }
}
