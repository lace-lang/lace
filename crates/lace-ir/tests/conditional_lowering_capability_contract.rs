//! Public capability contract for checked conditionals at generic-LIR lowering.
//!
//! Semantic checking owns the meaning and structural flow of an `if` statement.
//! Until generic LIR can preserve that meaning as a control-flow graph, lowering
//! must reject the checked construct through its ordinary diagnostic boundary.
//! In particular, dependency preflight must notice the conditional before a
//! call that exists only in one branch can be mistaken for straight-line work.
//! A branch may name a later generic declaration; that combination must neither
//! hide the conditional nor provoke partial dependency publication or a panic.

use lace_diagnostics::Severity;
use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_sema::CheckedProgram;
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{DeclarationSyntax, ModuleSyntax, StatementSyntax};

#[test]
fn a_checked_conditional_with_a_branch_only_generic_dependency_is_rejected_structurally() {
    let module = parse_module(
        "func choose<T>(condition: Bool, left: T, right: T) -> T {\n\
             if condition { return later<T>(left) } else { return right }\n\
         }\n\
         func later<T>(value: T) -> T { return value }\n\
         func exercise(condition: Bool, left: Int32, right: Int32) -> Int32 {\n\
             return choose<Int32>(condition, left, right)\n\
         }\n",
    );
    let conditional_span = choose_conditional_span(&module);
    let checked = lace_sema::check_module(&module).expect(
        "conditional semantics should resolve the branch-only call to the later generic function",
    );

    let error = lace_ir::lower_checked_program(&checked).expect_err(
        "generic LIR must reject checked conditionals until structured CFG lowering exists",
    );
    assert_conditional_lowering_error(&error, conditional_span);
}

#[test]
fn a_conditional_reached_through_a_statement_scrap_reports_its_definition_span() {
    let (checked, definition_conditional_span) = check_scrap_conditional(
        "func choose(condition: Bool) -> Int32 {\n\
             <<decision>>\n\
         }\n\
         <<decision>>=\n\
         if condition { return 1 } else { return 2 }\n",
    );

    let error = lace_ir::lower_checked_program(&checked).expect_err(
        "dependency preflight must reject a conditional nested in a checked scrap body",
    );
    assert_conditional_lowering_error(&error, definition_conditional_span);
}

fn assert_conditional_lowering_error(error: &lace_ir::LoweringError, expected_span: Span) {
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported conditional should produce one focused lowering diagnostic");
    };

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "conditional statements are not lowered to generic LIR yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this checked conditional requires structured control-flow lowering"
    );
    assert_eq!(diagnostic.primary().span(), expected_span);
    assert_eq!(diagnostic.code(), None);
    assert!(diagnostic.secondary_labels().is_empty());
    assert!(diagnostic.notes().is_empty());
}

fn check_scrap_conditional(text: &str) -> (CheckedProgram, Span) {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("conditional-scrap-lowering-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete fixture should form one source span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("fixture should lex");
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
            DeclarationSyntax::Function(function) if function.name().text() == "choose" => {
                let [StatementSyntax::ScrapReference(reference)] = function.body().statements()
                else {
                    panic!("choose should contain one statement scrap reference");
                };
                Some(reference)
            }
            _ => None,
        })
        .expect("the fixture should contain choose");
    let parsed_reference = lace_syntax::parse_resolved_statement_scrap_reference(
        std::slice::from_ref(&lexed),
        &graph,
        0,
        reference,
    )
    .expect("the statement scrap definition should parse");
    let [definition] = parsed_reference.definition_bodies() else {
        panic!("the statement scrap should retain one definition body");
    };
    let [StatementSyntax::If(conditional)] = definition.body().statements() else {
        panic!("the scrap definition should contain one conditional");
    };
    let conditional_span = conditional.span();
    let checked = lace_sema::check_module_with_scraps(
        0,
        &module,
        &[],
        std::slice::from_ref(&parsed_reference),
    )
    .expect("the statement-scrap conditional should check before lowering");

    (checked, conditional_span)
}

fn choose_conditional_span(module: &ModuleSyntax) -> Span {
    let choose = module
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            DeclarationSyntax::Function(function) if function.name().text() == "choose" => {
                Some(function)
            }
            _ => None,
        })
        .expect("the fixture should contain choose<T>");
    let [StatementSyntax::If(conditional)] = choose.body().statements() else {
        panic!("choose<T> should contain exactly one conditional statement");
    };
    conditional.span()
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("conditional-lowering-capability-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("the conditional lowering capability fixture should parse")
}
