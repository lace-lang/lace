//! Public concrete-syntax contracts for whole-module imports.
//!
//! The initial form is deliberately narrow: a module chunk may import one
//! identifier-shaped top-level module name. These tests keep that declaration
//! source-faithful, keep `import` contextual everywhere else, and ensure that
//! declaration, statement, and struct-body grammars do not blur together.

use lace_lex::TokenKind;
use lace_literate::{DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_declaration_scrap_reference, BodylessFormTerminatorSyntax, DeclarationSyntax,
    ModuleSyntax, ParseError, StatementSyntax,
};

#[test]
fn whole_module_imports_preserve_tokens_spans_terminators_and_source_order() {
    let source = "import C;\n\
                  func middle() {}\n\
                  import POSIX\n\
                  import import\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Import(c), DeclarationSyntax::Function(middle), DeclarationSyntax::Import(posix), DeclarationSyntax::Import(contextual_name)] =
        module.declarations()
    else {
        panic!("the CST should retain imports around the intervening function");
    };

    assert_eq!(c.import_token().text(), "import");
    assert_eq!(c.import_token().kind(), &TokenKind::Identifier);
    assert_eq!(c.module_name().text(), "C");
    assert_eq!(c.module_name().kind(), &TokenKind::Identifier);
    assert_span_text(c.import_token().span(), source, "import");
    assert_span_text(c.module_name().span(), source, "C");
    assert_span_text(c.span(), source, "import C;");
    assert_eq!(
        c.terminator()
            .semicolon()
            .expect("the first import should retain its explicit terminator")
            .text(),
        ";"
    );
    assert_eq!(
        c.terminator()
            .semicolon()
            .expect("the first import should retain its semicolon kind")
            .kind(),
        &TokenKind::Semicolon
    );
    assert_span_text(
        c.terminator()
            .semicolon()
            .expect("the first import should retain the semicolon's span")
            .span(),
        source,
        ";",
    );

    assert_eq!(middle.name().text(), "middle");
    assert_eq!(posix.import_token().text(), "import");
    assert_eq!(posix.module_name().text(), "POSIX");
    assert_span_text(posix.span(), source, "import POSIX");
    assert!(matches!(
        posix.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));

    assert_eq!(contextual_name.module_name().text(), "import");
    assert_span_text(contextual_name.span(), source, "import import");
    assert!(matches!(
        contextual_name.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));
}

#[test]
fn import_remains_an_identifier_outside_a_module_declaration_head() {
    let module = parse_module(
        "alias import = import\n\
         func import(import: import) -> import { import(); import = import }\n\
         import import\n",
    );
    let [DeclarationSyntax::Alias(alias), DeclarationSyntax::Function(function), DeclarationSyntax::Import(module_import)] =
        module.declarations()
    else {
        panic!("contextual uses should coexist with one actual import declaration");
    };

    assert_eq!(alias.name().text(), "import");
    assert_eq!(function.name().text(), "import");
    assert_eq!(
        function.parameters().parameters()[0].internal_name().text(),
        "import"
    );
    let [StatementSyntax::Expression(_), StatementSyntax::Assignment(_)] =
        function.body().statements()
    else {
        panic!("a call and assignment through `import` should remain statements");
    };
    assert_eq!(module_import.module_name().text(), "import");
}

#[test]
fn declaration_scrap_definitions_admit_source_faithful_imports() {
    let texts = [
        "<<dependencies>>\nfunc use() {}\n",
        "<<dependencies>>=\nimport C\nimport POSIX;\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [DeclarationSyntax::ScrapReference(reference), DeclarationSyntax::Function(_)] =
        module.declarations()
    else {
        panic!("the primary module should retain its declaration scrap reference");
    };

    let parsed = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the scrap definition should parse under module declaration grammar");
    let [definition] = parsed.definition_modules() else {
        panic!("the declaration scrap should retain its one definition");
    };
    let [DeclarationSyntax::Import(c), DeclarationSyntax::Import(posix)] =
        definition.body().declarations()
    else {
        panic!("the definition should retain both imports in source order");
    };

    assert_eq!(c.module_name().text(), "C");
    assert_eq!(posix.module_name().text(), "POSIX");
    assert_eq!(c.span().source_id(), lexed[1].span().source_id());
    assert_eq!(posix.span().source_id(), lexed[1].span().source_id());
    assert_eq!(
        c.import_token().span().source_id(),
        lexed[1].span().source_id()
    );
    assert_eq!(
        posix.module_name().span().source_id(),
        lexed[1].span().source_id()
    );
    assert!(matches!(
        c.terminator(),
        BodylessFormTerminatorSyntax::Implicit
    ));
    assert_eq!(
        posix
            .terminator()
            .semicolon()
            .expect("the second definition import should retain its semicolon")
            .text(),
        ";"
    );
}

#[test]
fn malformed_imports_report_the_first_error_without_crossing_the_line_boundary() {
    assert_parse_error(
        "import;\nfunc next() {}\n",
        "expected a module name after `import`",
        "this token cannot name a module",
        ";",
    );
    assert_parse_error(
        "import\nfunc next() {}\n",
        "expected a module name after `import`",
        "this import declaration has no module name",
        "import",
    );
    assert_parse_error(
        "import C func next() {}\n",
        "expected import declaration terminator",
        "expected `;`, a line break, or end of input",
        "func",
    );
}

#[test]
fn deferred_import_forms_are_rejected_at_their_distinguishing_syntax() {
    assert_parse_error(
        "import parent.child\n",
        "dotted import paths are not specified yet",
        "the initial import form accepts one top-level module name",
        ".",
    );
    assert_parse_error(
        "import C as Native\n",
        "import aliases are not specified yet",
        "this alias clause is outside the whole-module import form",
        "as",
    );
    assert_parse_error(
        "from C import Int\n",
        "selective import declarations are not specified yet",
        "write a whole-module `import ModuleName` declaration",
        "from",
    );
    assert_parse_error(
        "public import C\n",
        "import reexports are not specified yet",
        "the initial import form has no visibility modifier",
        "public",
    );
    assert_parse_error(
        "import C, POSIX\n",
        "selective import declarations are not specified yet",
        "write one whole-module import declaration per module",
        ",",
    );
    assert_parse_error(
        "import true\n",
        "built-in literal `true` cannot be used as the import module name",
        "choose a name other than the reserved Boolean literal",
        "true",
    );
}

#[test]
fn import_declarations_receive_focused_diagnostics_outside_module_scope() {
    for source in [
        "func use() { import C }\n",
        "struct Holder { import C }\n",
        "implement Unit { import C }\n",
    ] {
        assert_parse_error(
            source,
            "`import` declarations are only allowed at module scope",
            "move this import to the surrounding module",
            "import",
        );
    }

    // Postfix and assignment continuations prove that the contextual spelling
    // is not globally reserved merely to improve the invalid-position case.
    parse_module("func use() { import(); import.member; import = value }\n");
}

#[test]
fn malformed_statement_scrap_imports_retain_reference_context() {
    let texts = ["func use() { <<body>> }\n", "<<body>>=\nimport C\n"];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the primary module should contain one function");
    };
    let [StatementSyntax::ScrapReference(reference)] = function.body().statements() else {
        panic!("the function should retain its statement-position scrap reference");
    };

    let error = lace_syntax::parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect_err("an import should not become a statement through a scrap definition");
    assert_eq!(
        error.diagnostic().message(),
        "`import` declarations are only allowed at module scope"
    );
    assert!(error
        .diagnostic()
        .secondary_labels()
        .iter()
        .any(|label| label.span() == reference.span()));
    assert!(error
        .diagnostic()
        .notes()
        .iter()
        .any(|note| { note.message() == "while parsing definition of statement scrap `body`" }));
}

fn parse_module(source: &str) -> ModuleSyntax {
    parse_module_result(source).expect("the whole-module import contract should parse")
}

fn parse_module_result(source_text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("import-syntax-contract.lace", source_text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
}

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<lace_lex::LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("block-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the code block should form a valid span");
            lace_lex::lex_code_block(source, span).expect("the code block should lex")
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
    .expect("the document scraps should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the first block should contain module declarations"),
    )
    .expect("the first block should parse as a module");

    (lexed, graph, module)
}

fn assert_span_text(span: Span, source: &str, expected_text: &str) {
    assert_eq!(
        &source[span.start().offset()..span.end().offset()],
        expected_text
    );
}

fn assert_parse_error(
    source: &str,
    expected_message: &str,
    expected_primary: &str,
    offending_text: &str,
) {
    let error = parse_module_result(source).expect_err("the import syntax should be rejected");
    assert_eq!(error.diagnostic().message(), expected_message);
    assert_eq!(error.diagnostic().primary().message(), expected_primary);

    let offending_start = source
        .find(offending_text)
        .expect("the offending source should occur in the test input");
    assert_eq!(
        error.diagnostic().primary().span().start().offset(),
        offending_start
    );
    assert_eq!(
        error.diagnostic().primary().span().end().offset(),
        offending_start + offending_text.len()
    );
}
