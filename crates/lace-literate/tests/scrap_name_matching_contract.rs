//! Black-box contracts for matching scrap names during resolution.
//!
//! The language reference resolves a scrap reference to the definitions whose
//! names match it after normalization. For plain scrap names, matching ignores
//! leading and trailing spaces and horizontal tabs, treats every internal run
//! of them as one space, and folds ASCII letters to lower case. Any other
//! difference between two names keeps them distinct.
//!
//! Each case builds one Markdown document from a sequence of fenced Lace code
//! blocks and lexes the blocks from that document through the public lexer.
//! Resolution then runs through the public chunking and document-resolution
//! entry points, exactly as the driver uses them. Because one source manager
//! owns the whole document, diagnostic locations read as
//! `document.lace.md:line:column`, the form an author would follow back to the
//! source. Resolved sites expose both the normalized name used for matching
//! and the raw spelling the author wrote, so the cases check both.
//!
//! Apart from the error a case deliberately introduces, every document here
//! follows the reference's rules for pairing references with definitions:
//! reference names are unique, each reference precedes its definitions in the
//! same section, and a scrap with more than one definition always uses `+=`.
//! The expected diagnostics therefore do not depend on rules this resolver
//! leaves unchecked. Resolution does not parse definition bodies, so some
//! bodies are placeholder tokens rather than code that is valid at their
//! reference.

use lace_diagnostics::Severity;
use lace_lex::{lex_code_block, LexedCodeBlock};
use lace_literate::{
    chunk_code_block, resolve_scraps_in_document, CodeBlockChunks, DocumentCodeBlock,
    ResolvedScrapGraph, ResolvedScrapReference, ScrapDefinitionSite, ScrapResolutionError,
};
use lace_source::{BytePosition, SourceManager, Span};

#[test]
fn matches_a_definition_that_differs_in_ascii_case_and_internal_spacing() {
    let document = LiterateDocument::new(&[
        "func main() -> Int32\n{\n    <<read value>>\n}\n",
        "<<Read   Value>>=\n    return 0\n",
    ]);

    let graph = document
        .resolve()
        .expect("names with the same words in different ASCII case and spacing should match");
    let [resolved] = graph.references() else {
        panic!("expected one resolved reference: {:?}", graph.references());
    };
    let [definition] = resolved.definitions() else {
        panic!(
            "expected one matching definition: {:?}",
            resolved.definitions()
        );
    };

    assert_eq!(resolved.reference().raw_name(), "read value");
    assert_eq!(
        resolved.reference().normalized_name().as_str(),
        "read value"
    );
    assert_eq!(definition.raw_name(), "Read   Value");
    assert_eq!(definition.normalized_name().as_str(), "read value");
}

#[test]
fn treats_tabs_and_trailing_whitespace_as_spacing() {
    let document =
        LiterateDocument::new(&["<<Read\tValue  >>\n", "<<read value\t>>=\n    return 0\n"]);

    let graph = document
        .resolve()
        .expect("a tab between words and trailing spaces and tabs should not prevent a match");
    let [resolved] = graph.references() else {
        panic!("expected one resolved reference: {:?}", graph.references());
    };
    let [definition] = resolved.definitions() else {
        panic!(
            "expected one matching definition: {:?}",
            resolved.definitions()
        );
    };

    assert_eq!(resolved.reference().raw_name(), "Read\tValue  ");
    assert_eq!(
        resolved.reference().normalized_name().as_str(),
        "read value"
    );
    assert_eq!(definition.raw_name(), "read value\t");
    assert_eq!(definition.normalized_name().as_str(), "read value");
}

#[test]
fn normalizes_references_nested_inside_definition_bodies() {
    let document = LiterateDocument::new(&[
        "<<outer step>>\n",
        "<<Outer Step>>=\n    <<Inner  STEP>>\n",
        "<<inner step>>=\n    return 0\n",
    ]);

    let graph = document
        .resolve()
        .expect("a nested reference should match by its normalized name");
    let [outer, inner] = graph.references() else {
        panic!(
            "expected outer and nested references: {:?}",
            graph.references()
        );
    };

    assert_eq!(outer.reference().raw_name(), "outer step");
    assert_eq!(definition_raw_names(outer), ["Outer Step"]);
    assert_eq!(inner.reference().raw_name(), "Inner  STEP");
    assert_eq!(inner.reference().normalized_name().as_str(), "inner step");
    assert_eq!(definition_raw_names(inner), ["inner step"]);
}

#[test]
fn reports_equivalent_references_as_duplicates_that_quote_both_spellings() {
    // Each reference has an appending definition spelled exactly like it, so
    // exact-spelling matching would resolve both references independently.
    //
    let document = LiterateDocument::new(&[
        "func first() -> Int32\n{\n    <<read value>>\n}\n",
        "func second() -> Int32\n{\n    <<Read   Value>>\n}\n",
        "<<read value>>+=\n    return 0\n",
        "<<Read   Value>>+=\n    return 1\n",
    ]);

    let error = document
        .resolve()
        .expect_err("references whose names normalize to the same name should be duplicates");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "expected only the duplicate-reference diagnostic: {:?}",
            error.diagnostics()
        );
    };
    let [first_reference_label] = diagnostic.secondary_labels() else {
        panic!(
            "expected one label for the first reference: {:?}",
            diagnostic.secondary_labels()
        );
    };

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "duplicate scrap reference `read value`"
    );
    assert_eq!(
        document.location(diagnostic.primary().span()),
        "document.lace.md:11:5"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "duplicate reference spelled `Read   Value`"
    );
    assert_eq!(
        document.location(first_reference_label.span()),
        "document.lace.md:4:5"
    );
    assert_eq!(
        first_reference_label.message(),
        "first reference spelled `read value`"
    );
}

#[test]
fn keeps_names_that_differ_in_letters_or_word_boundaries_distinct() {
    let document = LiterateDocument::new(&[
        "<<read value>>\n<<readvalue>>\n<<read values>>\n",
        "<<READ VALUE>>=\n    first\n",
        "<<ReadValue>>=\n    second\n",
        "<<Read Values>>=\n    third\n",
    ]);

    let graph = document
        .resolve()
        .expect("each distinct name should resolve to its own definition");
    let definitions_by_reference = graph
        .references()
        .iter()
        .map(|resolved| {
            (
                resolved.reference().raw_name(),
                definition_raw_names(resolved),
            )
        })
        .collect::<Vec<_>>();

    assert_eq!(
        definitions_by_reference,
        [
            ("read value", vec!["READ VALUE"]),
            ("readvalue", vec!["ReadValue"]),
            ("read values", vec!["Read Values"]),
        ]
    );
}

#[test]
fn does_not_match_a_definition_whose_words_are_joined() {
    let document = LiterateDocument::new(&["<<read value>>\n", "<<readvalue>>=\n    return 0\n"]);

    let error = document
        .resolve()
        .expect_err("joining two words should produce a different name");
    let messages = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.message())
        .collect::<Vec<_>>();

    assert_eq!(
        messages,
        [
            "missing scrap definition `read value`",
            "unreferenced scrap definition `readvalue`",
        ]
    );
}

#[test]
fn keeps_differently_spelled_appending_definitions_in_definition_order() {
    let document = LiterateDocument::new(&[
        "<<collect parts>>\n",
        "<<Collect Parts>>+=\n    first\n<<collect  parts>>+=\n    second\n",
        "<<COLLECT\tPARTS >>+=\n    third\n",
    ]);

    let graph = document
        .resolve()
        .expect("appending definitions with equivalent names should match one reference");
    let [resolved] = graph.references() else {
        panic!("expected one resolved reference: {:?}", graph.references());
    };
    let definition_bodies = resolved
        .definitions()
        .iter()
        .map(|definition| document.definition_body_texts(definition))
        .collect::<Vec<_>>();

    assert_eq!(
        definition_raw_names(resolved),
        ["Collect Parts", "collect  parts", "COLLECT\tPARTS "]
    );
    assert!(resolved.definitions().iter().all(|definition| {
        definition.append() && definition.normalized_name().as_str() == "collect parts"
    }));
    assert_eq!(definition_bodies, [["first"], ["second"], ["third"]]);
}

/// One literate document assembled from fenced Lace code blocks.
///
/// The document wraps each block body in a fenced `lace` code block, so line
/// numbers in diagnostic locations count the fence lines just as they would in
/// a real `.lace.md` file. Each lexed block covers only its block body.
///
struct LiterateDocument {
    source_manager: SourceManager,
    lexed_code_blocks: Vec<LexedCodeBlock>,
}

impl LiterateDocument {
    /// Registers a document containing `code_block_bodies`, in order, and lexes
    /// each body as one code block.
    ///
    fn new(code_block_bodies: &[&str]) -> Self {
        let mut text = String::new();
        let mut body_byte_ranges = Vec::new();

        for body in code_block_bodies {
            text.push_str("```lace\n");
            let body_start = text.len();
            text.push_str(body);
            body_byte_ranges.push((body_start, text.len()));
            text.push_str("```\n\n");
        }

        let mut source_manager = SourceManager::new();
        let source_id = source_manager.add_source("document.lace.md", text);
        let source = source_manager
            .source(source_id)
            .expect("the document should remain in its source manager");
        let lexed_code_blocks = body_byte_ranges
            .into_iter()
            .map(|(start, end)| {
                let body_span = source
                    .span(BytePosition::new(start), BytePosition::new(end))
                    .expect("a code-block body should form a valid span");

                lex_code_block(source, body_span).expect("a code-block body should lex")
            })
            .collect();

        Self {
            source_manager,
            lexed_code_blocks,
        }
    }

    /// Chunks every code block and resolves the scraps of the whole document.
    ///
    fn resolve(&self) -> Result<ResolvedScrapGraph, ScrapResolutionError> {
        let chunked_code_blocks = self
            .lexed_code_blocks
            .iter()
            .map(chunk_code_block)
            .collect::<Vec<CodeBlockChunks>>();
        let document_code_blocks = self
            .lexed_code_blocks
            .iter()
            .zip(&chunked_code_blocks)
            .map(|(lexed_code_block, chunks)| DocumentCodeBlock::new(lexed_code_block, chunks));

        resolve_scraps_in_document(document_code_blocks)
    }

    /// Returns the `source:line:column` location where `span` starts.
    ///
    fn location(&self, span: Span) -> String {
        self.source_manager
            .format_span_start(span)
            .expect("a diagnostic span should belong to the document")
    }

    /// Returns the token texts of a resolved definition's body.
    ///
    fn definition_body_texts(&self, definition: &ScrapDefinitionSite) -> Vec<&str> {
        let lexed_code_block = &self.lexed_code_blocks[definition.code_block_index()];
        let body = definition.body();

        lexed_code_block.tokens()[body.start()..body.end()]
            .iter()
            .map(|token| lexed_code_block.lexeme_info(token.raw_token()).text())
            .collect()
    }
}

/// Returns the raw spellings of a reference's definitions in definition order.
///
fn definition_raw_names(resolved: &ResolvedScrapReference) -> Vec<&str> {
    resolved
        .definitions()
        .iter()
        .map(|definition| definition.raw_name())
        .collect()
}
