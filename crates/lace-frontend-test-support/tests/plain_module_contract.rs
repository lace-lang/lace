//! Public contracts for shared-manager plain-module front-end construction.
//!
//! These tests exercise only the crate's caller-visible boundary. They protect
//! exact source identity and retained products without granting semantic roles
//! to any display name or source spelling.
//!
//! The contract has three parts. Successful construction retains each source's
//! distinct identity together with the complete lexical, chunk, and syntax
//! products. Failed construction keeps the registered source and exposes a
//! structured stage-specific error. Finally, a caller can use the same manager
//! for a different grammar when a fixture is intentionally not a plain module.
//!

use lace_frontend_test_support::{parse_plain_module, ParsePlainModuleError};
use lace_lex::LexError;
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::{DeclarationSyntax, StatementSyntax};

#[test]
fn compiler_components_and_user_modules_receive_distinct_identities_in_registration_order() {
    let mut sources = SourceManager::new();
    let kernel = parse_plain_module(
        &mut sources,
        "<lace-kernel>",
        "kernel(unit_type) type Unit;\n",
    )
    .expect("the kernel-shaped fixture should parse structurally");
    let prelude = parse_plain_module(
        &mut sources,
        "<lace-prelude>",
        "func identity(value: Int32) -> Int32 { return value }\n",
    )
    .expect("the prelude-shaped fixture should parse");
    let user = parse_plain_module(
        &mut sources,
        "user.lace",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect("the user fixture should parse");

    assert_eq!(kernel.source_id().index(), 0);
    assert_eq!(prelude.source_id().index(), 1);
    assert_eq!(user.source_id().index(), 2);

    for (parsed, expected_name) in [
        (&kernel, "<lace-kernel>"),
        (&prelude, "<lace-prelude>"),
        (&user, "user.lace"),
    ] {
        let source = sources
            .source(parsed.source_id())
            .expect("every parsed product should retain a registered source");
        assert_eq!(source.name(), expected_name);
        assert_eq!(parsed.lexed_code_block().source_id(), parsed.source_id());
        assert_eq!(
            parsed.lexed_code_block().span().source_id(),
            parsed.source_id()
        );
        assert_eq!(parsed.module().span().source_id(), parsed.source_id());
    }
}

#[test]
fn equal_display_names_do_not_merge_manager_local_source_identity() {
    let mut sources = SourceManager::new();
    let first = parse_plain_module(&mut sources, "<lace-kernel>", "kernel(a) type A;\n")
        .expect("the first source should parse");
    let second = parse_plain_module(&mut sources, "<lace-kernel>", "kernel(b) type B;\n")
        .expect("the second source should parse");

    assert_ne!(first.source_id(), second.source_id());
    assert_ne!(first.module().span(), second.module().span());
    assert_eq!(
        sources
            .source(first.source_id())
            .expect("the first parsed source should remain registered")
            .name(),
        "<lace-kernel>"
    );
    assert_eq!(
        sources
            .source(second.source_id())
            .expect("the second parsed source should remain registered")
            .name(),
        "<lace-kernel>"
    );
}

#[test]
fn parsed_module_retains_exact_lexed_chunk_and_syntax_products() {
    let source_text =
        "kernel(checked_add) func add(left: Int32, right: Int32) -> Int32; // trailing\n";
    let mut sources = SourceManager::new();
    let parsed = parse_plain_module(&mut sources, "component.lace", source_text)
        .expect("the compiler-component fixture should parse");

    // The lexical and chunk products cover the complete input, including
    // trailing trivia that is intentionally outside the module CST.
    //
    assert_eq!(parsed.lexed_code_block().span().start().offset(), 0);
    assert_eq!(
        parsed.lexed_code_block().span().end().offset(),
        source_text.len()
    );
    assert_eq!(
        parsed.chunks().module_chunk(),
        Some(TokenRange::new(0, parsed.lexed_code_block().tokens().len()))
    );
    assert!(parsed.chunks().scrap_definitions().is_empty());

    // Retaining the lexical product lets callers inspect its exact token text
    // without reconstructing or re-lexing the source under another manager.
    //
    let token_text = parsed
        .lexed_code_block()
        .tokens()
        .iter()
        .map(|token| {
            parsed
                .lexed_code_block()
                .lexeme_info(token.raw_token())
                .text()
        })
        .collect::<Vec<_>>();
    assert_eq!(
        token_text,
        [
            "kernel",
            "(",
            "checked_add",
            ")",
            "func",
            "add",
            "(",
            "left",
            ":",
            "Int32",
            ",",
            "right",
            ":",
            "Int32",
            ")",
            "->",
            "Int32",
            ";"
        ]
    );

    // The syntax product shares that source identity while retaining only the
    // declaration range accepted by the module grammar.
    //
    let [DeclarationSyntax::Kernel(declaration)] = parsed.module().declarations() else {
        panic!("the CST should retain the compiler-bound declaration");
    };
    let syntax_end = source_text
        .find(';')
        .expect("the fixture should contain its declaration terminator")
        + 1;
    assert_eq!(declaration.span().start().offset(), 0);
    assert_eq!(declaration.span().end().offset(), syntax_end);
    assert_eq!(parsed.module().span(), declaration.span());
    assert!(syntax_end < parsed.lexed_code_block().span().end().offset());
}

#[test]
fn empty_and_comment_only_input_produce_empty_modules_without_caller_logic() {
    let mut sources = SourceManager::new();
    let parsed = parse_plain_module(&mut sources, "empty.lace", "")
        .expect("an empty plain module should be valid");

    assert!(parsed.lexed_code_block().tokens().is_empty());
    assert!(parsed.lexed_code_block().raw_lexemes().is_empty());
    assert_eq!(parsed.chunks().module_chunk(), None);
    assert!(parsed.chunks().scrap_definitions().is_empty());
    assert!(parsed.module().declarations().is_empty());
    assert_eq!(parsed.lexed_code_block().span().start().offset(), 0);
    assert_eq!(parsed.lexed_code_block().span().end().offset(), 0);
    assert_eq!(parsed.module().span(), parsed.lexed_code_block().span());

    let comment_text = "// no declarations\n";
    let comment_only = parse_plain_module(&mut sources, "comment-only.lace", comment_text)
        .expect("source trivia without declarations should also be a valid empty module");
    assert!(comment_only.lexed_code_block().tokens().is_empty());
    assert!(!comment_only.lexed_code_block().raw_lexemes().is_empty());
    assert!(comment_only.module().declarations().is_empty());
    assert_eq!(
        comment_only.lexed_code_block().span().end().offset(),
        comment_text.len()
    );
    assert_eq!(comment_only.module().span().start().offset(), 0);
    assert_eq!(comment_only.module().span().end().offset(), 0);
}

#[test]
fn lexer_failure_retains_the_registered_source_and_native_error() {
    let mut sources = SourceManager::new();
    let error = parse_plain_module(&mut sources, "broken-string.lace", "\"unterminated")
        .expect_err("the unterminated string should fail lexing");
    let registered_id = error.source_id();
    let ParsePlainModuleError::Lex { source_id, source } = error else {
        panic!("the failure should retain its native lexer error");
    };

    assert_eq!(source_id, registered_id);
    assert_eq!(source_id.index(), 0);
    assert_eq!(
        sources
            .source(source_id)
            .expect("the failed source should remain registered")
            .name(),
        "broken-string.lace"
    );
    let LexError::UnterminatedStringLiteral { span } = source else {
        panic!("the exact lexer failure should remain inspectable");
    };
    assert_eq!(span.source_id(), source_id);
    assert_eq!(span.start().offset(), 0);
    assert_eq!(span.end().offset(), "\"unterminated".len());

    let next = parse_plain_module(&mut sources, "valid.lace", "")
        .expect("a failed registration should remain before later sources");
    assert_eq!(next.source_id().index(), 1);
}

#[test]
fn parser_failure_retains_the_registered_source_and_native_diagnostic() {
    let mut sources = SourceManager::new();
    let error = parse_plain_module(&mut sources, "broken-module.lace", "return 0\n")
        .expect_err("a statement cannot form a plain module declaration");
    let ParsePlainModuleError::Parse { source_id, source } = error else {
        panic!("the failure should retain its native parser error");
    };

    assert_eq!(source_id.index(), 0);
    assert_eq!(source.diagnostic().message(), "expected a declaration");
    assert_eq!(source.diagnostic().primary().span().source_id(), source_id);
    assert_eq!(source.diagnostic().primary().span().start().offset(), 0);
    assert_eq!(source.diagnostic().primary().span().end().offset(), 6);
    assert_eq!(
        sources
            .source(source_id)
            .expect("the failed source should remain registered")
            .name(),
        "broken-module.lace"
    );
}

#[test]
fn literate_scrap_definitions_are_rejected_instead_of_partially_parsed() {
    let source_text = "func main() -> Int32 { return 0 }\n<<body>>=\nreturn 1\n";
    let mut sources = SourceManager::new();
    let error = parse_plain_module(&mut sources, "not-plain.lace", source_text)
        .expect_err("a plain-module helper must not ignore a scrap definition");
    assert_eq!(
        error.to_string(),
        "plain module contains 1 literate scrap definition chunk"
    );
    let ParsePlainModuleError::LiterateScrapDefinitions {
        source_id,
        first_definition_span,
        definition_count,
    } = error
    else {
        panic!("the chunk-shape violation should remain distinct from parsing");
    };

    assert_eq!(definition_count, 1);
    assert_eq!(first_definition_span.source_id(), source_id);
    let definition_start = source_text
        .find("<<body>>=")
        .expect("the fixture should contain its scrap definition");
    assert_eq!(first_definition_span.start().offset(), definition_start);
    assert_eq!(
        first_definition_span.end().offset(),
        definition_start + "<<body>>=".len()
    );

    let plural_error = parse_plain_module(
        &mut sources,
        "two-definitions.lace",
        "<<first>>=\nreturn 1\n<<second>>=\nreturn 2\n",
    )
    .expect_err("multiple definitions are still outside plain-module grammar");
    assert_eq!(
        plural_error.to_string(),
        "plain module contains 2 literate scrap definition chunks"
    );
}

#[test]
fn caller_owned_manager_composes_with_custom_front_end_parsing() {
    let mut sources = SourceManager::new();

    // Plain modules take the shared path and return all ordinary products.
    //
    let module = parse_plain_module(
        &mut sources,
        "module.lace",
        "func main() -> Int32 { return 0 }\n",
    )
    .expect("the ordinary module should parse through shared support");

    // A caller that needs another grammar registers its input in the same
    // identity domain and composes the lower front-end operations directly.
    //
    let statement_source_id = sources.add_source("statements.lace", "return 1\n");
    let statement_source = sources
        .source(statement_source_id)
        .expect("the caller-added source should remain visible");
    let statement_span = statement_source
        .span(BytePosition::new(0), statement_source.text().end_position())
        .expect("the complete custom source should form a valid span");
    let lexed = lace_lex::lex_code_block(statement_source, statement_span)
        .expect("the custom source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let statements = lace_syntax::parse_statement_sequence(
        &lexed,
        chunks
            .module_chunk()
            .expect("the custom statement source should have one chunk"),
    )
    .expect("the caller should be free to select statement grammar");

    // Both paths retain distinct IDs issued by the same manager, and custom
    // syntax spans therefore remain comparable with the ordinary products.
    //
    assert_eq!(module.source_id().index(), 0);
    assert_eq!(statement_source_id.index(), 1);
    let [StatementSyntax::Return(return_statement)] = statements.statements() else {
        panic!("custom parsing should preserve the return statement");
    };
    assert_eq!(
        return_statement.return_token().span().source_id(),
        statement_source_id
    );
    assert!(matches!(
        return_statement.expression(),
        Some(lace_syntax::ExpressionSyntax::IntegerLiteral(_))
    ));
}
