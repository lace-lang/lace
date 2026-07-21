//! Public CST contracts for bodyless foreign function declarations.
//!
//! A foreign declaration preserves a source claim about one implementation
//! outside Lace. Parsing records the complete linkage clause, unsafe callable
//! signature, and explicit terminator without authenticating the calling
//! convention, interpreting symbol bytes, or granting ABI meaning. The
//! dedicated node also keeps this form distinct from both ordinary function
//! definitions and compiler-bound kernel declarations.
//!
//! `foreign`, `symbol`, and `unsafe` remain contextual words. The declaration
//! head claims them only in the exact module-level grammar, while parameter
//! parsing continues to classify every identifier-shaped external label --
//! including `in` -- before its ordinary language meaning.

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{
    chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, ResolvedScrapGraph, TokenRange,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_declaration_scrap_reference, DeclarationSyntax, ExpressionSyntax, ModuleSyntax,
    ParseError,
};

#[test]
fn foreign_functions_preserve_the_complete_linkage_signature_and_terminator() {
    let source = "foreign(\"C\", symbol: \"lace_read\") unsafe func read(\
                  in descriptor: C.Int, \
                  into buffer: C.RawPtr, \
                  count: C.Size\
                  ) -> POSIX.SSize;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Foreign(declaration)] = module.declarations() else {
        panic!("the module should contain one foreign function declaration");
    };

    assert_source_span(module.span(), source, source.trim_end());
    assert_source_span(declaration.span(), source, source.trim_end());

    let linkage = declaration.linkage();
    assert_token(linkage.foreign_token(), TokenKind::Identifier, "foreign");
    assert_token(linkage.left_parenthesis(), TokenKind::LeftParenthesis, "(");
    assert_token(
        linkage.calling_convention_literal(),
        TokenKind::StringLiteral,
        "\"C\"",
    );
    assert_token(linkage.comma(), TokenKind::Comma, ",");
    assert_token(linkage.symbol_label(), TokenKind::Identifier, "symbol");
    assert_token(linkage.colon(), TokenKind::Colon, ":");
    assert_token(
        linkage.symbol_literal(),
        TokenKind::StringLiteral,
        "\"lace_read\"",
    );
    assert_token(
        linkage.right_parenthesis(),
        TokenKind::RightParenthesis,
        ")",
    );
    assert_source_span(
        linkage.span(),
        source,
        "foreign(\"C\", symbol: \"lace_read\")",
    );

    let signature = declaration.signature();
    assert_token(
        signature
            .unsafe_token()
            .expect("a foreign function retains its required unsafe effect"),
        TokenKind::Identifier,
        "unsafe",
    );
    assert_token(signature.func_token(), TokenKind::Identifier, "func");
    assert_token(signature.name(), TokenKind::Identifier, "read");
    assert_source_span(
        signature.span(),
        source,
        "unsafe func read(in descriptor: C.Int, into buffer: C.RawPtr, count: C.Size) -> POSIX.SSize",
    );

    let [descriptor, buffer, count] = signature.parameters().parameters() else {
        panic!("the foreign signature should retain its three parameters");
    };
    assert_eq!(
        descriptor
            .external_label()
            .expect("the first parameter should retain its `in` label")
            .text(),
        "in"
    );
    assert_eq!(descriptor.internal_name().text(), "descriptor");
    assert_eq!(
        buffer
            .external_label()
            .expect("the second parameter should retain its label")
            .text(),
        "into"
    );
    assert_eq!(buffer.internal_name().text(), "buffer");
    assert!(count.external_label().is_none());
    assert_eq!(count.internal_name().text(), "count");

    assert_token(declaration.terminator(), TokenKind::Semicolon, ";");
    assert_eq!(
        declaration.span().end(),
        declaration.terminator().span().end()
    );
}

#[test]
fn foreign_clause_words_remain_contextual_outside_the_declaration_head() {
    let source = "alias foreign = symbol\n\
                  func foreign(symbol: symbol) -> symbol { return foreign(symbol: symbol) }\n\
                  unsafe func symbol(in foreign: symbol) -> symbol { return foreign }\n\
                  foreign(\"C\", symbol: \"symbol\") unsafe func invoke(in value: symbol) -> symbol;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Alias(alias), DeclarationSyntax::Function(named_foreign), DeclarationSyntax::Function(named_symbol), DeclarationSyntax::Foreign(foreign)] =
        module.declarations()
    else {
        panic!("contextual linkage words should remain ordinary names elsewhere");
    };

    assert_eq!(alias.name().text(), "foreign");
    assert_identifier(alias.value(), "symbol");
    assert_eq!(named_foreign.name().text(), "foreign");
    assert_eq!(
        named_foreign.parameters().parameters()[0]
            .internal_name()
            .text(),
        "symbol"
    );
    assert!(named_symbol.signature().unsafe_token().is_some());
    assert_eq!(named_symbol.name().text(), "symbol");
    assert_eq!(
        named_symbol.parameters().parameters()[0]
            .internal_name()
            .text(),
        "foreign"
    );
    assert_eq!(foreign.linkage().symbol_label().text(), "symbol");
    assert_eq!(
        foreign.signature().parameters().parameters()[0]
            .external_label()
            .expect("`in` remains a valid foreign-callable label")
            .text(),
        "in"
    );
}

#[test]
fn in_remains_an_external_label_in_the_declaration_and_unsafe_call() {
    let source =
        "foreign(\"C\", symbol: \"read\") unsafe func read(in descriptor: C.Int) -> C.Int;\n\
                  func invoke(descriptor: C.Int) -> C.Int { return unsafe read(in: descriptor) }\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Foreign(foreign), DeclarationSyntax::Function(invoke)] =
        module.declarations()
    else {
        panic!("the module should retain a foreign declaration and its ordinary caller");
    };
    assert_eq!(
        foreign.signature().parameters().parameters()[0]
            .external_label()
            .expect("the foreign declaration should retain `in` as a label")
            .text(),
        "in"
    );

    let [lace_syntax::StatementSyntax::Return(statement)] = invoke.body().statements() else {
        panic!("the ordinary caller should contain one return statement");
    };
    let ExpressionSyntax::UnsafeCall(authorized_call) = statement.expression().unwrap() else {
        panic!("the return operand should retain one exact unsafe call");
    };
    assert_eq!(
        authorized_call.call().arguments()[0]
            .external_label()
            .expect("the unsafe call should retain `in` as a label")
            .text(),
        "in"
    );
}

#[test]
fn syntax_preserves_semantically_restricted_signature_clauses_for_later_checking() {
    let source = "foreign(\"C\", symbol: \"transform\") unsafe func transform<T: Type>(in value: T) -> T where T: Copyable;\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Foreign(declaration)] = module.declarations() else {
        panic!("the generic source claim should retain its foreign CST shape");
    };
    let signature = declaration.signature();

    assert!(
        signature.generic_parameters().is_some(),
        "syntax preserves the generic clause for target-aware checking to reject"
    );
    assert!(
        signature.where_clause().is_some(),
        "syntax preserves constraints instead of deciding foreign ABI eligibility"
    );
    assert_source_span(
        signature.span(),
        source,
        "unsafe func transform<T: Type>(in value: T) -> T where T: Copyable",
    );
}

#[test]
fn malformed_foreign_linkage_clauses_have_part_specific_diagnostics() {
    for (source, message, offending, occurrence) in [
        (
            "foreign \"C\", symbol: \"read\") unsafe func read() -> Unit;",
            "expected `(` after `foreign`",
            "\"C\"",
            0,
        ),
        (
            "foreign() unsafe func read() -> Unit;",
            "expected a calling-convention string literal",
            ")",
            0,
        ),
        (
            "foreign(C, symbol: \"read\") unsafe func read() -> Unit;",
            "expected a calling-convention string literal",
            "C",
            0,
        ),
        (
            "foreign(\"C\") unsafe func read() -> Unit;",
            "expected `,` after calling convention",
            ")",
            0,
        ),
        (
            "foreign(\"C\" symbol: \"read\") unsafe func read() -> Unit;",
            "expected `,` after calling convention",
            "symbol",
            0,
        ),
        (
            "foreign(\"C\", name: \"read\") unsafe func read() -> Unit;",
            "expected `symbol` in foreign linkage clause",
            "name",
            0,
        ),
        (
            "foreign(\"C\", symbol \"read\") unsafe func read() -> Unit;",
            "expected `:` after `symbol`",
            "\"read\"",
            0,
        ),
        (
            "foreign(\"C\", symbol:) unsafe func read() -> Unit;",
            "expected a foreign-symbol string literal",
            ")",
            0,
        ),
        (
            "foreign(\"C\", symbol: read) unsafe func read() -> Unit;",
            "expected a foreign-symbol string literal",
            "read",
            0,
        ),
        (
            "foreign(\"C\", symbol: \"read\", symbol: \"other\") unsafe func read() -> Unit;",
            "duplicate `symbol:` argument in foreign linkage clause",
            "symbol",
            1,
        ),
        (
            "foreign(\"C\", symbol: \"read\", name: \"other\") unsafe func read() -> Unit;",
            "unexpected argument in foreign linkage clause",
            "name",
            0,
        ),
        (
            "foreign(\"C\", symbol: \"read\" unsafe func read() -> Unit;",
            "expected `)` after foreign linkage clause",
            "unsafe",
            0,
        ),
    ] {
        assert_parse_error_at_occurrence(source, message, offending, occurrence);
    }
}

#[test]
fn linkage_operands_reject_interpolation_but_preserve_plain_literal_spelling() {
    for (source, message, offending) in [
        (
            r#"foreign("\(convention)", symbol: "read") unsafe func read() -> Unit;"#,
            "calling convention cannot use string interpolation",
            r#""\(convention)""#,
        ),
        (
            r#"foreign("C", symbol: "\(name)") unsafe func read() -> Unit;"#,
            "foreign symbol cannot use string interpolation",
            r#""\(name)""#,
        ),
    ] {
        assert_parse_error_at_occurrence(source, message, offending, 0);
    }

    let source = r#"foreign("C", symbol: "lace\\symbol") unsafe func invoke() -> Unit;"#;
    let module = parse_module(source);
    let [DeclarationSyntax::Foreign(declaration)] = module.declarations() else {
        panic!("an escaped, non-interpolated symbol should remain a foreign declaration");
    };
    assert_eq!(
        declaration.linkage().symbol_literal().text(),
        r#""lace\\symbol""#
    );
}

#[test]
fn foreign_completion_is_distinct_from_ordinary_function_completion() {
    for (source, message, offending) in [
        (
            "foreign(\"C\", symbol: \"read\") func read() -> Unit;",
            "expected `unsafe` after foreign linkage clause",
            "func",
        ),
        (
            "foreign(\"C\", symbol: \"read\") unsafe let read;",
            "expected `func` after `unsafe` in foreign declaration",
            "let",
        ),
        (
            "foreign(\"C\", symbol: \"read\") unsafe func read() -> Unit {}",
            "foreign function declarations cannot have a Lace body",
            "{",
        ),
        ("func ordinary() -> Unit;", "expected `{`", ";"),
    ] {
        assert_parse_error_at_occurrence(source, message, offending, 0);
    }

    let source = "foreign(\"C\", symbol: \"read\") unsafe func read() -> Unit";
    let error = parse_module_result(source)
        .expect_err("a foreign declaration without its explicit semicolon should fail");
    assert_eq!(
        error.diagnostic().message(),
        "expected `;` after foreign function declaration"
    );
}

#[test]
fn foreign_declarations_are_rejected_outside_module_scope() {
    for source in [
        "implement Resource { foreign(\"C\", symbol: \"release\") unsafe func release() -> Unit; }",
        "interface Resource { foreign(\"C\", symbol: \"release\") unsafe func release() -> Unit; }",
        "struct Resource { foreign(\"C\", symbol: \"release\") unsafe func release() -> Unit; }",
    ] {
        assert_parse_error_at_occurrence(
            source,
            "foreign function declarations are only allowed at module scope",
            "foreign",
            0,
        );
    }

    let source = "func call_names(foreign: Int32, symbol: Int32) -> Int32 {\n\
                  return foreign(symbol: symbol)\n\
                  }\n";
    let module = parse_module(source);
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("`foreign(...)` in a statement should remain an ordinary call");
    };
    let [lace_syntax::StatementSyntax::Return(statement)] = function.body().statements() else {
        panic!("the ordinary function should contain one return statement");
    };
    let ExpressionSyntax::Call(call) = statement.expression().unwrap() else {
        panic!("the return operand should remain an ordinary call expression");
    };
    assert_identifier(call.callee(), "foreign");
    assert_eq!(
        call.arguments()[0]
            .external_label()
            .expect("the ordinary call should retain its `symbol` label")
            .text(),
        "symbol"
    );
}

#[test]
fn declaration_scraps_preserve_foreign_syntax_from_the_definition_source() {
    let texts = [
        "<<foreign declarations>>\n",
        "<<foreign declarations>>=\n\
         foreign(\"C\", symbol: \"read\") unsafe func read(in descriptor: C.Int) -> C.Int;\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [DeclarationSyntax::ScrapReference(reference)] = module.declarations() else {
        panic!("the reference module should retain one declaration scrap");
    };
    let parsed = parse_resolved_declaration_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the foreign declaration definition should parse through module grammar");
    let [definition] = parsed.definition_modules() else {
        panic!("the scrap should contain one definition module");
    };
    let [DeclarationSyntax::Foreign(foreign)] = definition.body().declarations() else {
        panic!("the definition should retain one foreign declaration");
    };

    let definition_source_id = lexed[1].span().source_id();
    for span in [
        foreign.span(),
        foreign.linkage().span(),
        foreign.linkage().foreign_token().span(),
        foreign.linkage().calling_convention_literal().span(),
        foreign.linkage().symbol_label().span(),
        foreign.linkage().symbol_literal().span(),
        foreign.signature().span(),
        foreign.signature().parameters().parameters()[0]
            .external_label()
            .expect("the scrap-defined declaration should retain its `in` label")
            .span(),
        foreign.terminator().span(),
    ] {
        assert_eq!(
            span.source_id(),
            definition_source_id,
            "every foreign CST token should retain definition-source provenance"
        );
    }
    assert_eq!(foreign.linkage().foreign_token().token_index(), 1);
    assert_eq!(
        foreign.linkage().symbol_literal().text(),
        "\"read\"",
        "resolved scraps preserve the exact literal spelling"
    );
}

fn assert_identifier(expression: &ExpressionSyntax, expected_name: &str) {
    let ExpressionSyntax::Identifier(identifier) = expression else {
        panic!("expected an identifier expression named {expected_name}");
    };
    assert_eq!(identifier.name().text(), expected_name);
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_source_span(span: Span, complete_source: &str, expected_text: &str) {
    let expected_start = complete_source
        .find(expected_text)
        .expect("the expected span text should occur in the complete source");
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_start + expected_text.len());
}

fn assert_parse_error_at_occurrence(
    source: &str,
    expected_message: &str,
    offending_text: &str,
    occurrence: usize,
) {
    let error = parse_module_result(source).expect_err("the malformed foreign syntax should fail");
    assert_eq!(error.diagnostic().message(), expected_message);

    let offending_start = source
        .match_indices(offending_text)
        .nth(occurrence)
        .map(|(start, _)| start)
        .expect("the selected offending occurrence should exist");
    assert_eq!(
        error.diagnostic().primary().span().start().offset(),
        offending_start
    );
    assert_eq!(
        error.diagnostic().primary().span().end().offset(),
        offending_start + offending_text.len()
    );
}

fn parse_module(source: &str) -> ModuleSyntax {
    parse_module_result(source).expect("the foreign syntax contract should parse")
}

fn parse_module_result(source_text: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("foreign-declaration-syntax-contract.lace", source_text);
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
) -> (Vec<LexedCodeBlock>, ResolvedScrapGraph, ModuleSyntax) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("foreign-scrap-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let whole_file_span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the whole scrap source should form one valid span");
            lace_lex::lex_code_block(source, whole_file_span).expect("scrap source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed.iter().map(chunk_code_block).collect::<Vec<_>>();
    let graph = resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(code, chunks)| DocumentCodeBlock::new(code, chunks)),
    )
    .expect("the foreign declaration scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the reference source should contain a module chunk"),
    )
    .expect("the foreign declaration reference should parse");

    (lexed, graph, module)
}
