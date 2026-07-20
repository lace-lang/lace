//! Public CST contracts for assignment statements.
//!
//! A single `=` classifies an already-parsed expression prefix as an
//! assignment destination. Both sides retain ordinary expression syntax so
//! semantic checking, rather than a competing lvalue grammar, decides whether
//! the destination denotes a writable place. Symbolic operators that merely
//! contain `=` remain ordinary expression syntax.

use lace_lex::{LexedCodeBlock, TokenKind};
use lace_literate::{chunk_code_block, resolve_scraps_in_document, DocumentCodeBlock, TokenRange};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::{
    parse_resolved_statement_scrap_reference, DeclarationSyntax, ExpressionSyntax, ModuleSyntax,
    ParseError, StatementSyntax, StatementTerminatorSyntax,
};

#[test]
fn assignment_preserves_destination_value_punctuation_terminator_and_span() {
    let source = "func update() { target = replacement;\nother = 7\n}\n";
    let module = parse_module(source);
    let [StatementSyntax::Assignment(first), StatementSyntax::Assignment(second)] =
        only_function(&module).body().statements()
    else {
        panic!("update should contain two assignment statements");
    };

    assert_identifier(first.destination(), "target");
    assert_token(first.equals(), TokenKind::Equals, "=");
    assert_identifier(first.value(), "replacement");
    let semicolon = first
        .terminator()
        .semicolon()
        .expect("the first assignment should retain its semicolon");
    let first_start = source.find("target").unwrap();
    let equals_start = source.find('=').unwrap();
    let value_start = source.find("replacement").unwrap();
    let semicolon_start = source.find(';').unwrap();
    assert_span(first.destination().span(), first_start, first_start + 6);
    assert_span(first.equals().span(), equals_start, equals_start + 1);
    assert_span(first.value().span(), value_start, value_start + 11);
    assert_span(semicolon.span(), semicolon_start, semicolon_start + 1);
    assert_span(first.span(), first_start, semicolon_start + 1);
    assert_eq!(
        first.span(),
        StatementSyntax::Assignment(first.clone()).span()
    );

    assert_identifier(second.destination(), "other");
    assert!(matches!(
        second.value(),
        ExpressionSyntax::IntegerLiteral(literal) if literal.token().text() == "7"
    ));
    assert!(matches!(
        second.terminator(),
        StatementTerminatorSyntax::Implicit
    ));
}

#[test]
fn ordinary_expression_shapes_survive_as_candidate_destinations() {
    let module = parse_module("func update() { (target) = next()\nmake().field = replacement\n}\n");
    let [StatementSyntax::Assignment(parenthesized), StatementSyntax::Assignment(member)] =
        only_function(&module).body().statements()
    else {
        panic!("both candidate destination shapes should parse as assignments");
    };

    let ExpressionSyntax::Parenthesized(group) = parenthesized.destination() else {
        panic!("the grouped destination should retain its parentheses");
    };
    assert_identifier(group.expression(), "target");
    assert!(matches!(parenthesized.value(), ExpressionSyntax::Call(_)));

    let ExpressionSyntax::MemberAccess(access) = member.destination() else {
        panic!("the projected destination should retain its member chain");
    };
    assert!(matches!(access.base(), ExpressionSyntax::Call(_)));
    assert_token(access.dot(), TokenKind::Dot, ".");
    assert_token(access.member(), TokenKind::Identifier, "field");
    assert_identifier(member.value(), "replacement");
}

#[test]
fn equals_bearing_operators_remain_expression_statements() {
    let module = parse_module("func compare() { left == right\nleft += right\n}\n");
    let [StatementSyntax::Expression(equality), StatementSyntax::Expression(compound)] =
        only_function(&module).body().statements()
    else {
        panic!("symbolic operators should not become assignment punctuation");
    };

    for (statement, expected_operator) in [(equality, "=="), (compound, "+=")] {
        let ExpressionSyntax::InfixOperatorSequence(sequence) = statement.expression() else {
            panic!("the source should retain an unresolved infix expression");
        };
        let [operator] = sequence.operators() else {
            panic!("the expression should retain one operator");
        };
        assert_eq!(operator.text(), expected_operator);
    }
}

#[test]
fn equals_bearing_operators_remain_ordinary_assignment_values() {
    let module = parse_module("func compare() { target = left == right\n}\n");
    let [StatementSyntax::Assignment(assignment)] = only_function(&module).body().statements()
    else {
        panic!("the outer equals should classify the statement as assignment");
    };
    let ExpressionSyntax::InfixOperatorSequence(sequence) = assignment.value() else {
        panic!("the right-hand equality should remain an ordinary infix expression");
    };
    let [operator] = sequence.operators() else {
        panic!("the right-hand expression should retain one operator");
    };

    assert_eq!(operator.text(), "==");
}

#[test]
fn contextual_statement_words_can_be_assignment_destinations() {
    let module = parse_module("func update() { let = 1\nvar = 2\nif = 3\nreturn = 4\n}\n");
    let assignments = only_function(&module).body().statements();
    assert_eq!(assignments.len(), 4);
    for (statement, expected_name) in assignments.iter().zip(["let", "var", "if", "return"]) {
        let StatementSyntax::Assignment(assignment) = statement else {
            panic!("`{expected_name}` should remain an identifier assignment destination");
        };
        assert_identifier(assignment.destination(), expected_name);
    }
}

#[test]
fn missing_and_chained_values_receive_assignment_specific_diagnostics() {
    assert_parse_error(
        "func invalid() { = value\n}\n",
        "= value",
        "expected an assignment destination",
        "this `=` has no left-hand-side expression",
    );
    assert_parse_error(
        "func invalid() { target = }\n",
        "=",
        "expected an assignment value",
        "this `=` has no right-hand-side expression",
    );
    assert_parse_error(
        "func invalid() { first = second = third\n}\n",
        "= third",
        "chained assignment is not allowed",
        "assignment is a statement and cannot be used as a value",
    );
}

#[test]
fn resolved_statement_scraps_retain_assignment_structure_and_provenance() {
    let texts = [
        "func main() { <<writes>>\n}\n",
        "<<writes>>=\ntarget = replacement\n",
    ];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("main should retain its statement scrap reference");
    };
    let parsed = parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect("the assignment definition should parse");
    let [definition] = parsed.definition_bodies() else {
        panic!("the reference should retain its sole definition");
    };
    let [StatementSyntax::Assignment(assignment)] = definition.body().statements() else {
        panic!("the definition should retain its assignment statement");
    };

    assert_identifier(assignment.destination(), "target");
    assert_identifier(assignment.value(), "replacement");
    assert_eq!(assignment.span().source_id(), lexed[1].span().source_id());
    assert_eq!(
        assignment.equals().span().source_id(),
        lexed[1].span().source_id()
    );
}

#[test]
fn malformed_resolved_assignment_definitions_retain_reference_context() {
    let texts = ["func main() { <<writes>>\n}\n", "<<writes>>=\ntarget =\n"];
    let (lexed, graph, module) = parse_resolved_document(&texts);
    let [StatementSyntax::ScrapReference(reference)] = only_function(&module).body().statements()
    else {
        panic!("main should retain its statement scrap reference");
    };
    let error = parse_resolved_statement_scrap_reference(&lexed, &graph, 0, reference)
        .expect_err("the malformed assignment definition should fail");
    let diagnostic = error.diagnostic();

    assert_eq!(diagnostic.message(), "expected an assignment value");
    assert_eq!(
        diagnostic.primary().span().source_id(),
        lexed[1].span().source_id()
    );
    let [reference_context] = diagnostic.secondary_labels() else {
        panic!("the definition error should retain its reference context");
    };
    assert_eq!(
        reference_context.message(),
        "scrap reference `writes` is parsed as statements here"
    );
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| { note.message() == "while parsing definition of statement scrap `writes`" }));
}

fn assert_identifier(expression: &ExpressionSyntax, expected: &str) {
    assert!(matches!(
        expression,
        ExpressionSyntax::Identifier(identifier) if identifier.name().text() == expected
    ));
}

fn only_function(module: &ModuleSyntax) -> &lace_syntax::FunctionDeclarationSyntax {
    let [DeclarationSyntax::Function(function)] = module.declarations() else {
        panic!("the module should contain one function");
    };
    function
}

fn assert_token(token: &lace_syntax::SyntaxToken, kind: TokenKind, text: &str) {
    assert_eq!(token.kind(), &kind);
    assert_eq!(token.text(), text);
}

fn assert_span(span: Span, start: usize, end: usize) {
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.end().offset(), end);
}

fn assert_parse_error(source: &str, context: &str, message: &str, label: &str) {
    let error = parse_module_result(source).expect_err("the malformed assignment should fail");
    let diagnostic = error.diagnostic();
    let context_start = source.find(context).unwrap();

    assert_eq!(diagnostic.message(), message);
    assert_eq!(diagnostic.primary().message(), label);
    assert_eq!(diagnostic.primary().span().start().offset(), context_start);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        context_start + 1
    );
}

fn parse_module(source: &str) -> ModuleSyntax {
    parse_module_result(source).expect("the assignment fixture should parse")
}

fn parse_module_result(source: &str) -> Result<ModuleSyntax, ParseError> {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("assignment-statement-syntax-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module)
}

fn parse_resolved_document(
    texts: &[&str],
) -> (
    Vec<LexedCodeBlock>,
    lace_literate::ResolvedScrapGraph,
    ModuleSyntax,
) {
    let mut sources = SourceManager::new();
    let lexed = texts
        .iter()
        .enumerate()
        .map(|(index, text)| {
            let source_id = sources.add_source(format!("assignment-scrap-{index}.lace"), *text);
            let source = sources.source(source_id).expect("test source should exist");
            let span = source
                .span(BytePosition::new(0), source.text().end_position())
                .expect("the complete source should form a valid span");
            lace_lex::lex_code_block(source, span).expect("test source should lex")
        })
        .collect::<Vec<_>>();
    let chunks = lexed.iter().map(chunk_code_block).collect::<Vec<_>>();
    let graph = resolve_scraps_in_document(
        lexed
            .iter()
            .zip(&chunks)
            .map(|(block, chunks)| DocumentCodeBlock::new(block, chunks)),
    )
    .expect("the statement scrap should resolve");
    let module = lace_syntax::parse_module_chunk(
        &lexed[0],
        chunks[0]
            .module_chunk()
            .expect("the reference block should contain a module chunk"),
    )
    .expect("the reference module should parse");
    (lexed, graph, module)
}
