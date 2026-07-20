//! Public contracts for source positions that require type synthesis.
//!
//! A wildcard binding provides no expected type for its initializer. Semantic
//! checking must therefore synthesize a complete checked expression before it
//! records the wildcard pattern in HIR. Empty array literals are the
//! complementary failure case: without elements or an expected element type,
//! synthesis must produce one actionable source diagnostic rather than let a
//! deferred expression escape.

use lace_diagnostics::Severity;
use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, HIRBindingPattern, HIRDeclaration, HIRExpression, HIRStatement,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn unannotated_wildcard_synthesizes_an_int_literal_without_expected_type() {
    let text = "func main() -> Int32 {\n    let _ = 7\n    return 0\n}\n";
    let module = parse_module(text);
    let checked = check_module(&module).expect("a discarded integer literal should synthesize");
    let [HIRDeclaration::Function(main)] = checked.modules()[0].declarations() else {
        panic!("checked HIR should contain the main function");
    };
    let [HIRStatement::Binding(binding), HIRStatement::Return(_)] = main.body().statements() else {
        panic!("main should preserve the wildcard binding before its return");
    };
    assert!(matches!(
        binding.pattern(),
        HIRBindingPattern::Wildcard { .. }
    ));
    assert!(binding.pattern().introduced_local().is_none());
    let HIRExpression::IntegerLiteral(literal) = binding.initializer() else {
        panic!("the wildcard initializer should be a fully checked integer literal");
    };

    assert_eq!(literal.text(), "7");
    assert_eq!(literal.value(), 7);
    assert_eq!(literal.checked_type(), checked.types().int());

    let discard_start = text
        .find("let _ = 7")
        .expect("fixture should contain discard");
    let literal_start = text.find("7").expect("fixture should contain literal");
    assert_span_offsets(
        binding.span(),
        discard_start,
        discard_start + "let _ = 7".len(),
    );
    assert_span_offsets(literal.span(), literal_start, literal_start + 1);

    assert_eq!(
        dump_hir_program(&checked),
        concat!(
            "module\n",
            "  function main -> Int32\n",
            "    block\n",
            "      binding _\n",
            "        integer 7 : Int\n",
            "      return\n",
            "        integer 0 : Int32\n",
        )
    );
}

#[test]
fn an_unrepresentable_default_int_literal_is_diagnosed_before_lowering() {
    let literal = "999999999999999999999999999999999999999999";
    let text = format!(
        "func main() -> Int32 {{\n\
                    let _ = {literal}\n\
                    return 0\n\
                }}\n"
    );
    let error = check_module(&parse_module(&text))
        .expect_err("the compiler must reject a literal larger than its HIR value representation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one oversized default literal should produce one diagnostic");
    };
    let literal_start = text
        .find(literal)
        .expect("the fixture should contain the oversized literal");

    assert_eq!(
        diagnostic.message(),
        "integer literal exceeds the prototype representation range"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this default `Int` literal is too large for the compiler"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), literal_start);
    assert_eq!(diagnostic.primary().span().len(), literal.len());
}

#[test]
fn a_malformed_digit_separator_is_not_misdiagnosed_as_numeric_overflow() {
    for literal in ["1__0", "999999999999999999999999999999999999999999__0"] {
        let text = format!("func main() -> Int32 {{\n    let _ = {literal}\n    return 0\n}}\n");
        let error = check_module(&parse_module(&text))
            .expect_err("a malformed literal spelling must not enter checked HIR");
        let [diagnostic] = error.diagnostics() else {
            panic!("one malformed literal should produce one diagnostic");
        };
        let literal_start = text
            .find(literal)
            .expect("the fixture should contain its malformed literal");

        assert_eq!(diagnostic.message(), "invalid integer literal spelling");
        assert_eq!(
            diagnostic.primary().message(),
            "this literal does not follow Lace's radix and separator rules"
        );
        assert_span_offsets(
            diagnostic.primary().span(),
            literal_start,
            literal_start + literal.len(),
        );
    }
}

#[test]
fn empty_array_without_element_context_produces_one_actionable_diagnostic() {
    let text = "func main() -> Int32 {\n    let _ = []\n    return 0\n}\n";
    let module = parse_module(text);
    let error = check_module(&module)
        .expect_err("an empty array cannot synthesize its element type without context");
    let [diagnostic] = error.diagnostics() else {
        panic!("missing element-type context should produce exactly one diagnostic");
    };

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "empty array literal has no elements from which to infer a type"
    );

    let empty_array_start = text.find("[]").expect("fixture should contain empty array");
    assert_span_offsets(
        diagnostic.primary().span(),
        empty_array_start,
        empty_array_start + "[]".len(),
    );
    assert!(diagnostic.secondary_labels().is_empty());
    let [note] = diagnostic.notes() else {
        panic!("the diagnostic should suggest a type annotation");
    };
    assert_eq!(
        note.message(),
        "add a type annotation that provides the array element type, such as `let _: Array<_, Int> = []`"
    );
}

#[test]
fn contextual_empty_array_reports_only_the_unsupported_capability() {
    let text = "func main() -> Int32 {\n    return []\n}\n";
    let module = parse_module(text);
    let error = check_module(&module)
        .expect_err("context supplies a type, but contextual empty arrays are not implemented");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unsupported contextual path should produce exactly one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "cannot check an empty array literal against `Int32` yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "contextual empty-array elaboration is not implemented yet"
    );
    assert!(!error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "cannot infer the element type of an empty array literal"
    }));
}

#[test]
fn empty_array_under_an_invalid_expected_type_does_not_cascade() {
    let text = "func main() -> Missing {\n    return []\n}\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("the declared result type is unknown");
    let [diagnostic] = error.diagnostics() else {
        panic!("the invalid expected type should own the only diagnostic");
    };

    assert_eq!(diagnostic.message(), "unknown type `Missing`");
    assert!(!error.diagnostics().iter().any(|diagnostic| {
        diagnostic.message() == "cannot infer the element type of an empty array literal"
    }));
}

#[test]
fn an_unsolved_empty_array_does_not_suppress_a_later_statement_diagnostic() {
    let text = "func main() -> Int32 {\n    let _ = []\n    let _ = missing\n    return 0\n}\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("both independent bad statements should fail");
    let [empty_array, missing_name] = error.diagnostics() else {
        panic!("the two bad statements should each retain one diagnostic");
    };

    assert_eq!(
        empty_array.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert_eq!(
        empty_array.primary().span().start().offset(),
        text.find("[]").unwrap()
    );
    assert_eq!(missing_name.message(), "unknown name `missing`");
    assert_eq!(
        missing_name.primary().span().start().offset(),
        text.find("missing").unwrap()
    );
}

#[test]
fn separate_declarations_do_not_share_empty_array_element_questions() {
    let text = "func first() -> Int32 {\n    let _ = []\n    return 0\n}\n\
                func second() -> Int32 {\n    let _ = []\n    return 0\n}\n";
    let module = parse_module(text);
    let error = check_module(&module).expect_err("each declaration has an unsolved empty array");
    let [first, second] = error.diagnostics() else {
        panic!("each declaration should retain its own missing-context diagnostic");
    };
    let empty_arrays = text
        .match_indices("[]")
        .map(|(offset, _)| offset)
        .collect::<Vec<_>>();

    for (diagnostic, expected_offset) in [first, second].into_iter().zip(empty_arrays) {
        assert_eq!(
            diagnostic.message(),
            "cannot infer the element type of an empty array literal"
        );
        assert_eq!(
            diagnostic.primary().span().start().offset(),
            expected_offset
        );
    }
}

fn assert_span_offsets(span: Span, expected_start: usize, expected_end: usize) {
    assert_eq!(span.start().offset(), expected_start);
    assert_eq!(span.end().offset(), expected_end);
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("source-synthesis-contract.lace", text);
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
        .expect("source-synthesis contract fixture should parse")
}
