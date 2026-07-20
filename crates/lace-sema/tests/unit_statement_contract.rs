//! Public checked-HIR contracts for Unit values and expression statements.
//!
//! A zero-element tuple supplies Lace's unique Unit value. A bare `return`
//! supplies the same value and then follows ordinary contextual coercion.
//! Expression statements take the complementary path: they synthesize without
//! a destination type and are admitted only after that source meaning is known.
//! These tests observe those distinctions through semantic checking rather than
//! private elaboration drafts.

use lace_diagnostics::Severity;
use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, CheckedProgram, HIRDeclaration, HIRExpression, HIRFunction,
    HIRStatement, TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager, Span};
use lace_syntax::ModuleSyntax;

#[test]
fn unit_values_and_expression_statements_preserve_checked_source_intent() {
    let source = "alias Done = Unit\n\
                  func make_done() -> Done { return () }\n\
                  func use_done() -> Unit {\n\
                      ()\n\
                      make_done()\n\
                      return\n\
                  }\n";
    let checked = check(source).expect("Unit values and Unit expression statements should check");
    let make_done = function_named(&checked, "make_done");
    let use_done = function_named(&checked, "use_done");

    assert_eq!(make_done.return_type(), checked.types().unit());
    assert_eq!(use_done.return_type(), checked.types().unit());

    let [HIRStatement::Return(explicit_return)] = make_done.body().statements() else {
        panic!("make_done should retain its explicit return");
    };
    let HIRExpression::Coercion(explicit_identity) = explicit_return.expression() else {
        panic!("returning `()` to Unit should retain identity evidence");
    };
    assert!(matches!(
        explicit_identity.witness(),
        TypeConvertibilityWitness::Identity(_)
    ));
    let HIRExpression::Unit(explicit_unit) = explicit_identity.operand() else {
        panic!("the explicit zero-element tuple should become a Unit value");
    };
    assert_eq!(explicit_unit.checked_type(), checked.types().unit());
    let explicit_unit_start = source
        .find("return ()")
        .expect("the explicit return should occur in the fixture")
        + "return ".len();
    assert_source_extent(explicit_unit.span(), explicit_unit_start, 2);

    let [HIRStatement::Expression(unit_statement), HIRStatement::Expression(call_statement), HIRStatement::Return(bare_return)] =
        use_done.body().statements()
    else {
        panic!("use_done should preserve two plain expressions and one return");
    };
    let HIRExpression::Unit(statement_unit) = unit_statement.expression() else {
        panic!("the first expression statement should retain its Unit value");
    };
    assert_eq!(statement_unit.checked_type(), checked.types().unit());
    let statement_unit_start = source
        .find("\n()")
        .expect("the Unit statement should occur in the fixture")
        + "\n".len();
    assert_source_extent(statement_unit.span(), statement_unit_start, 2);

    let HIRExpression::Call(call) = call_statement.expression() else {
        panic!("the second expression statement should retain the Unit-returning call");
    };
    assert_eq!(call.callee(), make_done.declaration());
    assert_eq!(call.checked_type(), checked.types().unit());

    let HIRExpression::Coercion(bare_identity) = bare_return.expression() else {
        panic!("bare return should pass synthesized Unit through ordinary coercion");
    };
    assert!(matches!(
        bare_identity.witness(),
        TypeConvertibilityWitness::Identity(_)
    ));
    let HIRExpression::Unit(synthetic_unit) = bare_identity.operand() else {
        panic!("bare return should retain a synthesized Unit operand");
    };
    assert_eq!(synthetic_unit.checked_type(), checked.types().unit());
    let bare_return_start = source
        .rfind("return")
        .expect("the bare return should occur in the fixture");
    assert_source_extent(synthetic_unit.span(), bare_return_start, "return".len());

    assert_eq!(
        dump_hir_program(&checked),
        concat!(
            "module\n",
            "  function make_done -> Unit\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Unit\n",
            "          unit : Unit\n",
            "  function use_done -> Unit\n",
            "    block\n",
            "      expression statement\n",
            "        unit : Unit\n",
            "      expression statement\n",
            "        call make_done : Unit\n",
            "      return\n",
            "        coercion identity : Unit\n",
            "          unit : Unit\n",
        )
    );
}

#[test]
fn zero_element_tuple_type_syntax_resolves_to_canonical_unit() {
    let checked = check("func keep_unit(value: ()) -> () { return value }\n")
        .expect("zero-element tuple type syntax should denote Unit");
    let keep_unit = function_named(&checked, "keep_unit");
    let [parameter] = keep_unit.parameters() else {
        panic!("keep_unit should retain its Unit parameter");
    };

    assert_eq!(parameter.checked_type(), checked.types().unit());
    assert_eq!(keep_unit.return_type(), checked.types().unit());
}

#[test]
fn zero_element_tuple_type_syntax_resolves_inside_a_generic_telescope() {
    let checked = check("func generic_unit<Value: ()>() -> () { return Value }\n")
        .expect("zero-element tuple type syntax should type a generic value parameter");
    let [HIRDeclaration::Generic(generic)] = checked.modules()[0].declarations() else {
        panic!("generic_unit should retain its generic HIR wrapper");
    };
    let [parameter] = generic.parameters() else {
        panic!("generic_unit should retain one generic value parameter");
    };
    let HIRDeclaration::Function(function) = generic.inner_declaration() else {
        panic!("generic_unit should wrap its function declaration");
    };

    assert_eq!(parameter.declared_type(), checked.types().unit());
    assert_eq!(function.return_type(), checked.types().unit());
}

#[test]
fn expression_statement_overload_selection_receives_no_unit_destination() {
    let error = check(
        "func choose(value: Int32) -> Unit { return }\n\
         func choose(value: Int32) -> Int32 { return value }\n\
         func caller(value: Int32) -> Unit {\n\
             choose(value)\n\
             return\n\
         }\n",
    )
    .expect_err("a result-only overload set needs context that an expression statement omits");
    let [diagnostic] = error.diagnostics() else {
        panic!("the context-free call should produce one ambiguity diagnostic");
    };

    assert_eq!(diagnostic.message(), "call to `choose` is ambiguous");
    assert!(!error
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message().contains("expression statement must")));
}

#[test]
fn unresolved_expression_statement_context_remains_owned_by_its_inference_root() {
    let error = check("func unresolved() -> Unit {\n    []\n    return\n}\n")
        .expect_err("an empty array cannot synthesize its element type");
    let [diagnostic] = error.diagnostics() else {
        panic!("the unresolved expression should retain one root-owned diagnostic");
    };

    assert_eq!(diagnostic.severity(), Severity::Error);
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
    assert!(!error
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.message().contains("expression statement must")));
}

fn check(source: &str) -> Result<CheckedProgram, lace_sema::SemanticError> {
    check_module(&parse_module(source))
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
    let source_id = sources.add_source("unit-statement-contract.lace", source);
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
