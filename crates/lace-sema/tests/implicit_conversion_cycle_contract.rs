//! Public contracts for cyclic and non-composable implicit conversions.
//!
//! Conversion evidence always comes from one exact direct conformance.  A
//! separate validation view may reject concrete declaration cycles or explain
//! that a missing direct edge has a known transitive route, but neither result
//! may become checked conversion evidence.  These tests exercise that boundary
//! through the complete embedded-prelude semantic pipeline.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, CheckedTypeTerm, HIRCallExpression,
    HIRCoercionExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement,
    ModuleSyntaxInput, PreludeSyntaxInput, SemanticError, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn a_concrete_self_loop_is_one_declaration_cycle_diagnostic() {
    let source = "implement ImplicitlyConvertibleTo<Int> for Int {\n\
             func convert_implicitly(this) -> Int { return this }\n\
         }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "a direct Int-to-Int declaration is a concrete self-loop",
    );

    assert_conversion_cycle(&fixture, &error, &[source.find("implement ").unwrap()], 0);
}

#[test]
fn a_two_node_cycle_including_the_prelude_edge_is_reported_once_without_use_cascades() {
    let source = "implement ImplicitlyConvertibleTo<Int32> for Int {\n\
             func convert_implicitly(this) -> Int32 { return 0 }\n\
         }\n\
         func widen_once(value: Int32) -> Int { return value }\n\
         func widen_twice(value: Int32) -> Int { return value }\n\
         func narrow_once(value: Int) -> Int32 { return value }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "the user reverse edge should cycle with the prelude Int32-to-Int edge",
    );

    assert_conversion_cycle(&fixture, &error, &[source.find("implement ").unwrap()], 1);
}

#[test]
fn a_nested_reverse_edge_is_checked_with_its_visible_ancestor_graph() {
    let source = "implement Int {\n\
             implement ImplicitlyConvertibleTo<Int32> for Int {\n\
                 func convert_implicitly(this) -> Int32 { return 0 }\n\
             }\n\
         }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "the nested reverse edge should cycle with the visible prelude edge",
    );

    assert_conversion_cycle(&fixture, &error, &[source.rfind("implement ").unwrap()], 1);
}

#[test]
fn disjoint_self_loops_produce_one_diagnostic_per_component() {
    let source = "implement ImplicitlyConvertibleTo<Int> for Int {\n\
             func convert_implicitly(this) -> Int { return this }\n\
         }\n\
         implement ImplicitlyConvertibleTo<Unit> for Unit {\n\
             func convert_implicitly(this) -> Unit { return this }\n\
         }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "two disconnected self-loops should be diagnosed independently",
    );

    assert_eq!(error.diagnostics().len(), 2);
    assert!(error
        .diagnostics()
        .iter()
        .all(|diagnostic| diagnostic.message() == "implicit conversion declarations form a cycle"));
    let mut starts = error
        .diagnostics()
        .iter()
        .map(|diagnostic| diagnostic.primary().span().start().offset())
        .collect::<Vec<_>>();
    starts.sort_unstable();
    assert_eq!(
        starts,
        source
            .match_indices("implement ")
            .map(|(start, _)| start)
            .collect::<Vec<_>>()
    );
}

#[test]
fn a_longer_component_is_one_order_independent_cycle_diagnostic() {
    let declarations = [
        "implement ImplicitlyConvertibleTo<Unit> for Int {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n",
        "implement ImplicitlyConvertibleTo<Int32> for Unit {\n\
             func convert_implicitly(this) -> Int32 { return 0 }\n\
         }\n",
    ];

    for source in [
        format!("{}{}", declarations[0], declarations[1]),
        format!("{}{}", declarations[1], declarations[0]),
    ] {
        let fixture = Fixture::new(&source);
        let error = expect_semantic_error(
            fixture.check(),
            "Int32-to-Int-to-Unit-to-Int32 should form one three-node component",
        );
        let implementation_starts = source
            .match_indices("implement ")
            .map(|(start, _)| start)
            .collect::<Vec<_>>();

        assert_conversion_cycle(&fixture, &error, &implementation_starts, 1);
    }
}

#[test]
fn a_compound_ground_cycle_is_quarantined_as_one_component() {
    let source = "struct Box<T: Type> { let value: T }\n\
         implement ImplicitlyConvertibleTo<Unit> for Box<Int> {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         implement ImplicitlyConvertibleTo<Box<Int>> for Unit {\n\
             func convert_implicitly(this) -> Box<Int> { return Box<Int>(value: 0) }\n\
         }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "Box<Int>-to-Unit-to-Box<Int> should be quarantined as one concrete cycle",
    );
    let implementation_starts = source
        .match_indices("implement ")
        .map(|(start, _)| start)
        .collect::<Vec<_>>();

    assert_conversion_cycle(&fixture, &error, &implementation_starts, 0);
}

#[test]
fn a_generic_direct_provider_cannot_define_itself_through_its_own_conversion() {
    let source = "implement<T: Type> ImplicitlyConvertibleTo<Int> for T {\n\
             func convert_implicitly(this) -> Int { return this }\n\
         }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "the generic conversion member recursively selects its own source template",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("generic conversion self-dependency should produce one focused diagnostic");
    };

    assert!(diagnostic.message().contains("implicit conversion"));
    assert!(diagnostic.message().contains("itself"));
    assert_eq!(
        diagnostic.primary().span().source_id(),
        fixture.user_source_id
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.rfind("this").unwrap(),
        "the recursive use, rather than the generic declaration as a whole, owns the primary label"
    );
    assert!(diagnostic.primary().message().contains("implementation"));
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert_eq!(
        diagnostic.secondary_labels()[0].span().start().offset(),
        source.find("implement").unwrap()
    );
}

#[test]
fn a_lexical_fallback_cannot_use_the_conversion_template_whose_body_it_supplies() {
    let source = "func convert_implicitly(this: Int32) -> Int { return this }\n\
         implement ImplicitlyConvertibleTo<Int> for Int32 {}\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "a fallback requirement body cannot justify itself through its conformance",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("fallback self-dependency should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "implicit conversion implementation depends on itself"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.find("this }").unwrap()
    );
    assert_eq!(diagnostic.secondary_labels().len(), 1);
    assert_eq!(
        diagnostic.secondary_labels()[0].span().start().offset(),
        source.find("implement ").unwrap()
    );
}

#[test]
fn a_nested_provider_does_not_make_its_outer_fallback_body_recursive() {
    let checked = check(
        "func convert_implicitly(this: Int32) -> Int { return this }\n\
         implement Int {\n\
             implement ImplicitlyConvertibleTo<Int> for Int32 {}\n\
         }\n",
    )
    .expect(
        "a nested provider that is invisible from a fallback body cannot make that body recursive",
    );

    assert_eq!(
        checked.protocols().witness_count(),
        1,
        "the fallback body should retain only its use of the visible prelude conversion"
    );
}

#[test]
fn an_unrelated_interface_member_can_use_the_standard_conversion() {
    let checked = check(
        "interface Widening {\n\
             func widen(this) -> Int\n\
         }\n\
         implement Widening for Int32 {\n\
             func widen(this) -> Int { return this }\n\
         }\n",
    )
    .expect("an unrelated active conformance must not look like conversion recursion");

    assert_eq!(
        checked.protocols().witness_count(),
        1,
        "checking the member body should commit only the standard Int32-to-Int conversion"
    );
}

#[test]
fn a_known_indirect_path_explains_that_a_direct_declaration_is_missing() {
    let source = "implement ImplicitlyConvertibleTo<Unit> for Int {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func compose(value: Int32) -> Unit { return value }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "Int32-to-Int-to-Unit is diagnostic context, not conversion evidence",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("one missing direct edge should produce one non-composition diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "implicit conversion from `Int32` to `Unit` requires a direct declaration"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "visible transitive conversion paths are not admissible evidence"
    );
    assert_eq!(diagnostic.primary().span().len(), "value".len());
    assert_eq!(diagnostic.secondary_labels().len(), 2);
    assert_eq!(
        diagnostic.secondary_labels()[0].span().source_id(),
        fixture.prelude_source_id,
        "the path should be presented from Int32 through the prelude edge first"
    );
    assert_eq!(
        diagnostic.secondary_labels()[1].span().source_id(),
        fixture.user_source_id,
        "the user Int-to-Unit declaration should complete the path"
    );
    assert!(diagnostic
        .secondary_labels()
        .iter()
        .all(|label| label.message().contains("path")));
}

#[test]
fn a_terminal_overload_rejection_preserves_the_missing_direct_edge_explanation() {
    let source = "implement ImplicitlyConvertibleTo<Unit> for Int {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func consume(value: Unit) -> Unit { return value }\n\
         func caller(value: Int32) -> Unit { return consume(value) }\n";
    let fixture = Fixture::new(source);
    let error = expect_semantic_error(
        fixture.check(),
        "a sole rejected call candidate should retain its diagnostic-only path",
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("the terminal call boundary should own one conversion diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "implicit conversion from `Int32` to `Unit` requires a direct declaration"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source.rfind("value").unwrap()
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
}

#[test]
fn a_direct_edge_wins_beside_an_irrelevant_longer_path_and_retains_its_provider() {
    let source = "implement ImplicitlyConvertibleTo<Unit> for Int {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         implement ImplicitlyConvertibleTo<Unit> for Int32 {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func convert(value: Int32) -> Unit { return value }\n";
    let fixture = Fixture::new(source);
    let checked = fixture
        .check()
        .expect("the exact Int32-to-Unit edge must win before path explanation runs");
    let conversion = returned_user_conversion(user_function_named(&checked, "convert"));
    let TypeConvertibilityWitness::UserDefined(evidence) = conversion.witness() else {
        panic!("the direct edge should remain explicit user-defined conversion evidence");
    };
    let witness = checked
        .protocols()
        .witness(evidence.conformance_witness())
        .expect("the HIR conversion should retain its exact conformance provider");
    let provider_content = checked
        .declarations()
        .content(witness.implementation().content())
        .expect("the selected provider should remain indexed");
    let provider_span = checked
        .declarations()
        .declaration_span_for_binding(provider_content.binding())
        .expect("the selected user provider should retain its declaration span");

    assert_eq!(evidence.source_type(), checked.types().int32());
    assert_eq!(evidence.destination_type(), checked.types().unit());
    assert_eq!(provider_span.source_id(), fixture.user_source_id);
    assert_eq!(
        provider_span.start().offset(),
        source.rfind("implement ").unwrap()
    );
    assert_eq!(
        checked.protocols().witness_count(),
        1,
        "the two path edges must not acquire witnesses while the direct edge is selected"
    );
}

#[test]
fn an_unselected_overload_path_is_diagnostic_free_and_commits_no_witness() {
    for overloads in [
        "func choose(value: Unit) -> Int32 { return 0 }\n\
         func choose(value: Int32) -> Int32 { return value }\n",
        "func choose(value: Int32) -> Int32 { return value }\n\
         func choose(value: Unit) -> Int32 { return 0 }\n",
    ] {
        let checked = check(&format!(
            "implement ImplicitlyConvertibleTo<Unit> for Int {{\n\
                 func convert_implicitly(this) -> Unit {{}}\n\
             }}\n\
             {overloads}\
             func caller(value: Int32) -> Int32 {{ return choose(value) }}\n"
        ))
        .expect("the identity overload should discard the other candidate's path explanation");
        let call = returned_call(user_function_named(&checked, "caller"));
        let selected =
            overloaded_function_with_parameter_type(&checked, "choose", checked.types().int32());

        assert_eq!(call.callee(), selected.declaration());
        assert_eq!(
            checked.protocols().witness_count(),
            0,
            "a diagnostic-only path from an unselected candidate must commit no evidence"
        );
    }
}

fn assert_conversion_cycle(
    fixture: &Fixture,
    error: &SemanticError,
    expected_user_provider_starts: &[usize],
    expected_prelude_providers: usize,
) {
    let [diagnostic] = error.diagnostics() else {
        panic!("one strongly connected component should produce one diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "implicit conversion declarations form a cycle"
    );
    let labels = std::iter::once(diagnostic.primary())
        .chain(diagnostic.secondary_labels().iter())
        .collect::<Vec<_>>();
    assert_eq!(
        labels.len(),
        expected_user_provider_starts.len() + expected_prelude_providers
    );
    assert!(labels.iter().all(|label| label.message().contains("cycle")));

    let mut user_starts = labels
        .iter()
        .filter(|label| label.span().source_id() == fixture.user_source_id)
        .map(|label| label.span().start().offset())
        .collect::<Vec<_>>();
    user_starts.sort_unstable();
    let mut expected_user_provider_starts = expected_user_provider_starts.to_vec();
    expected_user_provider_starts.sort_unstable();
    assert_eq!(user_starts, expected_user_provider_starts);
    assert_eq!(
        labels
            .iter()
            .filter(|label| label.span().source_id() == fixture.prelude_source_id)
            .count(),
        expected_prelude_providers
    );
    assert_eq!(
        diagnostic.primary().span().source_id(),
        fixture.user_source_id,
        "a user declaration should be the primary label when the prelude also participates"
    );
}

fn expect_semantic_error(
    result: Result<CheckedProgram, SemanticError>,
    missing_error_message: &str,
) -> SemanticError {
    match result {
        Ok(_) => panic!("{missing_error_message}"),
        Err(error) => error,
    }
}

fn returned_user_conversion(function: &HIRFunction) -> &HIRCoercionExpression {
    let returned = returned_expression(function);
    let HIRExpression::Coercion(conversion) = returned else {
        panic!("the function should return one explicitly checked conversion");
    };
    assert!(matches!(
        conversion.witness(),
        TypeConvertibilityWitness::UserDefined(_)
    ));
    conversion
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain exactly one return statement");
    };
    statement.expression()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let mut expression = returned_expression(function);
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture function should return a selected call");
    };
    call
}

fn user_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let mut functions = ordinary_functions_named(checked, name).into_iter();
    let function = functions
        .next()
        .unwrap_or_else(|| panic!("checked user HIR should contain `{name}`"));
    assert!(functions.next().is_none(), "`{name}` should be unique");
    function
}

fn overloaded_function_with_parameter_type<'program>(
    checked: &'program CheckedProgram,
    name: &str,
    parameter_type: CheckedTypeTerm,
) -> &'program HIRFunction {
    ordinary_functions_named(checked, name)
        .into_iter()
        .find(|function| {
            matches!(function.parameters(), [parameter] if parameter.checked_type() == parameter_type)
        })
        .unwrap_or_else(|| {
            panic!("`{name}` should have an overload with the requested parameter type")
        })
}

fn ordinary_functions_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

struct Fixture {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
    prelude_source_id: SourceID,
    user_source_id: SourceID,
}

impl Fixture {
    fn new(user_text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_source_id =
            sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
        let user_source_id =
            sources.add_source("implicit-conversion-cycle-contract.lace", user_text);
        let prelude = parse_module(&sources, prelude_source_id);
        let user = parse_module(&sources, user_source_id);

        Self {
            _sources: sources,
            kernel,
            prelude,
            user,
            prelude_source_id,
            user_source_id,
        }
    }

    fn check(&self) -> Result<CheckedProgram, SemanticError> {
        check_modules_with_prelude_and_scraps(
            KernelSyntaxInput::new(self.kernel.module()),
            PreludeSyntaxInput::new(&self.prelude),
            &[ModuleSyntaxInput::new(0, &self.user)],
            &[],
            &[],
        )
    }
}

fn check(text: &str) -> Result<CheckedProgram, SemanticError> {
    Fixture::new(text).check()
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources
        .source(source_id)
        .expect("fixture source should remain registered");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the fixture should form one source span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("fixture should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("fixture should parse")
}
