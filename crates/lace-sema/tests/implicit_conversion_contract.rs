//! End-to-end contracts for the prelude-defined implicit conversion relation.
//!
//! The semantic kernel knows how to execute the primitive widening operation,
//! but the language-level relationship between `Int32` and `Int` belongs to
//! the checked prelude. These tests therefore compile the embedded prelude and
//! user source together. They observe the source-facing coercion contexts and
//! the durable semantic identities retained for later lowering; they do not
//! repeat conversion lookup from declaration spellings.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, CompileTimeNormalForm,
    ConformanceWitnessID, DeclContentKind, DeclOrigin, HIRCallExpression, HIRCoercionExpression,
    HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, KernelIntrinsic, ModuleSyntaxInput,
    PreludeSyntaxInput, RequirementImplementation, SemanticError, SemanticFact, SemanticQuery,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn the_standard_widening_edge_applies_to_a_return_and_retains_executable_evidence() {
    let source = "func widen(value: Int32) -> Int { return value }\n";
    let checked = Fixture::new(source)
        .check()
        .expect("the embedded prelude should define the Int32-to-Int widening edge");
    let widen = user_function_named(&checked, "widen");
    let conversion = returned_expression(widen);
    assert_source_extent(conversion, source, "value");
    let (conformance, mapping) = assert_standard_widening(&checked, conversion);

    let committed = checked
        .protocols()
        .witness(conformance)
        .expect("user-defined conversion evidence should commit one conformance witness");
    assert_eq!(committed.requirement_implementations(), &[mapping]);

    let role = checked.prelude().unwrap().roles().implicit_conversion();
    assert_eq!(
        mapping.requirement().content(),
        role.conversion_requirement().content()
    );
    let implementation_binding = checked
        .declarations()
        .binding_for_reference(mapping.implementation())
        .expect("the selected conversion member should remain indexed");
    assert!(matches!(
        implementation_binding.origin(),
        DeclOrigin::Prelude(_)
    ));

    assert_prelude_conversion_calls_widening_intrinsic(&checked, mapping);
}

#[test]
fn the_standard_widening_edge_applies_to_a_direct_call_argument() {
    let checked = Fixture::new(
        "func consume(value: Int) -> Int { return value }\n\
         func caller(value: Int32) -> Int { return consume(value) }\n",
    )
    .check()
    .expect("an Int parameter should accept an Int32 argument through the prelude edge");
    let call = returned_call(user_function_named(&checked, "caller"));
    let [argument] = call.arguments() else {
        panic!("consume should retain its one checked argument");
    };

    assert_eq!(
        call.callee(),
        user_function_named(&checked, "consume").declaration()
    );
    assert_standard_widening(&checked, argument);
}

#[test]
fn a_conditional_retains_the_user_defined_conversion_selected_for_its_condition() {
    let checked = Fixture::new(
        "implement ImplicitlyConvertibleTo<Bool> for Int32 {\n\
             func convert_implicitly(this) -> Bool { return true }\n\
         }\n\
         func test(value: Int32) -> Unit { if value {} }\n",
    )
    .check()
    .expect("an ordinary visible Int32-to-Bool conversion should adapt a condition");
    let test = user_function_named(&checked, "test");
    let [HIRStatement::Conditional(conditional)] = test.body().statements() else {
        panic!("test should retain its one checked conditional statement");
    };
    let [arm] = conditional.arms() else {
        panic!("a direct if should retain one condition-bearing arm");
    };
    let HIRExpression::Coercion(coercion) = arm.condition() else {
        panic!("the checked condition should retain explicit conversion HIR");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = coercion.witness() else {
        panic!("the visible Int32-to-Bool edge should remain explicit evidence");
    };

    assert_eq!(witness.source_type(), checked.types().int32());
    assert_eq!(witness.destination_type(), checked.types().bool_type());
    assert_eq!(coercion.operand().checked_type(), checked.types().int32());
    assert_eq!(coercion.checked_type(), checked.types().bool_type());
}

#[test]
fn an_ascription_uses_the_same_standard_widening_evidence() {
    let source = "func ascribe(value: Int32) -> Int { return value as Int }\n";
    let checked = Fixture::new(source)
        .check()
        .expect("`as` should expose the ordinary implicit-coercion bottleneck");
    let returned = returned_expression(user_function_named(&checked, "ascribe"));
    let conversion = find_user_defined_coercion(returned)
        .expect("the ascribed expression should retain its user-defined conversion");

    assert_source_extent(returned, source, "value as Int");
    assert_source_extent(
        &HIRExpression::Coercion(Box::new(conversion.clone())),
        source,
        "value as Int",
    );

    assert_standard_widening(
        &checked,
        &HIRExpression::Coercion(Box::new(conversion.clone())),
    );
}

#[test]
fn an_ascribed_contextual_literal_retains_the_complete_ascription_extent() {
    let source = "func ascribe_literal() -> Int { return 0 as Int }\n";
    let checked = Fixture::new(source)
        .check()
        .expect("an ascription should materialize a contextual integer literal");
    let returned = returned_expression(user_function_named(&checked, "ascribe_literal"));

    assert_source_extent(returned, source, "0 as Int");
    let HIRExpression::Coercion(return_coercion) = returned else {
        panic!("the return context should retain identity evidence");
    };
    let HIRExpression::Coercion(ascription) = return_coercion.operand() else {
        panic!("literal ascription should retain its own identity evidence");
    };
    assert_source_extent(
        &HIRExpression::Coercion(ascription.clone()),
        source,
        "0 as Int",
    );
}

#[test]
fn user_source_cannot_call_the_prelude_only_kernel_intrinsic() {
    let error = Fixture::new(
        "func escape(value: Int32) -> Int { return __lace_widen_int32_to_int(value) }\n",
    )
    .check()
    .expect_err("kernel intrinsics should not enter lookup from a user declaration body");
    let [diagnostic] = error.diagnostics() else {
        panic!("one inaccessible intrinsic reference should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "unknown name `__lace_widen_int32_to_int`"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "name is not bound in this scope"
    );
}

#[test]
fn a_same_named_free_function_cannot_spoof_the_prelude_conversion_requirement() {
    let checked = Fixture::new(
        "func convert_implicitly(value: Int32) -> Int { return 0 }\n\
         func widen(value: Int32) -> Int { return value }\n",
    )
    .check()
    .expect("the prelude conformance, not same-named lookup, should define conversion");
    let free_function = user_function_named(&checked, "convert_implicitly");
    let (_, mapping) = assert_standard_widening(
        &checked,
        returned_expression(user_function_named(&checked, "widen")),
    );

    assert_ne!(mapping.implementation(), free_function.declaration());
    assert_ne!(
        mapping.implementation().content(),
        free_function.declaration_content()
    );
}

#[test]
fn the_standard_widening_edge_does_not_imply_a_reverse_conversion() {
    let error = Fixture::new("func narrow(value: Int) -> Int32 { return value }\n")
        .check()
        .expect_err("the prelude edge is directed and must not be searched in reverse");
    let [diagnostic] = error.diagnostics() else {
        panic!("one impossible return coercion should produce one focused diagnostic");
    };

    assert_eq!(diagnostic.message(), "expected `Int32`, found `Int`");
    assert_eq!(
        diagnostic.primary().message(),
        "expression has the wrong type"
    );
}

#[test]
fn an_overlapping_direct_conformance_is_ambiguous_and_commits_neither_witness() {
    let error = Fixture::new(
        "implement ImplicitlyConvertibleTo<Int> for Int32 {\n\
             func convert_implicitly(this) -> Int { return 0 }\n\
         }\n\
         func widen(value: Int32) -> Int { return value }\n",
    )
    .check()
    .expect_err("two visible direct proofs of the conversion proposition should be ambiguous");
    let [diagnostic] = error.diagnostics() else {
        panic!("ambiguous conversion lookup should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "implicit conversion from `Int32` to `Int` is ambiguous"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "more than one visible conformance proves `Int32: ImplicitlyConvertibleTo<Int>`"
    );
}

#[test]
fn implicit_conversion_search_never_composes_two_user_defined_edges() {
    let error = Fixture::new(
        "implement ImplicitlyConvertibleTo<Unit> for Int {\n\
             func convert_implicitly(this) -> Unit {}\n\
         }\n\
         func compose(value: Int32) -> Unit { return value }\n",
    )
    .check()
    .expect_err("Int32-to-Int followed by Int-to-Unit must not form one implicit conversion");
    let [diagnostic] = error.diagnostics() else {
        panic!("one forbidden composed conversion should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "implicit conversion from `Int32` to `Unit` requires a direct declaration"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "visible transitive conversion paths are not admissible evidence"
    );
    assert_eq!(diagnostic.secondary_labels().len(), 2);
}

#[test]
fn a_bare_return_uses_the_ordinary_user_defined_conversion_path() {
    let checked = Fixture::new(
        "implement ImplicitlyConvertibleTo<Int> for Unit {\n\
             func convert_implicitly(this) -> Int { return 0 }\n\
         }\n\
         func converted() -> Int { return }\n",
    )
    .check()
    .expect("a visible Unit-to-Int conversion should admit a bare return");
    let returned = returned_expression(user_function_named(&checked, "converted"));
    let HIRExpression::Coercion(conversion) = returned else {
        panic!("bare return should retain the selected Unit conversion");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = conversion.witness() else {
        panic!("the Unit-to-Int edge should remain explicit user-defined evidence");
    };
    let HIRExpression::Unit(unit) = conversion.operand() else {
        panic!("bare return should synthesize an ordinary Unit operand");
    };

    assert_eq!(unit.checked_type(), checked.types().unit());
    assert_eq!(witness.source_type(), checked.types().unit());
    assert_eq!(witness.destination_type(), checked.types().int());
}

struct Fixture {
    _sources: SourceManager,
    kernel: lace_frontend_test_support::ParsedPlainModule,
    prelude: ModuleSyntax,
    user: ModuleSyntax,
}

impl Fixture {
    fn new(user_text: &str) -> Self {
        let mut sources = SourceManager::new();
        let kernel = parse_standard_kernel(&mut sources);
        let prelude_source =
            sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
        let user_source = sources.add_source("implicit-conversion-contract.lace", user_text);
        let prelude = parse_module(&sources, prelude_source);
        let user = parse_module(&sources, user_source);

        Self {
            _sources: sources,
            kernel,
            prelude,
            user,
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

fn user_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    let mut functions = user_functions_named(checked, name).into_iter();
    let function = functions
        .next()
        .unwrap_or_else(|| panic!("checked user HIR should contain `{name}`"));
    assert!(functions.next().is_none(), "`{name}` should be unique");
    function
}

fn user_functions_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> Vec<&'program HIRFunction> {
    checked
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .filter_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .collect()
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the fixture function should contain one return statement");
    };
    statement.expression()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let expression = strip_identity_coercions(returned_expression(function));
    let HIRExpression::Call(call) = expression else {
        panic!("the fixture function should return a checked call");
    };
    call
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    expression
}

fn find_user_defined_coercion(expression: &HIRExpression) -> Option<&HIRCoercionExpression> {
    let HIRExpression::Coercion(coercion) = expression else {
        return None;
    };
    match coercion.witness() {
        TypeConvertibilityWitness::UserDefined(_) => Some(coercion),
        TypeConvertibilityWitness::Identity(_) | TypeConvertibilityWitness::TrueSubtype(_) => {
            find_user_defined_coercion(coercion.operand())
        }
    }
}

fn assert_source_extent(expression: &HIRExpression, source: &str, expected: &str) {
    let expected_start = source
        .rfind(expected)
        .unwrap_or_else(|| panic!("fixture should contain `{expected}`"));

    assert_eq!(expression.span().start().offset(), expected_start);
    assert_eq!(expression.span().len(), expected.len());
}

fn assert_standard_widening(
    checked: &CheckedProgram,
    expression: &HIRExpression,
) -> (ConformanceWitnessID, RequirementImplementation) {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("the adapted expression should preserve explicit coercion HIR");
    };
    let TypeConvertibilityWitness::UserDefined(witness) = coercion.witness() else {
        panic!("Int32-to-Int should retain prelude-defined conversion evidence");
    };

    assert_eq!(witness.source_type(), checked.types().int32());
    assert_eq!(witness.destination_type(), checked.types().int());
    assert_eq!(coercion.witness().source_type(), checked.types().int32());
    assert_eq!(coercion.witness().destination_type(), checked.types().int());
    assert_eq!(coercion.operand().checked_type(), checked.types().int32());
    assert_eq!(coercion.checked_type(), checked.types().int());

    let conformance = witness.conformance_witness();
    let mapping = witness.requirement_implementation();
    let committed = checked
        .protocols()
        .witness(conformance)
        .expect("the HIR evidence should reference a committed witness");
    let proposition = checked
        .protocols()
        .proposition(committed.proposition())
        .expect("the witness should reference a committed proposition");
    let role = checked.prelude().unwrap().roles().implicit_conversion();

    assert_eq!(proposition.constructor(), role.constructor());
    let [source, destination] = proposition.arguments() else {
        panic!("the conversion proposition should retain [This, Destination]");
    };
    let CompileTimeNormalForm::Concrete(source) = source else {
        panic!("the ground conversion source should normalize to a concrete type");
    };
    let CompileTimeNormalForm::Concrete(destination) = destination else {
        panic!("the ground conversion destination should normalize to a concrete type");
    };
    assert_eq!(
        source.as_type_value(),
        Some(checked.types().int32().type_id())
    );
    assert_eq!(
        destination.as_type_value(),
        Some(checked.types().int().type_id())
    );
    assert_eq!(
        mapping.requirement().content(),
        role.conversion_requirement().content()
    );
    assert_eq!(committed.requirement_implementations(), &[mapping]);

    (conformance, mapping)
}

fn assert_prelude_conversion_calls_widening_intrinsic(
    checked: &CheckedProgram,
    mapping: RequirementImplementation,
) {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::CheckedFunction(
            mapping.implementation().content(),
        ))
        .expect("the selected prelude conversion member should retain checked HIR");
    let SemanticFact::CheckedFunction(Some(function)) = record.fact() else {
        panic!("the selected prelude conversion member should have a valid body");
    };
    let call = returned_call(function);
    let content = checked
        .declarations()
        .content(call.callee().content())
        .expect("the conversion hook should retain kernel declaration content");
    let DeclContentKind::KernelIntrinsic(intrinsic) = content.kind() else {
        panic!("the prelude widening implementation should call a kernel intrinsic");
    };
    let binding = checked
        .declarations()
        .binding(content.binding())
        .expect("the kernel intrinsic should belong to an indexed binding");

    assert_eq!(
        call.callee(),
        checked
            .kernel()
            .intrinsic_declarations()
            .declaration(KernelIntrinsic::WidenInt32ToInt),
        "the standard conversion must call the trusted kernel declaration",
    );
    assert_eq!(intrinsic.intrinsic(), KernelIntrinsic::WidenInt32ToInt);
    assert!(matches!(binding.origin(), DeclOrigin::Kernel(_)));
}
