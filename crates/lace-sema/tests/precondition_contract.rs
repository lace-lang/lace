//! Checked-HIR contracts for the ordinary standard precondition operation.
//!
//! The public operation is an ordinary prelude function with a `Unit` result.
//! Its true path returns that result, while its false path reaches one exact
//! authenticated kernel call whose flow is untargeted noncontinuation. The
//! distinction is semantic identity, not spelling: a same-named user function
//! remains an ordinary returning callable.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, CheckedProgram, DeclContentKind, DeclOrigin, DeclRef,
    HIRDeclaration, HIRExpression, HIRFunction, HIRFunctionCompletion, HIRStatement,
    KernelIntrinsic, KernelSyntaxInput, ModuleSyntaxInput, NameLookup, PreludeSyntaxInput,
    SemanticFact, SemanticQuery, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn standard_precondition_has_unit_result_and_one_authenticated_failure_path() {
    let checked = check("");
    let declaration = unique_in_scope(
        &checked,
        checked.declarations().prelude_scope(),
        "precondition",
    );
    let function = checked_function(&checked, declaration);

    let [condition] = function.parameters() else {
        panic!("precondition should receive one condition");
    };
    assert_eq!(condition.checked_type(), checked.types().bool_type());
    assert_eq!(function.return_type(), checked.types().unit());
    assert!(matches!(
        checked
            .declarations()
            .binding_for_reference(declaration)
            .expect("the precondition binding should resolve")
            .origin(),
        DeclOrigin::Prelude(_)
    ));

    let [HIRStatement::Conditional(conditional), HIRStatement::Expression(failure)] =
        function.body().statements()
    else {
        panic!("precondition should first test its condition and then trap");
    };
    let [arm] = conditional.arms() else {
        panic!("precondition should have one condition-bearing arm");
    };
    assert!(conditional.else_block().is_none());
    let [HIRStatement::Return(returned)] = arm.body().statements() else {
        panic!("the successful arm should explicitly return Unit");
    };
    assert_eq!(returned.expression().checked_type(), checked.types().unit());
    assert!(conditional.control_flow_summary().has_normal_continuation());

    let HIRExpression::Call(trap) = failure.expression() else {
        panic!("the failure statement should retain one direct kernel call");
    };
    assert!(trap.arguments().is_empty());
    assert_eq!(trap.checked_type(), checked.types().unit());
    assert_eq!(
        trap.callee(),
        checked
            .kernel()
            .intrinsic_declarations()
            .declaration(KernelIntrinsic::Trap),
    );
    let trap_content = checked
        .declarations()
        .content(trap.callee().content())
        .expect("the trap declaration should resolve");
    assert!(matches!(
        trap_content.kind(),
        DeclContentKind::KernelIntrinsic(intrinsic)
            if intrinsic.intrinsic() == KernelIntrinsic::Trap
    ));
    assert!(!failure.control_flow_summary().has_normal_continuation());
    assert!(failure
        .control_flow_summary()
        .has_untargeted_noncontinuation());
    assert!(!function
        .body()
        .control_flow_summary()
        .has_normal_continuation());
    assert_eq!(function.body().control_flow_summary().transfers().len(), 1);
    assert!(function
        .body()
        .control_flow_summary()
        .has_untargeted_noncontinuation());
    assert!(matches!(
        function.completion(),
        HIRFunctionCompletion::ClosingBraceUnreachable
    ));
}

#[test]
fn a_user_call_evaluates_one_argument_and_selects_the_ordinary_wrapper() {
    let checked = check("func require(condition: Bool) { precondition(condition) }\n");
    let precondition = unique_in_scope(
        &checked,
        checked.declarations().prelude_scope(),
        "precondition",
    );
    let require = user_function_named(&checked, "require");
    let [HIRStatement::Expression(statement)] = require.body().statements() else {
        panic!("require should contain one expression statement");
    };
    let HIRExpression::Call(call) = statement.expression() else {
        panic!("require should retain an ordinary call");
    };
    assert_eq!(call.callee(), precondition);
    let [argument] = call.arguments() else {
        panic!("the checked call should retain exactly one argument");
    };
    let HIRExpression::ParameterReference(reference) = strip_identity_coercions(argument.value())
    else {
        panic!("the condition should be evaluated as one direct parameter reference");
    };
    assert_eq!(
        reference.declaration(),
        require.parameters()[0].declaration()
    );
    assert_eq!(call.checked_type(), checked.types().unit());
    assert!(statement.control_flow_summary().has_normal_continuation());
}

#[test]
fn a_same_named_user_function_remains_an_ordinary_returning_callable() {
    let checked = check(
        "func __lace_trap() {}\n\
         func counterfeit() -> Int32 { __lace_trap(); return 7 }\n",
    );
    let counterfeit = user_function_named(&checked, "counterfeit");
    let [HIRStatement::Expression(statement), HIRStatement::Return(_)] =
        counterfeit.body().statements()
    else {
        panic!("the counterfeit call should continue to the explicit return");
    };
    let HIRExpression::Call(call) = statement.expression() else {
        panic!("the counterfeit statement should retain one call");
    };
    let binding = checked
        .declarations()
        .binding_for_reference(call.callee())
        .expect("the selected user declaration should resolve");
    assert!(matches!(binding.origin(), DeclOrigin::Source(_)));
    assert!(matches!(
        checked
            .declarations()
            .content(call.callee().content())
            .expect("the user callable should resolve")
            .kind(),
        DeclContentKind::Function(_)
    ));
    assert!(statement.control_flow_summary().has_normal_continuation());
    assert!(!statement
        .control_flow_summary()
        .has_untargeted_noncontinuation());
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        expression = coercion.operand();
    }
    expression
}

fn check(user_text: &str) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("user.lace", user_text);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);

    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the precondition contract fixture should check")
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources
        .source(source_id)
        .expect("fixture source should exist");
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

fn unique_in_scope(checked: &CheckedProgram, scope: lace_sema::ScopeID, name: &str) -> DeclRef {
    let NameLookup::Unique(candidate) = checked.declarations().lookup(scope, name) else {
        panic!("`{name}` should resolve uniquely in the requested scope");
    };
    candidate.declaration()
}

fn checked_function(checked: &CheckedProgram, declaration: DeclRef) -> &HIRFunction {
    let record = checked
        .semantic_database()
        .record(SemanticQuery::CheckedFunction(declaration.content()))
        .expect("the prelude function should retain checked HIR");
    let SemanticFact::CheckedFunction(Some(function)) = record.fact() else {
        panic!("the prelude query should contain checked function HIR");
    };
    function
}

fn user_function_named<'program>(
    checked: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    checked
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected one user function named `{name}`"))
}
