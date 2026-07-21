//! Public semantic contracts for mutable local introduction and value reads.
//!
//! `var` changes the operations authorized on a local place; it does not
//! change initializer checking, lexical scope, stable identity, or the data
//! type stored there. These tests stop before assignment semantics: a mutable
//! binding's initializer is its first value, and every current use is still an
//! explicit read of that writable place.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, CheckedProgram, HIRBindingPattern, HIRBindingStatement,
    HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, LocalBindingMutability,
    TypeConvertibilityWitness,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn inferred_ascribed_and_generic_var_bindings_retain_mutable_places() {
    let source = "func flow(input: Int32) -> Int32 {\n\
                      var inferred = input\n\
                      var ascribed: Int32 = inferred\n\
                      return ascribed\n\
                  }\n\
                  func relay<T>(value: T) -> T {\n\
                      var current = value\n\
                      return current\n\
                  }\n";
    let checked = check(source);
    let dump = dump_hir_program(&checked);
    assert!(dump.contains("var inferred local#0 : Int32"));
    assert!(dump.contains("var ascribed local#1 : Int32"));
    assert!(dump.contains("var current local#0 : T"));
    let flow = direct_function_named(&checked, "flow");
    let inferred = binding_at(flow, 0);
    let ascribed = binding_at(flow, 1);

    assert_mutable_binding(inferred, 0);
    assert_mutable_binding(ascribed, 1);
    assert_mutable_read(ascribed.initializer(), introduced_local(inferred).id());
    assert_mutable_read(returned_expression(flow), introduced_local(ascribed).id());

    let relay = generic_function_named(&checked, "relay");
    let current = binding_at(relay, 0);
    assert_mutable_binding(current, 0);
    assert_eq!(
        introduced_local(current).stored_type(),
        relay.parameters()[0].checked_type()
    );
    assert_mutable_read(returned_expression(relay), introduced_local(current).id());
}

#[test]
fn mutable_wildcards_discard_values_without_identity_or_storage() {
    let source = "func discard() -> Int {\n\
                      var _ = 1\n\
                      var _: Int = 2\n\
                      var retained = 3\n\
                      return retained\n\
                  }\n";
    let checked = check(source);
    let discard = direct_function_named(&checked, "discard");
    let first_wildcard = binding_at(discard, 0);
    let typed_wildcard = binding_at(discard, 1);
    let retained = binding_at(discard, 2);

    assert!(matches!(
        first_wildcard.pattern(),
        HIRBindingPattern::Wildcard { .. }
    ));
    assert!(matches!(
        typed_wildcard.pattern(),
        HIRBindingPattern::Wildcard { .. }
    ));
    assert_mutable_binding(retained, 0);
    assert_eq!(
        introduced_local(retained).stored_type(),
        checked.types().int()
    );
}

#[test]
fn var_uses_the_existing_sequential_shadowing_and_recovery_rules() {
    let valid = "func preserve(value: Int32) -> Int32 {\n\
                     var value = value\n\
                     return value\n\
                 }\n";
    let checked = check(valid);
    let preserve = direct_function_named(&checked, "preserve");
    let binding = binding_at(preserve, 0);
    assert!(matches!(
        binding.initializer(),
        HIRExpression::ParameterReference(_)
    ));
    assert_mutable_read(
        returned_expression(preserve),
        introduced_local(binding).id(),
    );

    let duplicate = "func invalid() -> Int {\n\
                         var repeated = 1\n\
                         var repeated = 2\n\
                         return repeated\n\
                     }\n";
    let error = check_module(&parse_module(duplicate))
        .expect_err("a mutable binding must share ordinary duplicate-name rules");
    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "duplicate local binding `repeated`"
    );

    let self_use = "func invalid() -> Int32 {\n\
                        var recursive = recursive\n\
                        return 0\n\
                    }\n";
    let error = check_module(&parse_module(self_use))
        .expect_err("a var initializer cannot see its own prospective binding");
    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "use of local binding `recursive` before its introduction"
    );
}

#[test]
fn a_failed_var_initializer_publishes_one_recovery_name_without_cascades() {
    let source = "func invalid() -> Int32 {\n\
                      var recovered = []\n\
                      var _ = recovered\n\
                      return 0\n\
                  }\n";
    let error = check_module(&parse_module(source))
        .expect_err("the empty array has no element-type context");
    let [diagnostic] = error.diagnostics() else {
        panic!("failed mutable meaning should prevent an unknown-name cascade");
    };
    assert_eq!(
        diagnostic.message(),
        "cannot infer the element type of an empty array literal"
    );
}

fn assert_mutable_binding(statement: &HIRBindingStatement, expected_ordinal: usize) {
    let binding = introduced_local(statement);
    assert_eq!(binding.mutability(), LocalBindingMutability::Mutable);
    assert_eq!(binding.id().ordinal(), expected_ordinal);
    assert!(binding.capabilities().is_readable());
    assert!(binding.capabilities().is_writable());
}

fn assert_mutable_read(expression: &HIRExpression, expected_binding: lace_sema::LocalBindingID) {
    let HIRExpression::PlaceRead(read) = strip_identity_coercions(expression) else {
        panic!("a mutable place consumed as a value should retain an explicit read");
    };
    let Some(place) = read.place().as_local() else {
        panic!("the mutable local read should not contain a field path");
    };
    assert_eq!(place.binding(), expected_binding);
    assert!(place.capabilities().is_readable());
    assert!(place.capabilities().is_writable());
}

fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        assert!(matches!(
            coercion.witness(),
            TypeConvertibilityWitness::Identity(_)
        ));
        expression = coercion.operand();
    }
    expression
}

fn introduced_local(statement: &HIRBindingStatement) -> &lace_sema::HIRLocalBinding {
    statement
        .pattern()
        .introduced_local()
        .expect("this contract position should contain a named binding")
}

fn binding_at(function: &HIRFunction, index: usize) -> &HIRBindingStatement {
    let Some(HIRStatement::Binding(binding)) = function.body().statements().get(index) else {
        panic!("statement {index} should be a checked binding");
    };
    binding
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let Some(HIRStatement::Return(returned)) = function.body().statements().last() else {
        panic!("the function should end in an explicit return");
    };
    returned.expression()
}

fn direct_function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program.modules()[0]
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

fn generic_function_named<'program>(
    program: &'program CheckedProgram,
    expected_name: &str,
) -> &'program HIRFunction {
    program.modules()[0]
        .declarations()
        .iter()
        .find_map(|declaration| {
            let HIRDeclaration::Generic(generic) = declaration else {
                return None;
            };
            let HIRDeclaration::Function(function) = generic.inner_declaration() else {
                return None;
            };
            (function.name() == expected_name).then_some(function)
        })
        .unwrap_or_else(|| panic!("checked HIR should contain generic `{expected_name}`"))
}

fn check(source: &str) -> CheckedProgram {
    check_module(&parse_module(source)).expect("mutable-local contract source should check")
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("mutable-local-binding-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module).expect("test source should parse")
}
