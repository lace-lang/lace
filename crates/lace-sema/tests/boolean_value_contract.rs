//! Public semantic contracts for Lace's two Boolean values.
//!
//! A Boolean literal has one source-independent semantic type: the canonical
//! `Bool` owned by its checked program. Context may prove identity or reject a
//! mismatch, but it does not choose the literal's type. These tests observe
//! that contract through kernel lookup, checked HIR, local inference, calls,
//! diagnostics, and deterministic HIR rendering.

use lace_literate::TokenRange;
use lace_sema::{
    check_module, dump_hir_program, BuiltinType, CheckedProgram, DeclContentKind,
    HIRBindingPattern, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement, NameLookup,
    TypeConvertibilityWitness, TypeData,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn bool_is_one_kernel_declared_data_type_per_checked_program() {
    let first = check("func truth() -> Bool { return true }\n");
    let second = check("func falsehood() -> Bool { return false }\n");
    let first_bool = first.types().bool_type();
    let second_bool = second.types().bool_type();

    assert_eq!(
        first.types().data(first_bool.type_id()),
        Some(TypeData::Builtin(BuiltinType::Bool))
    );
    assert_eq!(
        first
            .types()
            .most_specific_type_of(first_bool)
            .expect("the bootstrap Bool type has a finite classifier"),
        first.types().type_classifier()
    );
    assert!(first.types().is_data_type(first_bool));
    assert_eq!(first.types().display(first_bool).to_string(), "Bool");
    assert_ne!(first_bool.type_id(), second_bool.type_id());
    assert!(first.types().data(second_bool.type_id()).is_none());

    let NameLookup::Unique(candidate) = first.declarations().lookup(first.module_scope(), "Bool")
    else {
        panic!("Bool should be inherited from the compiler kernel");
    };
    let content = first
        .declarations()
        .content(candidate.declaration().content())
        .expect("the Bool declaration should resolve");
    assert!(matches!(
        content.kind(),
        DeclContentKind::BuiltinType(builtin) if builtin.checked_type() == first_bool
    ));
}

#[test]
fn literals_infer_and_ascribe_the_same_canonical_bool_type() {
    let checked = check(
        "func keep(value: Bool) -> Bool { return value }\n\
         func values() -> Bool {\n\
             let inferred = true\n\
             let ascribed: Bool = false\n\
             let _ = keep(inferred)\n\
             return ascribed\n\
         }\n",
    );
    let values = function_named(&checked, "values");
    let [HIRStatement::Binding(inferred), HIRStatement::Binding(ascribed), HIRStatement::Binding(discarded_call), HIRStatement::Return(returned)] =
        values.body().statements()
    else {
        panic!("values should retain its two locals, discarded call, and return");
    };

    let HIRExpression::BooleanLiteral(inferred_literal) = inferred.initializer() else {
        panic!("an unannotated Boolean literal should already have checked meaning");
    };
    let HIRExpression::BooleanLiteral(ascribed_literal) = identity_operand(ascribed.initializer())
    else {
        panic!("a Bool ascription should apply identity to the fixed literal type");
    };
    let HIRExpression::Call(call) = discarded_call.initializer() else {
        panic!("the wildcard initializer should retain the selected Bool call");
    };

    assert!(inferred_literal.value());
    assert!(!ascribed_literal.value());
    assert_eq!(inferred_literal.checked_type(), checked.types().bool_type());
    assert_eq!(ascribed_literal.checked_type(), checked.types().bool_type());
    assert_eq!(introduced_type(inferred), checked.types().bool_type());
    assert_eq!(introduced_type(ascribed), checked.types().bool_type());
    assert_eq!(call.checked_type(), checked.types().bool_type());
    assert_eq!(call.arguments().len(), 1);
    assert_eq!(
        call.arguments()[0].checked_type(),
        checked.types().bool_type()
    );
    assert_eq!(
        returned.expression().checked_type(),
        checked.types().bool_type()
    );
}

#[test]
fn both_literals_have_deterministic_checked_hir_rendering() {
    let source = "func truth() -> Bool { return true }\n\
         func falsehood() -> Bool { return false }\n";
    let checked = check(source);

    for (function_name, spelling) in [("truth", "true"), ("falsehood", "false")] {
        let function = function_named(&checked, function_name);
        let [HIRStatement::Return(returned)] = function.body().statements() else {
            panic!("{function_name} should contain exactly one return statement");
        };
        let HIRExpression::BooleanLiteral(literal) = identity_operand(returned.expression()) else {
            panic!("{function_name} should return its written Boolean literal");
        };
        let return_spelling = format!("return {spelling}");
        let expected_start = source
            .find(&return_spelling)
            .expect("the tested return spelling should occur")
            + "return ".len();

        assert_eq!(literal.span().start().offset(), expected_start);
        assert_eq!(
            literal.span().end().offset(),
            expected_start + spelling.len()
        );
    }

    assert_eq!(
        dump_hir_program(&checked),
        concat!(
            "module\n",
            "  function truth -> Bool\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Bool\n",
            "          boolean true : Bool\n",
            "  function falsehood -> Bool\n",
            "    block\n",
            "      return\n",
            "        coercion identity : Bool\n",
            "          boolean false : Bool\n",
        )
    );
}

#[test]
fn a_boolean_literal_does_not_adopt_an_unrelated_expected_type() {
    let source = "func invalid() -> Int32 { return true }\n";
    let error = check_module(&parse_module(source))
        .expect_err("a fixed Bool literal cannot satisfy an Int32 result");
    let [diagnostic] = error.diagnostics() else {
        panic!("one mismatched literal should produce one diagnostic");
    };

    assert_eq!(diagnostic.message(), "expected `Int32`, found `Bool`");
    assert_eq!(
        diagnostic.primary().message(),
        "expression has the wrong type"
    );
    let expected_start = source.find("true").unwrap();
    assert_eq!(diagnostic.primary().span().start().offset(), expected_start);
    assert_eq!(
        diagnostic.primary().span().end().offset(),
        expected_start + "true".len()
    );
}

fn identity_operand(expression: &HIRExpression) -> &HIRExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("the checked expression should retain identity evidence");
    };
    assert!(matches!(
        coercion.witness(),
        TypeConvertibilityWitness::Identity(_)
    ));
    coercion.operand()
}

fn introduced_type(statement: &lace_sema::HIRBindingStatement) -> lace_sema::CheckedTypeTerm {
    let HIRBindingPattern::Named(binding) = statement.pattern() else {
        panic!("the tested binding should introduce a named local");
    };
    binding.stored_type()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .modules()
        .iter()
        .flat_map(|module| module.declarations())
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected one checked function named `{name}`"))
}

fn check(source: &str) -> CheckedProgram {
    check_module(&parse_module(source)).expect("the Boolean semantic contract should check")
}

fn parse_module(source: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("boolean-value-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse")
}
