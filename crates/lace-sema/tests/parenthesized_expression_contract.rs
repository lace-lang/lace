//! Public semantic contracts for transparent parenthesized expressions.
//!
//! Parentheses decide syntax-tree grouping, but they do not introduce a value,
//! type, conversion, or HIR node of their own. These contracts compare the
//! checked meaning on either side of that boundary: runtime elaboration must
//! keep the enclosed identifier or literal, rigid-type elaboration must find
//! the enclosed type, and generic-argument elaboration must preserve the same
//! canonical specialization term as the unparenthesized source.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};
use lace_literate::TokenRange;
use lace_sema::KernelSyntaxInput;
use lace_sema::{
    check_module, check_modules_with_prelude_and_scraps, CheckedProgram, CompileTimeNormalForm,
    CompileTimeTerm, HIRCallExpression, HIRDeclaration, HIRExpression, HIRFunction, HIRStatement,
    ModuleSyntaxInput, NameLookup, PreludeSyntaxInput, SemanticFact, SemanticQuery,
    TypeConvertibilityWitness, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn nested_parentheses_preserve_one_parameter_reference() {
    let checked = check("func identity(value: Int32) -> Int32 { return ((value)) }\n");
    let function = function_named(&checked, "identity");
    let [parameter] = function.parameters() else {
        panic!("identity should retain its one runtime parameter");
    };
    let HIRExpression::ParameterReference(reference) =
        identity_operand(returned_expression(function))
    else {
        panic!("parentheses should leave the enclosed parameter reference in HIR");
    };

    assert_eq!(reference.declaration(), parameter.declaration());
    assert_eq!(reference.checked_type(), checked.types().int32());
}

#[test]
fn nested_parentheses_preserve_contextual_literal_materialization() {
    let checked = check("func answer() -> Int32 { return ((41)) }\n");
    let HIRExpression::IntegerLiteral(literal) =
        returned_expression(function_named(&checked, "answer"))
    else {
        panic!("parentheses should leave the contextually typed literal in HIR");
    };

    assert_eq!(literal.text(), "41");
    assert_eq!(literal.checked_type(), checked.types().int32());
}

#[test]
fn parenthesized_parameter_and_result_types_resolve_to_the_enclosed_type() {
    let checked = check("func preserve(value: ((Int32))) -> ((Int32)) { return value }\n");
    let function = function_named(&checked, "preserve");
    let [parameter] = function.parameters() else {
        panic!("preserve should retain its one runtime parameter");
    };

    assert_eq!(parameter.checked_type(), checked.types().int32());
    assert_eq!(function.return_type(), checked.types().int32());
}

#[test]
fn parenthesized_alias_value_is_the_same_concrete_type_value() {
    let checked = check(
        "alias Parenthesized = ((Int32))\n\
         alias Direct = Int32\n",
    );
    let alias_value = |name| {
        let declaration = unique_declaration_named(&checked, name);
        let record = checked
            .semantic_database()
            .record(SemanticQuery::AliasValue(declaration))
            .unwrap_or_else(|| panic!("alias `{name}` should retain its compile-time value"));
        let SemanticFact::AliasValue(value) = record.fact() else {
            panic!("alias `{name}` should retain an alias-value fact");
        };
        *value
    };

    assert_eq!(alias_value("Parenthesized"), alias_value("Direct"));
    assert_eq!(
        alias_value("Parenthesized"),
        checked.types().int32().as_compile_time_term()
    );
}

#[test]
fn parenthesized_required_generic_arguments_keep_canonical_meaning() {
    let checked = check_with_standard_prelude(
        "func identity<T>(value: T) -> T { return value }\n\
         func value<N: Int32>() -> Int32 { return N }\n\
         func from_parenthesized_type() -> Int32 { return identity<((Int32))>(7) }\n\
         func from_parenthesized_sum() -> Int32 { return value<((3 + 1))>() }\n\
         func from_literal() -> Int32 { return value<4>() }\n",
    )
    .expect("the standard prelude should supply the grouped addition declaration");
    let type_call = returned_call(function_named(&checked, "from_parenthesized_type"));
    let type_frame = checked
        .declarations()
        .substitution_environment(type_call.callee().substitutions())
        .expect("the parenthesized type argument should retain a specialization frame");
    let CompileTimeTerm::Concrete(int32_type_value) =
        checked.types().int32().as_compile_time_term()
    else {
        panic!("the builtin Int32 type should have one concrete type value");
    };

    assert_eq!(
        type_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(int32_type_value)]
    );

    let parenthesized_sum = returned_call(function_named(&checked, "from_parenthesized_sum"));
    let literal = returned_call(function_named(&checked, "from_literal"));
    assert_eq!(
        parenthesized_sum.callee(),
        literal.callee(),
        "grouping must not create a distinct specialization identity"
    );
    let sum_frame = checked
        .declarations()
        .substitution_environment(parenthesized_sum.callee().substitutions())
        .expect("the parenthesized compile-time sum should retain its canonical frame");
    assert_eq!(
        sum_frame.arguments(),
        &[CompileTimeNormalForm::Concrete(
            checked.types().int32_value(4)
        )]
    );
}

fn returned_expression(function: &HIRFunction) -> &HIRExpression {
    let [HIRStatement::Return(statement)] = function.body().statements() else {
        panic!("the contract function should contain one return statement");
    };

    statement.expression()
}

fn returned_call(function: &HIRFunction) -> &HIRCallExpression {
    let HIRExpression::Call(call) = identity_operand(returned_expression(function)) else {
        panic!("the contract function should return one checked call");
    };

    call
}

fn identity_operand(expression: &HIRExpression) -> &HIRExpression {
    let HIRExpression::Coercion(coercion) = expression else {
        panic!("contextual checking should retain explicit identity evidence");
    };
    let TypeConvertibilityWitness::Identity(_) = coercion.witness() else {
        panic!("the enclosed expression should satisfy its context by identity");
    };

    coercion.operand()
}

fn function_named<'program>(
    program: &'program CheckedProgram,
    name: &str,
) -> &'program HIRFunction {
    program
        .primary_hir_module()
        .declarations()
        .iter()
        .find_map(|declaration| match declaration {
            HIRDeclaration::Function(function) if function.name() == name => Some(function),
            HIRDeclaration::Function(_) | HIRDeclaration::Generic(_) => None,
        })
        .unwrap_or_else(|| panic!("expected an ordinary function named `{name}`"))
}

fn unique_declaration_named(program: &CheckedProgram, name: &str) -> lace_sema::DeclRef {
    let NameLookup::Unique(candidate) = program.declarations().lookup(program.module_scope(), name)
    else {
        panic!("expected one declaration named `{name}`");
    };

    candidate.declaration()
}

fn check(text: &str) -> CheckedProgram {
    let module = parse_module(text);
    check_module(module.kernel_input(), module.module())
        .expect("parentheses should preserve the enclosed semantic meaning")
}

fn check_with_standard_prelude(text: &str) -> Result<CheckedProgram, lace_sema::SemanticError> {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = parse_named_module(
        &mut sources,
        EMBEDDED_PRELUDE_SOURCE_NAME,
        EMBEDDED_PRELUDE_SOURCE,
    );
    let module = parse_named_module(&mut sources, "parenthesized-expression-contract.lace", text);

    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &module)],
        &[],
        &[],
    )
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}

fn parse_named_module(sources: &mut SourceManager, source_name: &str, text: &str) -> ModuleSyntax {
    let source_id = sources.add_source(source_name, text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("parenthesized source should parse as a module")
}
