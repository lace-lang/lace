//! Public lowering contract for checked, representation-preserving coercions.
//!
//! Semantic analysis records why an already-checked expression satisfies its
//! expected type. Lowering must consume that evidence without repeating type
//! relation search or obscuring diagnostics owned by the expression inside the
//! coercion.

use lace_ir::GenericLIRTerminatorKind;
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, HIRDeclaration, HIRExpression, HIRStatement,
    KernelSyntaxInput, ModuleSyntaxInput, PreludeSyntaxInput, TypeConvertibilityWitness,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn identity_coercion_lowering_preserves_the_parameter_value() {
    let text = "func keep(value: Int32) -> Int32 { return value }\n";
    let returned_value_start = text
        .rfind("value")
        .expect("the fixture should contain its returned parameter reference");
    let module = parse_module(text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("a parameter returned under its declared type should check");
    let [checked_module] = checked.modules() else {
        panic!("the source should produce exactly one checked module");
    };
    let [HIRDeclaration::Function(keep)] = checked_module.declarations() else {
        panic!("the source should produce exactly one checked function");
    };
    let [HIRStatement::Return(return_statement)] = keep.body().statements() else {
        panic!("keep should contain exactly one checked return statement");
    };
    let HIRExpression::Coercion(coercion) = return_statement.expression() else {
        panic!("the return context should preserve its selected coercion evidence");
    };
    let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
        panic!("equal checked and expected types should select identity evidence");
    };
    let HIRExpression::ParameterReference(parameter_reference) = coercion.operand() else {
        panic!("the identity coercion should retain the checked parameter operand");
    };

    assert_eq!(identity.type_term(), checked.types().int32());
    assert_eq!(coercion.checked_type(), checked.types().int32());
    assert_eq!(parameter_reference.checked_type(), checked.types().int32());
    assert_eq!(
        parameter_reference.span().start().offset(),
        returned_value_start
    );
    assert_eq!(parameter_reference.span().len(), "value".len());

    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free coercion fixture should lower to generic LIR");
    let [function] = lir.functions() else {
        panic!("keep should lower to one function");
    };
    let [parameter] = function.parameters() else {
        panic!("keep should retain one parameter");
    };
    let [block] = function.blocks() else {
        panic!("keep should lower to one entry block");
    };
    let GenericLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("the straight-line coercion fixture should end by returning")
    };

    assert!(block.instructions().is_empty());
    assert_eq!(*returned, parameter.value());
}

#[test]
fn explicit_ascription_lowering_preserves_the_selected_conversion_call() {
    assert_user_defined_conversion_lowering(
        "func caller(value: Int32) -> Int32 { let _ = value as Int; return 0 }\n",
        "value as Int",
    );
}

#[test]
fn annotated_wildcard_lowering_preserves_the_selected_conversion_call_once() {
    assert_user_defined_conversion_lowering(
        "func caller(value: Int32) -> Int32 { let _: Int = value; return 0 }\n",
        "value",
    );
}

#[test]
fn assignment_lowering_discovers_and_preserves_its_selected_conversion_call() {
    let checked = check_with_embedded_prelude(
        "func caller(destination: Int, value: Int32) -> Int32 {\n\
             var local = destination\n\
             local = value\n\
             return 0\n\
         }\n",
    );
    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free call fixture should lower to generic LIR");
    let caller = lir
        .functions()
        .iter()
        .find(|function| function_name(&lir, function) == Some("caller"))
        .expect("caller should lower as a function template");
    let [_, source] = caller.parameters() else {
        panic!("caller should retain the destination and conversion source parameters");
    };
    let [caller_block] = caller.blocks() else {
        panic!("caller should lower to one entry block");
    };
    let [conversion, returned_constant] = caller_block.instructions() else {
        panic!("assignment should retain its conversion call before the final constant");
    };
    let lace_ir::GenericLIRInstructionKind::Call {
        callable: lace_ir::GenericLIRCallableReference::Function(conversion_reference),
        arguments,
    } = conversion.kind()
    else {
        panic!("the assignment conversion should lower to its exact implementation call");
    };

    assert_eq!(arguments, &[source.value()]);
    assert_eq!(
        function_name(
            &lir,
            lir.function(conversion_reference.template())
                .expect("assignment dependency discovery should retain the implementation"),
        ),
        Some("convert_implicitly")
    );
    assert!(matches!(
        returned_constant.kind(),
        lace_ir::GenericLIRInstructionKind::IntegerConstant(0)
    ));
}

fn assert_user_defined_conversion_lowering(text: &str, conversion_extent: &str) {
    let conversion_start = text
        .rfind(conversion_extent)
        .expect("the fixture should contain its conversion context");
    let checked = check_with_embedded_prelude(text);

    let lir = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free conversion fixture should lower to generic LIR");
    let caller = lir
        .functions()
        .iter()
        .find(|function| function_name(&lir, function) == Some("caller"))
        .expect("caller should lower as a function template");
    let [caller_parameter] = caller.parameters() else {
        panic!("caller should retain its source parameter")
    };
    let [caller_block] = caller.blocks() else {
        panic!("caller should lower to one entry block")
    };
    let [conversion, returned_constant] = caller_block.instructions() else {
        panic!("caller should preserve the conversion and returned constant")
    };
    let lace_ir::GenericLIRInstructionKind::Call {
        callable: lace_ir::GenericLIRCallableReference::Function(conversion_reference),
        arguments,
    } = conversion.kind()
    else {
        panic!("the selected user conversion should lower to an exact function call")
    };
    assert_eq!(arguments, &[caller_parameter.value()]);
    assert_eq!(conversion_reference.environment(), lir.empty_environment());
    assert_eq!(
        conversion
            .source_span()
            .expect("the conversion call should retain its source span")
            .start()
            .offset(),
        conversion_start
    );
    assert!(matches!(
        returned_constant.kind(),
        lace_ir::GenericLIRInstructionKind::IntegerConstant(0)
    ));

    let implementation = lir
        .function(conversion_reference.template())
        .expect("the selected conversion function should be program-owned");
    assert_eq!(
        function_name(&lir, implementation),
        Some("convert_implicitly")
    );
    let [implementation_parameter] = implementation.parameters() else {
        panic!("the prelude conversion should retain its source parameter")
    };
    let [implementation_block] = implementation.blocks() else {
        panic!("the prelude conversion should lower to one entry block")
    };
    let [kernel_call] = implementation_block.instructions() else {
        panic!("the prelude conversion should preserve its kernel implementation call")
    };
    let lace_ir::GenericLIRInstructionKind::Call {
        callable:
            lace_ir::GenericLIRCallableReference::KernelIntrinsic(
                lace_ir::GenericLIRKernelIntrinsic::WidenInt32ToInt,
            ),
        arguments,
    } = kernel_call.kind()
    else {
        panic!("the prelude conversion should name the selected kernel intrinsic")
    };
    assert_eq!(arguments, &[implementation_parameter.value()]);
}

/// Returns the source-facing name independently of backend linkage encoding.
fn function_name<'program>(
    program: &'program lace_ir::GenericLIRProgram,
    function: &lace_ir::GenericLIRFunction,
) -> Option<&'program str> {
    program
        .declaration(function.declaration())
        .and_then(|declaration| program.binding(declaration.binding()))
        .and_then(|binding| binding.name().text())
}

fn check_with_embedded_prelude(text: &str) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("coercion-lowering-contract.lace", text);
    let prelude = parse_source(&sources, prelude_source);
    let user = parse_source(&sources, user_source);

    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and conversion fixture should check")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("coercion-lowering-contract.lace", text)
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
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
        .expect("test source should parse as a module")
}
