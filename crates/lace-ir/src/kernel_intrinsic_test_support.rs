//! Shared white-box fixtures for runtime-kernel calls.
//!
//! Surface source cannot name a kernel intrinsic, while ordinary embedded
//! prelude functions add unrelated structure to representation mutations.
//! These helpers instead publish valid generic kernel calls, plan them, and
//! materialize their closed type-specialization drafts. Draft validation and
//! monomorphic publication tests therefore mutate honest phase input without
//! granting test code a separate construction path into sealed LIR.
//!

use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_syntax::ModuleSyntax;

use crate::generic_cfg_test_support::executable_binary_int32_kernel_program;
use crate::type_specialization::{
    materialize_type_specializations, TypeSpecializationDraft, TypeSpecializedFunction,
    TypeSpecializedInstruction,
};
use crate::{
    plan_monomorphic_specializations, GenericLIRCallableReference, GenericLIRFunction,
    GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
};

/// Builds one valid closed binary-`Int32` kernel call, then lends its draft to a test.
pub(crate) fn with_test_executable_binary_int32_draft(
    intrinsic: GenericLIRKernelIntrinsic,
    test: impl FnOnce(&mut TypeSpecializationDraft<'_>),
) {
    let program = executable_binary_int32_kernel_program(intrinsic);
    let plan = plan_monomorphic_specializations(&program)
        .expect("the executable binary fixture should have a finite closed plan");
    let mut draft = materialize_type_specializations(&program, &plan);
    test(&mut draft);
}

/// Builds one valid closed widening call, then lends its draft to a test.
pub(crate) fn with_test_widening_draft(test: impl FnOnce(&mut TypeSpecializationDraft<'_>)) {
    let mut program = lower(
        "func caller(value: Int32) -> Int { return 0 }\n\
         func unit(value: Unit) -> Unit { return value }\n",
    );
    let mut caller = generic_function_named(&program, "caller").clone();
    let argument = caller.parameters[0].value;
    caller.blocks[0].instructions[0].kind = GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::KernelIntrinsic(
            GenericLIRKernelIntrinsic::WidenInt32ToInt,
        ),
        arguments: vec![argument],
    };
    program.replace_test_function(caller);

    let plan = plan_monomorphic_specializations(&program)
        .expect("the widening fixture should have a finite closed plan");
    let mut draft = materialize_type_specializations(&program, &plan);
    test(&mut draft);
}

/// Finds one named function in the private specialized fixture.
pub(crate) fn type_specialized_function_named<'draft, 'input>(
    draft: &'draft TypeSpecializationDraft<'input>,
    name: &str,
) -> &'draft TypeSpecializedFunction {
    let index = type_specialized_function_index(draft, name);
    &draft.functions[index]
}

/// Finds one named mutable function in the private specialized fixture.
pub(crate) fn type_specialized_function_named_mut<'draft, 'input>(
    draft: &'draft mut TypeSpecializationDraft<'input>,
    name: &str,
) -> &'draft mut TypeSpecializedFunction {
    let index = type_specialized_function_index(draft, name);
    &mut draft.functions[index]
}

/// Returns the fixture function's sole instruction for focused mutation.
pub(crate) fn first_type_specialized_instruction_mut(
    function: &mut TypeSpecializedFunction,
) -> &mut TypeSpecializedInstruction {
    let [instruction] = &mut function.blocks[0].instructions[..] else {
        panic!("the kernel-call fixture should contain one instruction")
    };
    instruction
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("generic fixture should contain `{name}`"))
}

fn type_specialized_function_index(draft: &TypeSpecializationDraft<'_>, name: &str) -> usize {
    draft
        .functions
        .iter()
        .position(|function| {
            let template = draft
                .source
                .function(function.template)
                .expect("a draft template should resolve");
            let declaration = draft
                .source
                .declaration(template.declaration())
                .expect("a function declaration should resolve");
            draft
                .source
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("draft should contain `{name}`"))
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(&module)
        .expect("the kernel-call specialization fixture should check");
    crate::lower_checked_program(&checked)
        .expect("the struct-free intrinsic fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> ModuleSyntax {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("kernel-call-specialization.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
