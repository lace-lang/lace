//! Cross-phase contracts for standard `Int32` operator wrappers.
//!
//! Ordinary source association and overload resolution select declarations in
//! the embedded Lace prelude. Generic LIR must preserve that ordinary function
//! edge, while each selected prelude body retains its exact hidden kernel call.
//! Specialization and monomorphic sealing must preserve both identities rather
//! than rediscovering either meaning from a symbolic spelling.

use lace_ir::{
    dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations, GenericLIRBinding,
    GenericLIRBindingOrigin, GenericLIRCallableReference, GenericLIRDeclarationKind,
    GenericLIRFunction, GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRKernelIntrinsic,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_KERNEL_SOURCE, EMBEDDED_PRELUDE_SOURCE,
    EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;

#[test]
fn standard_int32_operators_preserve_wrapper_and_kernel_identities_through_every_lir() {
    let (generic, kernel_source) = standard_int32_operator_program();
    let cases = [
        (
            "add",
            "+",
            GenericLIRKernelIntrinsic::CheckedAddInt32,
            MonomorphicLIRKernelIntrinsic::CheckedAddInt32,
            "checked_add_int32",
        ),
        (
            "subtract",
            "-",
            GenericLIRKernelIntrinsic::CheckedSubtractInt32,
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt32,
            "checked_subtract_int32",
        ),
        (
            "multiply",
            "*",
            GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
            MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt32,
            "checked_multiply_int32",
        ),
        (
            "divide",
            "/",
            GenericLIRKernelIntrinsic::CheckedDivideInt32,
            MonomorphicLIRKernelIntrinsic::CheckedDivideInt32,
            "checked_divide_int32",
        ),
        (
            "remainder",
            "%",
            GenericLIRKernelIntrinsic::CheckedRemainderInt32,
            MonomorphicLIRKernelIntrinsic::CheckedRemainderInt32,
            "checked_remainder_int32",
        ),
        (
            "compare",
            "<",
            GenericLIRKernelIntrinsic::SignedLessThanInt32,
            MonomorphicLIRKernelIntrinsic::SignedLessThanInt32,
            "signed_less_than_int32",
        ),
    ];

    for (name, intrinsic) in [
        (
            "__lace_widen_int32_to_int",
            GenericLIRKernelIntrinsic::WidenInt32ToInt,
        ),
        (
            "__lace_checked_add_int32",
            GenericLIRKernelIntrinsic::CheckedAddInt32,
        ),
        (
            "__lace_checked_subtract_int32",
            GenericLIRKernelIntrinsic::CheckedSubtractInt32,
        ),
        (
            "__lace_checked_multiply_int32",
            GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
        ),
        (
            "__lace_checked_divide_int32",
            GenericLIRKernelIntrinsic::CheckedDivideInt32,
        ),
        (
            "__lace_checked_remainder_int32",
            GenericLIRKernelIntrinsic::CheckedRemainderInt32,
        ),
        (
            "__lace_signed_less_than_int32",
            GenericLIRKernelIntrinsic::SignedLessThanInt32,
        ),
    ] {
        assert_source_backed_kernel_binding(&generic, kernel_source, name, intrinsic);
    }

    for (user_name, wrapper_name, expected_kernel, _, _) in cases {
        let wrapper = generic_function_named(&generic, wrapper_name);
        let user = generic_function_named(&generic, user_name);
        assert_generic_ordinary_call(user, wrapper);
        assert_generic_kernel_wrapper(wrapper, expected_kernel);
    }

    let plan = plan_monomorphic_specializations(&generic)
        .expect("the standard operator call graph should form a finite closed plan");
    let monomorphic = monomorphize_lir(&generic)
        .expect("every standard Int32 operator belongs to monomorphic LIR");
    let plan_dump = dump_monomorphization_plan(&generic, &plan);
    let specialized_dump = dump_type_specialized_lir(&generic, &plan);
    let monomorphic_dump = dump_monomorphic_lir(&monomorphic);

    for (user_name, wrapper_name, _, expected_kernel, stable_code) in cases {
        let wrapper = monomorphic_function_named(&monomorphic, wrapper_name);
        let user = monomorphic_function_named(&monomorphic, user_name);
        let [user_instruction] = user.blocks()[0].instructions() else {
            panic!("`{user_name}` should retain one ordinary wrapper call")
        };
        let MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::Function(actual_wrapper),
            ..
        } = user_instruction.kind()
        else {
            panic!("`{user_name}` must not become a direct kernel call")
        };
        assert_eq!(*actual_wrapper, wrapper.id());

        let [wrapper_instruction] = wrapper.blocks()[0].instructions() else {
            panic!("the standard `{wrapper_name}` wrapper should retain one kernel call")
        };
        let MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::KernelIntrinsic(actual_kernel),
            ..
        } = wrapper_instruction.kind()
        else {
            panic!("the standard `{wrapper_name}` wrapper should call its kernel identity")
        };
        assert_eq!(*actual_kernel, expected_kernel);

        for dump in [
            plan_dump.as_str(),
            specialized_dump.as_str(),
            monomorphic_dump.as_str(),
        ] {
            assert!(
                dump.contains(stable_code),
                "every LIR observation surface should preserve `{stable_code}`:\n{dump}"
            );
        }
    }
}

fn assert_generic_ordinary_call(user: &GenericLIRFunction, wrapper: &GenericLIRFunction) {
    let [left, right] = user.parameters() else {
        panic!("the user operator function should retain two ordered operands")
    };
    let [instruction] = user.blocks()[0].instructions() else {
        panic!("the user operator function should lower to one call")
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(actual_wrapper),
        arguments,
        ..
    } = instruction.kind()
    else {
        panic!("ordinary operator source must call its prelude declaration")
    };
    assert_eq!(actual_wrapper.template(), wrapper.id());
    assert_eq!(arguments, &[left.value(), right.value()]);
    assert_eq!(instruction.result_type(), user.return_type());
}

fn assert_generic_kernel_wrapper(
    wrapper: &GenericLIRFunction,
    expected: GenericLIRKernelIntrinsic,
) {
    let [left, right] = wrapper.parameters() else {
        panic!("the standard wrapper should retain two ordered operands")
    };
    let [instruction] = wrapper.blocks()[0].instructions() else {
        panic!("the standard wrapper should lower to one kernel call")
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::KernelIntrinsic(actual),
        arguments,
        ..
    } = instruction.kind()
    else {
        panic!("the standard wrapper must retain its hidden kernel identity")
    };
    assert_eq!(*actual, expected);
    assert_eq!(arguments, &[left.value(), right.value()]);
    assert_eq!(instruction.result_type(), wrapper.return_type());
}

fn standard_int32_operator_program() -> (GenericLIRProgram, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let kernel_source = kernel.source_id();
    let user_text = "func add(left: Int32, right: Int32) -> Int32 { return left + right }\n\
                     func subtract(left: Int32, right: Int32) -> Int32 { return left - right }\n\
                     func multiply(left: Int32, right: Int32) -> Int32 { return left * right }\n\
                     func divide(left: Int32, right: Int32) -> Int32 { return left / right }\n\
                     func remainder(left: Int32, right: Int32) -> Int32 { return left % right }\n\
                     func compare(left: Int32, right: Int32) -> Bool { return left < right }\n";
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("int32-kernel-lowering-contract.lace", user_text);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude should install every standard Int32 operator");
    (
        lower_checked_program(&checked)
            .expect("the struct-free kernel fixture should lower to generic LIR"),
        kernel_source,
    )
}

/// Proves that LIR retains source provenance beside its lowering identity.
///
/// Backend dispatch uses `GenericLIRKernelIntrinsic`; the source declaration
/// remains independently observable through the ordinary binding graph. Both
/// must agree without making the hidden function spelling an authority token.
fn assert_source_backed_kernel_binding(
    program: &GenericLIRProgram,
    kernel_source: SourceID,
    name: &str,
    expected_intrinsic: GenericLIRKernelIntrinsic,
) {
    let binding = generic_binding_named(program, name);
    let GenericLIRBindingOrigin::Kernel { declaration_span } = binding.origin() else {
        panic!("`{name}` should retain source-backed kernel provenance")
    };
    let (expected_declaration_start, expected_declaration_end) = kernel_declaration_extent(name);
    assert_eq!(declaration_span.source_id(), kernel_source);
    assert_eq!(
        declaration_span.start().offset(),
        expected_declaration_start
    );
    assert_eq!(declaration_span.end().offset(), expected_declaration_end);

    let written_name_span = binding
        .name()
        .written_span()
        .expect("a source-backed kernel callable should retain its written name span");
    let expected_name_start = kernel_callable_name_start(name);
    assert_eq!(written_name_span.source_id(), kernel_source);
    assert_eq!(written_name_span.start().offset(), expected_name_start);
    assert_eq!(
        written_name_span.end().offset(),
        expected_name_start + name.len()
    );

    let declaration = program
        .declaration(binding.outermost_content())
        .expect("a source-backed kernel binding should expose its declaration content");
    assert_eq!(
        declaration.kind(),
        GenericLIRDeclarationKind::KernelIntrinsic(expected_intrinsic),
    );
}

fn generic_binding_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRBinding {
    program
        .bindings()
        .iter()
        .find(|binding| binding.name().text() == Some(name))
        .unwrap_or_else(|| panic!("`{name}` should lower as a logical binding"))
}

fn kernel_declaration_extent(name: &str) -> (usize, usize) {
    let name_start = kernel_callable_name_start(name);
    let declaration_start = EMBEDDED_KERNEL_SOURCE[..name_start]
        .rfind("kernel(")
        .expect("a kernel callable name should follow its role prefix");
    let declaration_end = name_start
        + EMBEDDED_KERNEL_SOURCE[name_start..]
            .find(';')
            .expect("a kernel callable declaration should end in a semicolon")
        + 1;
    (declaration_start, declaration_end)
}

fn kernel_callable_name_start(name: &str) -> usize {
    let function_head = format!("func {name}");
    EMBEDDED_KERNEL_SOURCE
        .find(&function_head)
        .map(|head_start| head_start + "func ".len())
        .unwrap_or_else(|| panic!("the standard kernel should declare `{name}`"))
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
        .unwrap_or_else(|| panic!("`{name}` should lower to generic LIR"))
}

fn monomorphic_function_named<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("`{name}` should survive monomorphic sealing"))
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
