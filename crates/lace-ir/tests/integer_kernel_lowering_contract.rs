//! Cross-phase contracts for standard integer-operator wrappers.
//!
//! Ordinary source association and overload resolution select declarations in
//! the embedded Lace prelude. Generic LIR must preserve that ordinary function
//! edge, while each selected prelude body retains its exact hidden kernel call.
//! Specialization and monomorphic sealing must preserve both identities rather
//! than rediscovering either meaning from a symbolic spelling. `Int32` and
//! target-resolved `Int` share syntax metadata but retain different exact
//! wrapper and kernel identities.

use lace_ir::{
    dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations, GenericLIRBinding,
    GenericLIRBindingOrigin, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeTermKind, GenericLIRConcreteValue, GenericLIRDeclarationKind,
    GenericLIRFunction, GenericLIRInstructionKind, GenericLIRKernelIntrinsic, GenericLIRProgram,
    GenericLIRType, MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRKernelIntrinsic, MonomorphicLIRType,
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
fn standard_integer_operators_preserve_wrapper_and_kernel_identities_through_every_lir() {
    let (generic, kernel_source) = standard_integer_operator_program();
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
        (
            "add_int",
            "+",
            GenericLIRKernelIntrinsic::CheckedAddInt,
            MonomorphicLIRKernelIntrinsic::CheckedAddInt,
            "checked_add_int",
        ),
        (
            "subtract_int",
            "-",
            GenericLIRKernelIntrinsic::CheckedSubtractInt,
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt,
            "checked_subtract_int",
        ),
        (
            "multiply_int",
            "*",
            GenericLIRKernelIntrinsic::CheckedMultiplyInt,
            MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt,
            "checked_multiply_int",
        ),
        (
            "compare_int",
            "<",
            GenericLIRKernelIntrinsic::SignedLessThanInt,
            MonomorphicLIRKernelIntrinsic::SignedLessThanInt,
            "signed_less_than_int",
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
        (
            "__lace_checked_add_int",
            GenericLIRKernelIntrinsic::CheckedAddInt,
        ),
        (
            "__lace_checked_subtract_int",
            GenericLIRKernelIntrinsic::CheckedSubtractInt,
        ),
        (
            "__lace_checked_multiply_int",
            GenericLIRKernelIntrinsic::CheckedMultiplyInt,
        ),
        (
            "__lace_signed_less_than_int",
            GenericLIRKernelIntrinsic::SignedLessThanInt,
        ),
    ] {
        assert_source_backed_kernel_binding(&generic, kernel_source, name, intrinsic);
    }

    for (user_name, wrapper_name, expected_kernel, _, _) in cases {
        let user = generic_function_named(&generic, user_name);
        let wrapper = generic_wrapper_called_by(&generic, user);
        assert_eq!(generic_function_name(&generic, wrapper), wrapper_name);
        assert_generic_ordinary_call(user, wrapper);
        assert_generic_kernel_wrapper(wrapper, expected_kernel);
        if matches!(
            expected_kernel,
            GenericLIRKernelIntrinsic::CheckedAddInt
                | GenericLIRKernelIntrinsic::CheckedSubtractInt
                | GenericLIRKernelIntrinsic::CheckedMultiplyInt
                | GenericLIRKernelIntrinsic::SignedLessThanInt
        ) {
            assert!(
                user.parameters()
                    .iter()
                    .chain(wrapper.parameters())
                    .all(|parameter| has_builtin_type(
                        &generic,
                        parameter.type_(),
                        GenericLIRBuiltinType::Int,
                    )),
                "an Int operation edge must not inherit the Int32 operand contract",
            );
        }
    }

    let plan = plan_monomorphic_specializations(&generic)
        .expect("the standard operator call graph should form a finite closed plan");
    let monomorphic = monomorphize_lir(&generic)
        .expect("every standard integer operator belongs to monomorphic LIR");
    let plan_dump = dump_monomorphization_plan(&generic, &plan);
    let specialized_dump = dump_type_specialized_lir(&generic, &plan);
    let monomorphic_dump = dump_monomorphic_lir(&monomorphic);

    for (user_name, wrapper_name, _, expected_kernel, stable_code) in cases {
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
        let wrapper = monomorphic
            .function(*actual_wrapper)
            .expect("an ordinary call target belongs to the sealed program");
        assert_eq!(wrapper.display_name(), wrapper_name);
        if matches!(
            expected_kernel,
            MonomorphicLIRKernelIntrinsic::CheckedAddInt
                | MonomorphicLIRKernelIntrinsic::CheckedSubtractInt
                | MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt
                | MonomorphicLIRKernelIntrinsic::SignedLessThanInt
        ) {
            assert!(
                user.parameters()
                    .iter()
                    .chain(wrapper.parameters())
                    .all(|parameter| parameter.type_() == MonomorphicLIRType::Int),
                "a sealed Int operation must carry exact Int operands",
            );
            let expected_result =
                if expected_kernel == MonomorphicLIRKernelIntrinsic::SignedLessThanInt {
                    MonomorphicLIRType::Bool
                } else {
                    MonomorphicLIRType::Int
                };
            assert_eq!(wrapper.return_type(), expected_result);
        }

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
                names_kernel_intrinsic(dump, stable_code),
                "every post-planning LIR dump should preserve `kernel::{stable_code}`:\n{dump}"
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

/// Reports whether a dump names `stable_code` as a complete kernel callable.
///
/// The plan, type-specialized, and monomorphic dumps render kernel callables
/// as `kernel::<code>`. A plain substring search would also match inside a
/// longer path. On the right, the `Int` codes are prefixes of their `Int32`
/// peers, so `kernel::checked_multiply_int32` would satisfy the
/// `checked_multiply_int` row. On the left, so would
/// `other_kernel::checked_multiply_int`. A match therefore counts only when no
/// identifier character or path separator adjoins it on either side.
fn names_kernel_intrinsic(dump: &str, stable_code: &str) -> bool {
    let continues_path =
        |adjacent: char| adjacent.is_ascii_alphanumeric() || adjacent == '_' || adjacent == ':';
    let callable = format!("kernel::{stable_code}");
    dump.match_indices(&callable).any(|(start, _)| {
        !dump[..start].ends_with(continues_path)
            && !dump[start + callable.len()..].starts_with(continues_path)
    })
}

fn standard_integer_operator_program() -> (GenericLIRProgram, SourceID) {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let kernel_source = kernel.source_id();
    let user_text = "func add(left: Int32, right: Int32) -> Int32 { return left + right }\n\
                     func subtract(left: Int32, right: Int32) -> Int32 { return left - right }\n\
                     func multiply(left: Int32, right: Int32) -> Int32 { return left * right }\n\
                     func divide(left: Int32, right: Int32) -> Int32 { return left / right }\n\
                     func remainder(left: Int32, right: Int32) -> Int32 { return left % right }\n\
                     func compare(left: Int32, right: Int32) -> Bool { return left < right }\n\
                     func add_int(left: Int, right: Int) -> Int { return left + right }\n\
                     func subtract_int(left: Int, right: Int) -> Int { return left - right }\n\
                     func multiply_int(left: Int, right: Int) -> Int { return left * right }\n\
                     func compare_int(left: Int, right: Int) -> Bool { return left < right }\n";
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("integer-kernel-lowering-contract.lace", user_text);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude should install every standard integer operator");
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
    // Include the parameter-list opener so one intrinsic whose name prefixes
    // another (the Int spelling versus its Int32 peer) cannot impersonate it.
    let function_head = format!("func {name}(");
    EMBEDDED_KERNEL_SOURCE
        .find(&function_head)
        .map(|head_start| head_start + "func ".len())
        .unwrap_or_else(|| panic!("the standard kernel should declare `{name}`"))
}

fn generic_wrapper_called_by<'program>(
    program: &'program GenericLIRProgram,
    user: &GenericLIRFunction,
) -> &'program GenericLIRFunction {
    let [instruction] = user.blocks()[0].instructions() else {
        panic!("the user operator function should contain one ordinary wrapper call")
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::Function(wrapper),
        ..
    } = instruction.kind()
    else {
        panic!("operator source should retain its selected ordinary wrapper")
    };
    program
        .function(wrapper.template())
        .expect("the selected wrapper belongs to the same generic program")
}

fn generic_function_name<'program>(
    program: &'program GenericLIRProgram,
    function: &GenericLIRFunction,
) -> &'program str {
    let declaration = program
        .declaration(function.declaration())
        .expect("a function declaration belongs to its generic program");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("source functions retain their diagnostic spelling")
}

fn has_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) -> bool {
    program.term(type_.term()).is_some_and(|term| {
        matches!(
            term.kind(),
            GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
                if *actual == expected
        )
    })
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| generic_function_name(program, function) == name)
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
