//! Cross-phase contracts for prelude-only executable `Int32` kernel calls.
//!
//! Standard arithmetic and comparison operators remain outside this increment.
//! A test-only extension of the ordinary Lace prelude makes the hidden kernel
//! declarations reachable through trusted source, proving semantic selection
//! and every later identity map without publishing a temporary user API.

use lace_ir::{
    dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRCallableReference, GenericLIRFunction, GenericLIRInstructionKind,
    GenericLIRKernelIntrinsic, GenericLIRProgram, MonomorphicLIRCallable,
    MonomorphicLIRKernelIntrinsic,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, ModuleSyntaxInput, PreludeSyntaxInput,
    EMBEDDED_PRELUDE_SOURCE,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[test]
fn trusted_prelude_calls_preserve_exact_int32_kernel_identities_through_every_lir() {
    let generic = executable_int32_kernel_program();
    let cases = [
        (
            "test_checked_add",
            GenericLIRKernelIntrinsic::CheckedAddInt32,
            MonomorphicLIRKernelIntrinsic::CheckedAddInt32,
            "checked_add_int32",
        ),
        (
            "test_checked_subtract",
            GenericLIRKernelIntrinsic::CheckedSubtractInt32,
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt32,
            "checked_subtract_int32",
        ),
        (
            "test_checked_multiply",
            GenericLIRKernelIntrinsic::CheckedMultiplyInt32,
            MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt32,
            "checked_multiply_int32",
        ),
        (
            "test_signed_less_than",
            GenericLIRKernelIntrinsic::SignedLessThanInt32,
            MonomorphicLIRKernelIntrinsic::SignedLessThanInt32,
            "signed_less_than_int32",
        ),
    ];

    for (name, expected, _, _) in cases {
        let function = generic_function_named(&generic, name);
        let [left, right] = function.parameters() else {
            panic!("`{name}` should retain two ordered Int32 parameters")
        };
        let [instruction] = function.blocks()[0].instructions() else {
            panic!("`{name}` should lower to one kernel call")
        };
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::KernelIntrinsic(actual),
            arguments,
        } = instruction.kind()
        else {
            panic!("`{name}` should preserve its exact semantic kernel selection")
        };
        assert_eq!(*actual, expected);
        assert_eq!(arguments, &[left.value(), right.value()]);
        assert_eq!(instruction.result_type(), function.return_type());
    }

    let plan = plan_monomorphic_specializations(&generic)
        .expect("the test-only executable Int32 wrappers should form a closed plan");
    let monomorphic = monomorphize_lir(&generic)
        .expect("all executable Int32 kernel contracts belong to monomorphic LIR");
    let plan_dump = dump_monomorphization_plan(&generic, &plan);
    let specialized_dump = dump_type_specialized_lir(&generic, &plan);
    let monomorphic_dump = dump_monomorphic_lir(&monomorphic);
    for (name, _, expected, stable_code) in cases {
        let function = monomorphic
            .functions()
            .iter()
            .find(|function| function.display_name() == name)
            .unwrap_or_else(|| panic!("`{name}` should remain reachable after specialization"));
        let [instruction] = function.blocks()[0].instructions() else {
            panic!("`{name}` should retain one monomorphic instruction")
        };
        let MonomorphicLIRCallable::KernelIntrinsic(actual) = (match instruction.kind() {
            lace_ir::MonomorphicLIRInstructionKind::Call { callable, .. } => *callable,
            _ => panic!("`{name}` should remain a kernel call"),
        }) else {
            panic!("`{name}` should not become an ordinary function call")
        };
        assert_eq!(actual, expected);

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

fn executable_int32_kernel_program() -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let prelude_text = format!(
        "{EMBEDDED_PRELUDE_SOURCE}\n\
         func test_checked_add(left: Int32, right: Int32) -> Int32 {{\n\
             return __lace_checked_add_int32(left, right)\n\
         }}\n\
         func test_checked_subtract(left: Int32, right: Int32) -> Int32 {{\n\
             return __lace_checked_subtract_int32(left, right)\n\
         }}\n\
         func test_checked_multiply(left: Int32, right: Int32) -> Int32 {{\n\
             return __lace_checked_multiply_int32(left, right)\n\
         }}\n\
         func test_signed_less_than(left: Int32, right: Int32) -> Bool {{\n\
             return __lace_signed_less_than_int32(left, right)\n\
         }}\n"
    );
    let user_text = "func add(left: Int32, right: Int32) -> Int32 { return test_checked_add(left, right) }\n\
                     func subtract(left: Int32, right: Int32) -> Int32 { return test_checked_subtract(left, right) }\n\
                     func multiply(left: Int32, right: Int32) -> Int32 { return test_checked_multiply(left, right) }\n\
                     func compare(left: Int32, right: Int32) -> Bool { return test_signed_less_than(left, right) }\n";
    let prelude_source = sources.add_source("<int32-kernel-test-prelude>", prelude_text);
    let user_source = sources.add_source("int32-kernel-lowering-contract.lace", user_text);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("trusted prelude source should resolve every hidden Int32 kernel identity");
    lower_checked_program(&checked)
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
