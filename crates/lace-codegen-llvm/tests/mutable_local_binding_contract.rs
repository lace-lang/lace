//! Native-lowering contracts for mutable locals represented as SSA versions.
//!
//! The companion fixture is also compiled, linked, and executed by the hosted
//! compiler suite. Here the same source is observed at generic LIR and LLVM:
//! `var` introduction, reading, and straight-line replacement must reuse
//! existing values, without silently selecting addressable storage or memory
//! traffic.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{
    lower_checked_program, monomorphize_lir, GenericLIRFunction, GenericLIRProgram,
    GenericLIRTerminatorKind, MonomorphicLIRProgram, MonomorphicLIRTerminatorKind,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;
use lace_target::Target;

const MUTABLE_LOCAL_SOURCE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/mutable-local-binding.lace");
const MUTABLE_ASSIGNMENT_SOURCE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/mutable-local-assignment.lace");

#[test]
fn mutable_local_introductions_remain_register_ssa_through_native_lowering() {
    let checked = checked_program(MUTABLE_LOCAL_SOURCE, "mutable-local-binding.lace");
    let generic = lower_checked_program(&checked)
        .expect("the struct-free local fixture should lower to generic LIR");
    let retain = generic_function_named(&generic, "retain");
    let [parameter] = retain.parameters() else {
        panic!("retain should preserve its generic runtime parameter");
    };
    let [block] = retain.blocks() else {
        panic!("retain should lower to one straight-line block");
    };
    assert!(
        block.instructions().is_empty(),
        "var introduction and reading should not emit generic-LIR operations"
    );
    let GenericLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("retain should end by returning its current local value");
    };
    assert_eq!(*returned, parameter.value());

    let monomorphic = monomorphize_lir(&generic)
        .expect("the Int32 and Unit retain calls should specialize completely");
    let source_functions = monomorphic
        .functions()
        .iter()
        .filter(|function| matches!(function.display_name(), "retain" | "main"))
        .collect::<Vec<_>>();
    assert_eq!(
        source_functions
            .iter()
            .filter(|function| function.display_name() == "retain")
            .count(),
        2,
        "both concrete source calls should materialize retain"
    );
    for retain in source_functions
        .iter()
        .copied()
        .filter(|function| function.display_name() == "retain")
    {
        let [parameter] = retain.parameters() else {
            panic!("each concrete retain should preserve its runtime parameter");
        };
        let [block] = retain.blocks() else {
            panic!("each concrete retain should preserve one block");
        };
        assert!(
            block.instructions().is_empty(),
            "monomorphic var introduction and reading should remain pure SSA reuse"
        );
        let MonomorphicLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
            panic!("each concrete retain should return its local's current SSA value");
        };
        assert_eq!(*returned, parameter.value());
    }

    let llvm = generate_llvm_ir(&monomorphic);
    for function in source_functions {
        let definition = llvm_function_definition(&llvm, function.linkage_name());
        assert!(
            !definition.contains("alloca ")
                && !definition.contains("load ")
                && !definition.contains("store "),
            "{} should retain register SSA rather than memory-backed local storage:\n{definition}",
            function.display_name()
        );
    }
    assert!(
        !generate_object(&monomorphic).is_empty(),
        "the register-SSA program should emit a nonempty host object"
    );
}

#[test]
fn mutable_local_assignments_remain_register_ssa_through_native_lowering() {
    let checked = checked_program(MUTABLE_ASSIGNMENT_SOURCE, "mutable-local-assignment.lace");
    let generic = lower_checked_program(&checked)
        .expect("the struct-free assignment fixture should lower to generic LIR");
    let main = generic_function_named(&generic, "main");
    let [block] = main.blocks() else {
        panic!("the accumulator should lower to one straight-line block");
    };
    assert_eq!(
        block
            .instructions()
            .iter()
            .filter(|instruction| matches!(
                instruction.kind(),
                lace_ir::GenericLIRInstructionKind::Call { .. }
            ))
            .count(),
        2,
        "the two source additions should be the only calls in main"
    );
    let GenericLIRTerminatorKind::Return(returned) = block.terminator().kind() else {
        panic!("the accumulator should return its final local version");
    };
    assert_eq!(
        *returned,
        block
            .instructions()
            .last()
            .expect("the second addition should define the final version")
            .result()
    );

    let monomorphic =
        monomorphize_lir(&generic).expect("the Int32 accumulator should specialize completely");
    let main = monomorphic
        .functions()
        .iter()
        .find(|function| function.display_name() == "main")
        .expect("monomorphic LIR should retain main");
    let llvm = generate_llvm_ir(&monomorphic);
    let definition = llvm_function_definition(&llvm, main.linkage_name());

    assert_eq!(
        definition.matches("call i32").count(),
        2,
        "each assignment RHS should preserve its checked Int32 addition:\n{definition}"
    );
    assert!(definition.contains("ret i32 %lace.value."), "{definition}");
    for storage_operation in ["alloca ", "load ", "store "] {
        assert!(
            !definition.contains(storage_operation),
            "assignment SSA versioning must not introduce `{storage_operation}`:\n{definition}"
        );
    }
    assert!(
        !generate_object(&monomorphic).is_empty(),
        "the assigned accumulator should emit a nonempty host object"
    );
}

fn checked_program(source: &str, source_name: &str) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source(source_name, source);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the mutable-local fixture should pass semantic checking")
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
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

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("generic LIR should contain `{expected_name}`"))
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(
        program,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .expect("mutable-local source should generate textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        unreachable!("LLVM IR request returned object code")
    };
    llvm
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact =
        generate_target_artifact_with_llvm(program, Target::Host, TargetArtifactFormat::ObjectCode)
            .expect("mutable-local source should generate a host object");
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("object request returned textual LLVM IR")
    };
    object
}

fn llvm_function_definition<'module>(module: &'module str, linkage: &str) -> &'module str {
    let start = module
        .lines()
        .scan(0, |offset, line| {
            let start = *offset;
            *offset += line.len() + 1;
            Some((start, line))
        })
        .find_map(|(offset, line)| {
            (line.starts_with("define ") && line.contains(&format!("@{linkage}(")))
                .then_some(offset)
        })
        .unwrap_or_else(|| panic!("LLVM should define `{linkage}`:\n{module}"));
    let end = module[start..]
        .find("\n}\n")
        .map(|relative| start + relative + "\n}\n".len())
        .unwrap_or(module.len());
    &module[start..end]
}
