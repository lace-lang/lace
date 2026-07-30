//! Native representation contracts for direct synchronous `inout`.
//!
//! Semantic and LIR tests own place provenance and write-back correspondence.
//! This boundary proves the deliberately narrower native claim: direct
//! `inout` remains an SSA value-result convention. Callees accept ordinary
//! values and return structural outcomes, with no source-visible address,
//! alias identity, or pointer calling contract. The textual LLVM checks record
//! the current by-value implementation; they do not promise that a target ABI
//! will never use an implementation-private return pointer. The companion
//! executable fixture observes behavior across aggregates, specialization,
//! control flow, recursion, and sequential calls.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{lower_checked_program, monomorphize_lir, MonomorphicLIRFunction};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const DIRECT_INOUT_SOURCE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/direct-inout.lace");

#[test]
fn direct_inout_uses_structural_value_results_without_source_address_semantics() {
    let checked = checked_program(DIRECT_INOUT_SOURCE, "direct-inout.lace");
    let generic =
        lower_checked_program(&checked).expect("the checked direct-inout graph should lower");
    let monomorphic =
        monomorphize_lir(&generic).expect("the direct-inout graph should specialize completely");
    let llvm = generate_llvm_ir(&monomorphic);

    for name in [
        "increment",
        "replace_and_report",
        "replace_pair",
        "increment_until",
        "clear_recursively",
        "swap",
    ] {
        let function = only_function_named(&monomorphic, name);
        let definition = llvm_function_definition(&llvm, function.linkage_name());
        let header = definition
            .lines()
            .next()
            .expect("an LLVM function definition has a header");

        assert!(
            header.starts_with("define { "),
            "{name} should return its hidden structural outcome by value:\n{header}",
        );
        for forbidden in [" ptr", "noalias", "alloca ", "load ", "store "] {
            assert!(
                !definition.contains(forbidden),
                "{name}'s current LLVM lowering must not model Lace `inout` as a source-address \
                 operation through `{forbidden}`:\n{definition}",
            );
        }
    }

    let main = only_function_named(&monomorphic, "main");
    let main_header = llvm_function_definition(&llvm, main.linkage_name())
        .lines()
        .next()
        .expect("main should have an LLVM definition");
    assert!(
        main_header.starts_with("define i32 "),
        "a function without inout parameters retains its ordinary result ABI:\n{main_header}",
    );

    assert!(
        !generate_object(&monomorphic).is_empty(),
        "the same value-result program should emit a nonempty host object",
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
    .expect("the direct-inout fixture should pass semantic checking")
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

fn only_function_named<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == expected_name)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic function named `{expected_name}`")
    };
    function
}

fn generate_llvm_ir(program: &lace_ir::MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("direct-inout source should generate textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        unreachable!("LLVM IR request returned object code")
    };
    llvm
}

fn generate_object(program: &lace_ir::MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("direct-inout source should generate a host object");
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
