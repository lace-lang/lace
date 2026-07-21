//! Native-code contract for a call selected by external argument labels.
//!
//! Semantic checking consumes labels before executable lowering. LLVM defines
//! both ordinary overloads with internal parameter names and positional ABI
//! operands, while `main` calls only the selected monomorphic linkage. The
//! companion LIR contract proves the exact identity chain structurally; this
//! test verifies its final textual LLVM manifestation without hard-coding
//! generated linkage names.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{lower_checked_program, monomorphize_lir, MonomorphicLIRFunction};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_target::Target;

const SOURCE: &str =
    include_str!("../../../tests/fixtures/compiler/executable/label-distinguished-overload.lace");

#[test]
fn llvm_uses_the_selected_linkage_internal_names_and_positional_operands() {
    let checked = check(SOURCE);
    let generic = lower_checked_program(&checked)
        .expect("the struct-free label fixture should lower to generic LIR");
    let monomorphic = monomorphize_lir(&generic)
        .expect("the closed labeled-call fixture should produce executable LIR");
    let selected_source_start = SOURCE
        .find("func choose(right")
        .expect("the fixture should contain its selected overload");
    let rejected_source_start = SOURCE
        .find("func choose(left")
        .expect("the fixture should contain its rejected overload");
    let selected = monomorphic_function_at(&monomorphic, "choose", selected_source_start);
    let rejected = monomorphic_function_at(&monomorphic, "choose", rejected_source_start);
    let llvm = generate_llvm(&monomorphic);

    let selected_definition = i32_llvm_function_definition(&llvm, selected.linkage_name());
    assert!(
        selected_definition.starts_with(&format!(
            "define i32 @{}(i32 %first, i32 %second)",
            selected.linkage_name()
        )),
        "LLVM parameters should use only internal binding names:\n{selected_definition}"
    );
    assert!(
        selected_definition.contains("ret i32 %second"),
        "the selected overload should return its second positional parameter:\n{selected_definition}"
    );

    let main_definition = i32_llvm_function_definition(&llvm, "main");
    let selected_call = main_definition
        .lines()
        .find(|line| line.contains(&format!("@{}(", selected.linkage_name())))
        .unwrap_or_else(|| {
            panic!(
                "main should call selected linkage `{}`:\n{main_definition}",
                selected.linkage_name()
            )
        });
    assert!(
        selected_call.contains("(i32 19, i32 %"),
        "LLVM should pass the literal first and identity result second:\n{selected_call}"
    );
    assert!(
        !main_definition.contains(&format!("@{}(", rejected.linkage_name())),
        "main must not call the label-incompatible overload:\n{main_definition}"
    );

    for forbidden_llvm_identifier in ["%true", "%left", "%right", "%then"] {
        assert!(
            !llvm.contains(forbidden_llvm_identifier),
            "LLVM ABI text should not contain external-label identifier `{forbidden_llvm_identifier}`:\n{llvm}"
        );
    }
}

/// Finds one monomorphic source function by name and declaration offset.
///
fn monomorphic_function_at<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    name: &str,
    source_start: usize,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| {
            function.display_name() == name
                && function
                    .source_span()
                    .is_some_and(|span| span.start().offset() == source_start)
        })
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!(
            "expected one monomorphic `{name}` at source offset {source_start}, found {matching:#?}"
        );
    };
    function
}

/// Generates verified textual LLVM IR for one sealed runtime program.
///
fn generate_llvm(program: &lace_ir::MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(
        program,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .expect("the label-selected fixture should generate verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual LLVM request should not return object bytes");
    };
    llvm
}

/// Extracts one complete `i32`-returning definition by exact linkage symbol.
///
fn i32_llvm_function_definition<'ir>(llvm: &'ir str, linkage: &str) -> &'ir str {
    let anchor = format!("define i32 @{linkage}(");
    let start = llvm
        .find(&anchor)
        .unwrap_or_else(|| panic!("LLVM IR should define `{linkage}`:\n{llvm}"));
    let relative_end = llvm[start..]
        .find("\n}")
        .unwrap_or_else(|| panic!("LLVM definition `{linkage}` should have a closing brace"));
    &llvm[start..start + relative_end + "\n}".len()]
}

/// Parses and semantically checks the shared hosted fixture.
///
fn check(text: &str) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("external-label-code-generation-contract.lace", text);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete fixture should form a source span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let module =
        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse");

    lace_sema::check_module(lace_sema::KernelSyntaxInput::new(kernel.module()), &module)
        .expect("the label-selected runtime fixture should check")
}
