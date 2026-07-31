//! Native lowering contracts for standard precondition termination.
//!
//! The ordinary wrapper must branch before its false path calls `llvm.trap`,
//! and that path must end in `unreachable`. The true path returns LLVM `void`
//! for Lace `Unit`. No foreign callable, runtime provider, C `abort`, or native
//! trap symbol participates, and a same-named user function remains ordinary.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{
    lower_checked_program, monomorphize_lir, MonomorphicLIRCallable, MonomorphicLIRFunction,
    MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram,
    MonomorphicLIRTerminatorKind,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const SOURCE: &str = "func require(condition: Bool) { precondition(condition) }\n\
                      func __lace_trap() {}\n\
                      func counterfeit() -> Int32 { __lace_trap(); return 7 }\n";

#[test]
fn standard_precondition_emits_one_terminal_llvm_trap_without_a_provider() {
    let program = monomorphic_program();
    assert!(program.foreign_functions().is_empty());
    assert!(program.compiler_operations().is_empty());

    let precondition = function_named(&program, "precondition");
    let trap_block = precondition
        .blocks()
        .iter()
        .find(|block| {
            matches!(
                block.terminator().kind(),
                MonomorphicLIRTerminatorKind::Trap
            )
        })
        .expect("sealed precondition should retain one terminal trap block");
    assert!(matches!(
        trap_block.instructions().last().map(|instruction| instruction.kind()),
        Some(MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::KernelIntrinsic(
                MonomorphicLIRKernelIntrinsic::Trap
            ),
            arguments,
            ..
        }) if arguments.is_empty()
    ));

    let llvm = generate_llvm(&program, TargetArtifactFormat::TextualLLVMIR);
    let TargetArtifact::TextualLLVMIR(llvm) = llvm else {
        panic!("the textual request should return LLVM IR");
    };
    let object = generate_llvm(&program, TargetArtifactFormat::ObjectCode);
    let TargetArtifact::ObjectCode(object) = object else {
        panic!("the object request should return bytes");
    };

    let body = llvm_function_definition(&llvm, precondition.linkage_name());
    assert!(body.contains("br i1 %condition"), "{body}");
    assert_eq!(body.matches("call void @llvm.trap()").count(), 1, "{body}");
    assert_eq!(
        body.lines()
            .filter(|line| line.trim() == "unreachable")
            .count(),
        1,
        "{body}",
    );
    assert_eq!(
        body.lines()
            .filter(|line| line.trim() == "ret void")
            .count(),
        1,
        "the successful path returns Lace Unit exactly once:\n{body}",
    );

    let require = function_named(&program, "require");
    let require_body = llvm_function_definition(&llvm, require.linkage_name());
    assert!(require_body.contains(&format!("call void @{}(", precondition.linkage_name())));
    assert!(!require_body.contains("@llvm.trap"), "{require_body}");

    let counterfeit = function_named(&program, "counterfeit");
    let counterfeit_body = llvm_function_definition(&llvm, counterfeit.linkage_name());
    assert!(
        !counterfeit_body.contains("@llvm.trap"),
        "{counterfeit_body}"
    );
    assert!(counterfeit_body.contains("ret i32 7"), "{counterfeit_body}");
    assert!(!llvm.contains("@abort("), "{llvm}");
    assert!(!object.is_empty());
}

fn monomorphic_program() -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("precondition-code-generation-contract.lace", SOURCE);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the standard precondition fixture should check");
    let generic = lower_checked_program(&checked)
        .expect("the checked precondition fixture should lower generically");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "the precondition fixture should seal as monomorphic LIR: {:?}",
            error.diagnostics(),
        )
    })
}

fn generate_llvm(program: &MonomorphicLIRProgram, format: TargetArtifactFormat) -> TargetArtifact {
    generate_target_artifact_with_llvm(program, format)
        .expect("precondition lowering should produce verifier-clean target output")
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let matches = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect::<Vec<_>>();
    let [function] = matches.as_slice() else {
        panic!(
            "expected one monomorphic `{name}` function, found {}",
            matches.len()
        );
    };
    function
}

fn llvm_function_definition<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let linkage = format!("@{linkage_name}(");
    let header = module
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&linkage))
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`:\n{module}"));
    let start = module
        .find(header)
        .expect("a selected LLVM header remains in its source module");
    let definition = &module[start..];
    let end = definition
        .find("\n}\n")
        .map(|end| end + "\n}\n".len())
        .unwrap_or_else(|| panic!("LLVM definition `{linkage_name}` should close:\n{definition}"));
    &definition[..end]
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
