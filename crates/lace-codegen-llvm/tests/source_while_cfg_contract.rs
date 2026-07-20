//! Source-driven native-lowering contract for loop-carried SSA state.
//!
//! This test begins with ordinary Lace source and observes the graph after
//! semantic checking, generic lowering, specialization, monomorphic sealing,
//! and LLVM emission. It proves that mutable loop state remains register SSA:
//! the header owns typed phis, the body supplies its final versions, and no
//! stack-storage fallback is introduced.

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationError, Target, TargetArtifact,
    TargetArtifactFormat,
};
use lace_ir::{MonomorphicLIRFunction, MonomorphicLIRProgram};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};

#[test]
fn source_while_emits_verified_header_phis_and_host_object_code() {
    const SOURCE: &str =
        "func replace_once(condition: Bool, old: Int32, replacement: Int32) -> Int32 {\n\
             var current = old\n\
             var running = condition\n\
             while running {\n\
                 running = false\n\
                 current = replacement\n\
             }\n\
             return current\n\
         }\n";
    let program = monomorphic_program(SOURCE);
    let function = function_named(&program, "replace_once");
    let llvm_ir = generate_llvm_ir(&program).expect("the source loop should verify");
    let object = generate_object(&program).expect("the source loop should form host object code");
    let body = llvm_function_definition(&llvm_ir, function);

    for block_name in ["while.0.header", "while.0.body", "while.0.exit"] {
        assert!(body.contains(block_name), "missing `{block_name}`:\n{body}");
    }
    assert!(body.contains("br i1 "), "{body}");
    let int32_phi = body
        .lines()
        .find(|line| line.contains(" = phi i32 "))
        .unwrap_or_else(|| panic!("current should materialize one Int32 header phi:\n{body}"));
    assert!(
        int32_phi.contains("%old") && int32_phi.contains("%entry"),
        "{int32_phi}"
    );
    assert!(
        int32_phi.contains("%replacement") && int32_phi.contains("%while.0.body"),
        "{int32_phi}"
    );
    assert_eq!(body.matches(" = phi i32 ").count(), 1, "{body}");
    for storage_operation in ["alloca ", "load ", "store "] {
        assert!(
            !body.contains(storage_operation),
            "loop-carried source locals must not introduce `{storage_operation}`:\n{body}"
        );
    }
    assert!(!object.is_empty());
}

fn monomorphic_program(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let source_id = sources.add_source("source-while-cfg-contract.lace", source);
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the complete source should form one span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    let syntax =
        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("source should parse");
    let checked = lace_sema::check_module(&syntax)
        .expect("the source while CFG contract should pass semantic analysis");
    let generic = lace_ir::lower_checked_program(&checked);
    lace_ir::monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "the source while CFG should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic `{name}`, found {matching:#?}")
    };
    function
}

fn llvm_function_definition(llvm_ir: &str, function: &MonomorphicLIRFunction) -> String {
    let linkage_marker = format!("@{}(", function.linkage_name());
    let mut lines = llvm_ir.lines();
    let header = lines
        .find(|line| line.starts_with("define ") && line.contains(&linkage_marker))
        .unwrap_or_else(|| {
            panic!(
                "LLVM IR should define `{}`:\n{llvm_ir}",
                function.linkage_name()
            )
        });
    let mut definition = String::from(header);

    for line in lines {
        definition.push('\n');
        definition.push_str(line);
        if line == "}" {
            return definition;
        }
    }
    panic!(
        "LLVM definition `{}` should end with a closing brace:\n{llvm_ir}",
        function.linkage_name()
    )
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> Result<String, LLVMCodeGenerationError> {
    let artifact = generate_target_artifact_with_llvm(
        program,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )?;
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("LLVM IR target artifact request returned object code")
    };
    Ok(llvm_ir)
}

fn generate_object(program: &MonomorphicLIRProgram) -> Result<Vec<u8>, LLVMCodeGenerationError> {
    let artifact = generate_target_artifact_with_llvm(
        program,
        Target::Host,
        TargetArtifactFormat::ObjectCode,
    )?;
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("object target artifact request returned LLVM IR")
    };
    Ok(object)
}
