// # LLVM Code Generation Contract Tests
//
// These tests exercise the crate as a backend client sees it: LIR modules go in,
// one target-artifact request goes in, and either the requested artifact or a
// classified code-generation error comes out. The assertions use public
// artifacts and error kinds instead of private lowering structure.

// ## Dependencies
//
// Tests depend on the public LLVM code-generation API. They parse and lower a
// tiny Lace program so the backend receives ordinary public LIR.

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationError, LLVMCodeGenerationErrorKind,
    Target, TargetArtifact, TargetArtifactFormat,
};

#[test]
fn generates_textual_llvm_ir_for_a_returning_function() {
    let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let artifact = generate_target_artifact_with_llvm(
        std::slice::from_ref(&module),
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )
    .expect("function should generate LLVM IR");

    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        panic!("LLVM IR request should return textual LLVM IR");
    };

    assert!(llvm_ir.contains("define i32 @main()"));
    assert!(llvm_ir.contains("ret i32 0"));
}

#[test]
fn generates_host_object_code_for_a_returning_function() {
    let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let artifact = generate_target_artifact_with_llvm(
        std::slice::from_ref(&module),
        Target::Host,
        TargetArtifactFormat::ObjectCode,
    )
    .expect("function should generate host object code");

    let TargetArtifact::ObjectCode(object_code) = artifact else {
        panic!("host object request should return object code bytes");
    };

    assert!(!object_code.is_empty());
}

#[test]
fn textual_llvm_ir_preserves_lowered_function_parameters() {
    let module = lowered_module("func ignored(value: Int32) -> Int32\n{\n    return 0\n}\n");

    let llvm_ir = generate_llvm_ir(&[module]).expect("parameterized function should generate");

    assert!(llvm_ir.contains("define i32 @ignored(i32 %value)"));
    assert!(llvm_ir.contains("ret i32 0"));
}

#[test]
fn duplicate_llvm_symbols_are_code_generation_capability_errors() {
    let first_module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");
    let second_module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let error = generate_llvm_ir(&[first_module, second_module])
        .expect_err("duplicate LLVM symbols should be rejected by code generation");

    assert_eq!(
        error.kind(),
        LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability
    );
    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "LLVM code generator cannot create duplicate LLVM symbol `main`"
    );
}

#[test]
fn unencodable_int32_literals_are_code_generation_capability_errors() {
    let module = lowered_module("func main() -> Int32\n{\n    return 2147483648\n}\n");

    let error = generate_llvm_ir(&[module]).expect_err("literal should exceed Int32 range");

    assert_eq!(
        error.kind(),
        LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability
    );
    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "LLVM code generator cannot encode integer literal `2147483648` as i32"
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "LIR integer constant is not a signed Int32 value"
    );
}

fn generate_llvm_ir(modules: &[lace_ir::LIRModule]) -> Result<String, LLVMCodeGenerationError> {
    let artifact = generate_target_artifact_with_llvm(
        modules,
        Target::Host,
        TargetArtifactFormat::TextualLLVMIR,
    )?;

    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("LLVM IR target artifact request returned object code")
    };

    Ok(llvm_ir)
}

fn lowered_module(text: &str) -> lace_ir::LIRModule {
    use lace_ir::lower_checked_program;
    use lace_literate::TokenRange;
    use lace_sema::check_module;
    use lace_source::{BytePosition, SourceManager};

    let mut sources = SourceManager::new();
    let source_id = sources.add_source("test.lace", text);
    let source = sources.source(source_id).unwrap();
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .unwrap();
    let lexed_code_block = lace_lex::lex_code_block(source, whole_file_span).unwrap();
    let chunks = lace_literate::chunk_code_block(&lexed_code_block);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed_code_block.tokens().len()));
    let syntax_module = lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap();
    let checked = check_module(&syntax_module).expect("source should check");
    let mut lowered = lower_checked_program(&checked).expect("checked program should lower");

    lowered
        .pop()
        .expect("a checked program with one module should lower one module")
}
