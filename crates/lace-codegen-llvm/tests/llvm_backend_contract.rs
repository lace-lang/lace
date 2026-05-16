// # LLVM Backend Contract Tests
//
// These tests exercise the crate as a backend client sees it: LIR modules go in,
// requested artifacts or classified backend errors come out. The assertions use
// public artifacts and error kinds instead of private translator structure.

// ## Dependencies
//
// Tests depend on the public LLVM backend API. LLVM-enabled tests also parse and
// lower a tiny Lace program so the backend receives ordinary public LIR.

#[cfg(not(feature = "llvm"))]
use lace_codegen_llvm::emit_host_object_modules;
#[cfg(feature = "llvm")]
use lace_codegen_llvm::{
    emit_host_object_module, emit_llvm_ir_module, emit_llvm_ir_modules, LLVMArtifact, LLVMTarget,
};
use lace_codegen_llvm::{emit_llvm_artifact, LLVMArtifactRequest, LLVMBackendErrorKind};

#[cfg(not(feature = "llvm"))]
#[test]
fn disabled_build_reports_backend_unavailable_for_every_artifact_request() {
    let error = emit_llvm_artifact(&[], LLVMArtifactRequest::LLVMIR)
        .expect_err("backend should be unavailable");

    assert_eq!(error.kind(), LLVMBackendErrorKind::BackendUnavailable);
    assert_eq!(
        error.to_string(),
        "LLVM backend is not available; rebuild with the `llvm` Cargo feature"
    );
    assert!(error.diagnostics().is_empty());

    let error = emit_host_object_modules(&[]).expect_err("backend should be unavailable");

    assert_eq!(error.kind(), LLVMBackendErrorKind::BackendUnavailable);
    assert_eq!(
        error.to_string(),
        "LLVM backend is not available; rebuild with the `llvm` Cargo feature"
    );
}

#[cfg(feature = "llvm")]
#[test]
fn emits_textual_llvm_ir_for_a_returning_function() {
    let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let artifact = emit_llvm_artifact(std::slice::from_ref(&module), LLVMArtifactRequest::LLVMIR)
        .expect("function should emit as LLVM IR");

    let LLVMArtifact::LLVMIR(llvm_ir) = artifact else {
        panic!("LLVM IR request should return textual LLVM IR");
    };

    assert!(llvm_ir.contains("define i32 @main()"));
    assert!(llvm_ir.contains("ret i32 0"));
}

#[cfg(feature = "llvm")]
#[test]
fn emits_host_object_code_for_a_returning_function() {
    let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let artifact = emit_llvm_artifact(
        std::slice::from_ref(&module),
        LLVMArtifactRequest::ObjectCode {
            target: LLVMTarget::Host,
        },
    )
    .expect("function should emit as host object code");

    let LLVMArtifact::ObjectCode(object_code) = artifact else {
        panic!("object request should return object code bytes");
    };

    assert!(!object_code.is_empty());
}

#[cfg(feature = "llvm")]
#[test]
fn textual_llvm_ir_preserves_lowered_function_parameters() {
    let module = lowered_module("func ignored(value: Int32) -> Int32\n{\n    return 0\n}\n");

    let llvm_ir = emit_llvm_ir_module(&module).expect("parameterized function should emit");

    assert!(llvm_ir.contains("define i32 @ignored(i32 %value)"));
    assert!(llvm_ir.contains("ret i32 0"));
}

#[cfg(feature = "llvm")]
#[test]
fn convenience_helpers_match_the_artifact_request_contract() {
    let module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let llvm_ir = emit_llvm_ir_module(&module).expect("helper should emit LLVM IR");
    let object_code = emit_host_object_module(&module).expect("helper should emit object code");

    assert!(llvm_ir.contains("define i32 @main()"));
    assert!(!object_code.is_empty());
}

#[cfg(feature = "llvm")]
#[test]
fn duplicate_llvm_symbols_are_backend_capability_errors() {
    let first_module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");
    let second_module = lowered_module("func main() -> Int32\n{\n    return 0\n}\n");

    let error = emit_llvm_ir_modules(&[first_module, second_module])
        .expect_err("duplicate LLVM symbols should be rejected by the backend");

    assert_eq!(
        error.kind(),
        LLVMBackendErrorKind::UnsupportedBackendCapability
    );
    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "LLVM backend cannot emit duplicate LLVM symbol `main`"
    );
}

#[cfg(feature = "llvm")]
#[test]
fn unencodable_int32_literals_are_backend_capability_errors() {
    let module = lowered_module("func main() -> Int32\n{\n    return 2147483648\n}\n");

    let error = emit_llvm_ir_module(&module).expect_err("literal should exceed Int32 range");

    assert_eq!(
        error.kind(),
        LLVMBackendErrorKind::UnsupportedBackendCapability
    );
    assert_eq!(error.diagnostics().len(), 1);
    assert_eq!(
        error.diagnostics()[0].message(),
        "LLVM backend cannot encode integer literal `2147483648` as i32"
    );
    assert_eq!(
        error.diagnostics()[0].primary().message(),
        "LIR integer constant is not a signed Int32 value"
    );
}

#[cfg(feature = "llvm")]
fn lowered_module(text: &str) -> lace_ir::LIRModule {
    use lace_ir::lower_hir_module;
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
    let hir_module = check_module(&syntax_module).expect("source should check");

    lower_hir_module(&hir_module).expect("checked HIR should lower")
}
