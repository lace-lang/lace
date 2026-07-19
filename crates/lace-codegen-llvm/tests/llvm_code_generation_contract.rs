// # LLVM Code Generation Contract Tests
//
// These tests exercise the crate as a backend client sees it: one program-owned
// LIR graph goes in, one target-artifact request goes in, and either the
// requested artifact or a classified code-generation error comes out. The
// assertions use public artifacts and error kinds instead of private lowering
// structure.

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
    let program = lowered_program("func main() -> Int32\n{\n    return 0\n}\n");

    let artifact = generate_target_artifact_with_llvm(
        &program,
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
    let program = lowered_program("func main() -> Int32\n{\n    return 0\n}\n");

    let artifact = generate_target_artifact_with_llvm(
        &program,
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
    let program = lowered_program("func ignored(value: Int32) -> Int32\n{\n    return 0\n}\n");

    let llvm_ir = generate_llvm_ir(&program).expect("parameterized function should generate");

    assert!(llvm_ir.contains("define i32 @ignored(i32 %value)"));
    assert!(llvm_ir.contains("ret i32 0"));
}

#[test]
fn code_generation_uses_distinct_linkage_names_from_one_program_owner() {
    let program = lowered_program(
        "func select() -> Int32 { return 0 }\n\
         func select(value: Int32) -> Int32 { return 1 }\n",
    );
    let [first, second] = program.functions() else {
        panic!("the overload set should lower to two program-owned functions")
    };

    assert_eq!(
        function_name(&program, first),
        function_name(&program, second)
    );
    assert_ne!(first.linkage_stem(), second.linkage_stem());

    let llvm_ir = generate_llvm_ir(&program)
        .expect("same-spelled definitions should generate through distinct linkage names");
    assert!(
        llvm_ir.contains(&format!("define i32 @{}()", first.linkage_stem())),
        "the first function should use its LIR linkage identity"
    );
    assert!(
        llvm_ir.contains(&format!(
            "define i32 @{}(i32 %value)",
            second.linkage_stem()
        )),
        "the second function should use its distinct LIR linkage identity"
    );
}

#[test]
fn unencodable_int32_literals_are_code_generation_capability_errors() {
    let program = lowered_program("func main() -> Int32\n{\n    return 2147483648\n}\n");

    let error = generate_llvm_ir(&program).expect_err("literal should exceed Int32 range");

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

#[test]
fn direct_calls_are_structured_capability_errors_until_monomorphic_lowering() {
    let program = lowered_program(
        "func caller() -> Int32 { return target() }\n\
         func target() -> Int32 { return 0 }\n",
    );

    let error = generate_llvm_ir(&program)
        .expect_err("direct calls should stop at the current LLVM capability boundary");

    assert_eq!(
        error.kind(),
        LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("one direct call should produce one focused capability diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "LLVM code generator cannot lower direct LIR calls yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "direct call lowering requires the monomorphic LIR boundary"
    );
}

#[test]
fn returned_parameters_are_structured_capability_errors_until_value_seeding() {
    let program = lowered_program("func forward(value: Int32) -> Int32 { return value }\n");

    let error = generate_llvm_ir(&program)
        .expect_err("parameter forwarding should not become an undefined-value panic");

    assert_eq!(
        error.kind(),
        LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("one returned parameter should produce one focused capability diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "LLVM code generator cannot lower LIR parameter values yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "parameter value lowering requires the monomorphic LIR boundary"
    );
}

#[test]
fn generic_templates_stop_at_the_pre_emission_monomorphic_boundary() {
    let program = lowered_program("func identity<T>(value: T) -> T { return value }\n");

    let error = generate_llvm_ir(&program)
        .expect_err("a symbolic function template must not reach LLVM emission");

    assert_eq!(
        error.kind(),
        LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("one generic template should produce one focused capability diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "LLVM code generator cannot lower generic LIR templates before monomorphization"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "generic template requires the monomorphic LIR boundary"
    );
}

#[test]
fn concrete_int_types_report_the_exact_backend_subset_boundary() {
    const SOURCE: &str = "func value() -> Int { return 0 }";
    let program = lowered_program(SOURCE);

    let error = generate_llvm_ir(&program)
        .expect_err("platform Int is concrete but outside the current LLVM subset");

    assert_eq!(
        error.kind(),
        LLVMCodeGenerationErrorKind::UnsupportedCodeGenerationCapability
    );
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported concrete type should produce one diagnostic")
    };
    assert_eq!(
        diagnostic.message(),
        "LLVM code generator cannot lower this concrete LIR type yet"
    );
    assert_eq!(
        diagnostic.primary().message(),
        "type is outside the LLVM backend's Int32 subset"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), 0);
    assert_eq!(diagnostic.primary().span().end().offset(), SOURCE.len());
}

fn generate_llvm_ir(
    program: &lace_ir::GenericLIRProgram,
) -> Result<String, LLVMCodeGenerationError> {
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

fn lowered_program(text: &str) -> lace_ir::GenericLIRProgram {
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
    lower_checked_program(&checked).expect("checked program should lower")
}

fn function_name<'program>(
    program: &'program lace_ir::GenericLIRProgram,
    function: &lace_ir::GenericLIRFunction,
) -> &'program str {
    let declaration = program
        .declaration(function.declaration())
        .expect("function declarations belong to their generic LIR program");
    program
        .binding(declaration.binding())
        .and_then(|binding| binding.name().text())
        .expect("source functions have written names")
}
