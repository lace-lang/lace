//! Source-driven LLVM code-generation contracts for conditional CFGs.
//!
//! These tests begin with Lace source rather than representation fixtures. They
//! prove that checked conditional meaning survives generic lowering,
//! specialization, monomorphic sealing, and LLVM emission as one verifier-clean
//! graph. LLVM consumes exact sealed block identities; it must not flatten both
//! arms into eager evaluation, invent phis for values that already dominate a
//! continuation, or lose exact predecessor values for mutable-version joins.
//! Typed Unit joins remain visible in monomorphic LIR but erase here.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationError, TargetArtifact,
    TargetArtifactFormat,
};
use lace_ir::{MonomorphicLIRFunction, MonomorphicLIRProgram, MonomorphicLIRType};
use lace_literate::TokenRange;
use lace_source::{BytePosition, SourceManager};
use lace_target::Target;

#[test]
fn generic_choose_emits_a_deterministic_verified_llvm_branch() {
    const SOURCE: &str = "func choose<T>(condition: Bool, left: T, right: T) -> T {\n\
             if condition { return left } else { return right }\n\
         }\n\
         func use_choose(condition: Bool, left: Int32, right: Int32) -> Int32 {\n\
             return choose<Int32>(condition, left, right)\n\
         }\n";
    let first = monomorphic_program(SOURCE);
    let second = monomorphic_program(SOURCE);
    let choose = function_named(&first, "choose");
    let first_llvm = generate_llvm_ir(&first).expect("the conditional graph should verify");
    let second_llvm = generate_llvm_ir(&second).expect("independent lowering should also verify");
    let object = generate_object(&first).expect("the conditional graph should form host code");
    let body = llvm_function_definition(&first_llvm, choose);

    assert_eq!(first_llvm, second_llvm);
    assert!(body.contains("br i1 %condition"), "{body}");
    assert!(body.contains("ret i32 %left"), "{body}");
    assert!(body.contains("ret i32 %right"), "{body}");
    assert_eq!(body.matches("ret i32").count(), 2, "{body}");
    assert!(
        !body.contains(" phi "),
        "two returning alternatives have no synthetic join:\n{body}"
    );
    assert!(!object.is_empty());
}

#[test]
fn continuing_and_missing_else_paths_reuse_a_dominating_outer_value() {
    const SOURCE: &str = "func with_else(condition: Bool, value: Int32) -> Int32 {\n\
             let outer = value\n\
             if condition {} else {}\n\
             return outer\n\
         }\n\
         func without_else(condition: Bool, value: Int32) -> Int32 {\n\
             let outer = value\n\
             if condition {}\n\
             return outer\n\
         }\n";
    let program = monomorphic_program(SOURCE);
    let llvm_ir = generate_llvm_ir(&program).expect("both continuation graphs should verify");
    let object = generate_object(&program).expect("both continuation graphs should form host code");
    let with_else = llvm_function_definition(&llvm_ir, function_named(&program, "with_else"));
    let without_else = llvm_function_definition(&llvm_ir, function_named(&program, "without_else"));

    for body in [&with_else, &without_else] {
        assert!(body.contains("br i1 %condition"), "{body}");
        assert!(body.contains("ret i32 %value"), "{body}");
        assert!(
            !body.contains(" phi "),
            "a dominating pre-branch value needs no LLVM phi:\n{body}"
        );
    }
    assert_eq!(
        with_else.matches("br label").count(),
        2,
        "both written continuing arms should branch to the join:\n{with_else}"
    );
    assert_eq!(
        without_else.matches("br label").count(),
        1,
        "the omitted else should be the conditional's direct false-to-join edge:\n{without_else}"
    );
    assert!(!object.is_empty());
}

#[test]
fn mutable_generic_joins_emit_exact_int32_phis_and_erase_unit_payloads() {
    const SOURCE: &str = "func merge<T>(condition: Bool, old: T, replacement: T) -> T {\n\
             var value = old\n\
             if condition { value = replacement }\n\
             return value\n\
         }\n\
         func merge_i32(condition: Bool, old: Int32, replacement: Int32) -> Int32 {\n\
             return merge<Int32>(condition, old, replacement)\n\
         }\n\
         func merge_unit(condition: Bool, old: Unit, replacement: Unit) -> Unit {\n\
             return merge<Unit>(condition, old, replacement)\n\
         }\n";
    let program = monomorphic_program(SOURCE);
    let llvm_ir = generate_llvm_ir(&program).expect("both mutable joins should verify");
    let object = generate_object(&program).expect("both mutable joins should form host code");

    let int32_merge = function_named_with_return_type(&program, "merge", MonomorphicLIRType::Int32);
    let int32_body = llvm_function_definition(&llvm_ir, int32_merge);
    let phi = int32_body
        .lines()
        .find(|line| line.contains(" = phi i32 "))
        .unwrap_or_else(|| panic!("the differing Int32 versions require one phi:\n{int32_body}"));
    assert!(phi.contains("%old") && phi.contains("%entry"), "{phi}");
    assert!(
        phi.contains("%replacement") && phi.contains("%conditional.0.arm.0"),
        "{phi}"
    );
    assert_eq!(int32_body.matches(" = phi i32 ").count(), 1, "{int32_body}");
    for forbidden in [" alloca ", " load ", " store "] {
        assert!(
            !int32_body.contains(forbidden),
            "mutable source locals remain SSA and must not emit `{forbidden}`:\n{int32_body}"
        );
    }

    let unit_merge = function_named_with_return_type(&program, "merge", MonomorphicLIRType::Unit);
    let unit_body = llvm_function_definition(&llvm_ir, unit_merge);
    assert!(unit_body.starts_with("define void "), "{unit_body}");
    assert!(unit_body.contains("br i1 %condition"), "{unit_body}");
    assert!(unit_body.contains("ret void"), "{unit_body}");
    assert!(
        !unit_body.contains(" phi "),
        "typed Unit join payloads erase at the LLVM boundary:\n{unit_body}"
    );
    assert!(!object.is_empty());
}

fn monomorphic_program(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("source-conditional-cfg-contract.lace", source);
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
    let checked =
        lace_sema::check_module(lace_sema::KernelSyntaxInput::new(kernel.module()), &syntax)
            .expect("the source conditional CFG contract should pass semantic analysis");
    let generic = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free conditional fixture should lower to generic LIR");
    lace_ir::monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "conditional CFGs should seal as monomorphic LIR: {:?}",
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

fn function_named_with_return_type<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
    return_type: MonomorphicLIRType,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name && function.return_type() == return_type)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic `{name}` returning {return_type:?}, found {matching:#?}")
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
