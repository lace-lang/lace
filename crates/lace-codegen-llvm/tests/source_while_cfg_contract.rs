//! Source-driven native-lowering contract for loop-carried SSA state.
//!
//! These tests begin with ordinary Lace source and observe the graph after
//! semantic checking, generic lowering, specialization, monomorphic sealing,
//! and LLVM emission. Monomorphic loop headers retain every typed semantic
//! carrier in source order. LLVM materializes phis only for value-bearing
//! carriers, erases Unit positions without shifting later values, and never
//! introduces stack storage for source mutation.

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

#[test]
fn specialized_unit_carrier_erases_without_shifting_material_loop_phis() {
    const SOURCE: &str =
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         implement Marker for Unit {}\n\
         func relay<T: Marker>(value: T) -> T { return value }\n\
         func cycle<T: Marker>(condition: Bool, old: T, replacement: T, initial_count: Int32, next_count: Int32) -> T {\n\
             var current = old\n\
             var running = condition\n\
             var count = initial_count\n\
             while running {\n\
                 current = relay<T>(replacement)\n\
                 running = false\n\
                 count = next_count\n\
             }\n\
             return current\n\
         }\n\
         func cycle_i32(condition: Bool, old: Int32, replacement: Int32, initial_count: Int32, next_count: Int32) -> Int32 {\n\
             return cycle<Int32>(condition, old, replacement, initial_count, next_count)\n\
         }\n\
         func cycle_unit(condition: Bool, old: Unit, replacement: Unit, initial_count: Int32, next_count: Int32) -> Unit {\n\
             return cycle<Unit>(condition, old, replacement, initial_count, next_count)\n\
         }\n";
    let program = monomorphic_program(SOURCE);
    let llvm_ir = generate_llvm_ir(&program).expect("both specialized loops should verify");
    let object = generate_object(&program).expect("both specialized loops should form host code");

    let unit_cycle = function_named_with_return_type(&program, "cycle", MonomorphicLIRType::Unit);
    let unit_header = unit_cycle
        .blocks()
        .iter()
        .find(|block| block.display_name() == Some("while.0.header"))
        .expect("cycle<Unit> should retain its loop header");
    assert_eq!(
        unit_header
            .parameters()
            .iter()
            .map(|parameter| parameter.type_())
            .collect::<Vec<_>>(),
        vec![
            MonomorphicLIRType::Unit,
            MonomorphicLIRType::Bool,
            MonomorphicLIRType::Int32,
        ],
        "Unit remains a typed, positionally aligned LIR carrier"
    );
    let unit_body = llvm_function_definition(&llvm_ir, unit_cycle);
    let unit_phis = unit_body
        .lines()
        .filter(|line| line.contains(" = phi "))
        .collect::<Vec<_>>();
    assert_eq!(unit_phis.len(), 2, "{unit_body}");
    assert!(unit_phis[0].contains(" phi i1 "), "{}", unit_phis[0]);
    assert!(
        unit_phis[0].contains("%condition")
            && unit_phis[0].contains("false")
            && unit_phis[0].contains("%while.0.body"),
        "{}",
        unit_phis[0]
    );
    assert!(unit_phis[1].contains(" phi i32 "), "{}", unit_phis[1]);
    assert!(
        unit_phis[1].contains("%initial_count")
            && unit_phis[1].contains("%next_count")
            && unit_phis[1].contains("%while.0.body"),
        "{}",
        unit_phis[1]
    );
    let unit_header_line = unit_body
        .lines()
        .next()
        .expect("the Unit specialization should have an LLVM definition");
    assert!(unit_header_line.starts_with("define void "), "{unit_body}");
    assert!(!unit_header_line.contains("%old"), "{unit_header_line}");
    assert!(
        !unit_header_line.contains("%replacement"),
        "{unit_header_line}"
    );
    assert!(
        unit_body
            .lines()
            .any(|line| line.trim_start().starts_with("call void ") && line.ends_with("()")),
        "the relay<Unit> call should retain control effects but no Unit operand:\n{unit_body}"
    );

    let int32_cycle = function_named_with_return_type(&program, "cycle", MonomorphicLIRType::Int32);
    let int32_body = llvm_function_definition(&llvm_ir, int32_cycle);
    let int32_phis = int32_body
        .lines()
        .filter(|line| line.contains(" = phi "))
        .collect::<Vec<_>>();
    assert_eq!(int32_phis.len(), 3, "{int32_body}");
    assert!(int32_phis[0].contains(" phi i32 "), "{}", int32_phis[0]);
    assert!(int32_phis[0].contains("%old"), "{}", int32_phis[0]);
    assert!(int32_phis[1].contains(" phi i1 "), "{}", int32_phis[1]);
    assert!(int32_phis[2].contains(" phi i32 "), "{}", int32_phis[2]);
    assert!(
        int32_phis[2].contains("%initial_count") && int32_phis[2].contains("%next_count"),
        "{}",
        int32_phis[2]
    );

    for body in [&unit_body, &int32_body] {
        for storage_operation in ["alloca ", "load ", "store "] {
            assert!(
                !body.contains(storage_operation),
                "specialized loop carriers must remain SSA, without `{storage_operation}`:\n{body}"
            );
        }
    }
    assert!(!object.is_empty());
}

fn monomorphic_program(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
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
    let checked =
        lace_sema::check_module(lace_sema::KernelSyntaxInput::new(kernel.module()), &syntax)
            .expect("the source while CFG contract should pass semantic analysis");
    let generic = lace_ir::lower_checked_program(&checked)
        .expect("the struct-free loop fixture should lower to generic LIR");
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
        panic!("expected one `{name}` returning {return_type:?}, found {matching:#?}")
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
