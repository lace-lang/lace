//! Black-box contracts for immutable static String lowering.
//!
//! The logical value is one by-value `{address, count}` descriptor. Its address
//! names a private exact-size byte object, including zero-size and embedded-NUL
//! payloads, and its count uses the selected Lace `Int`. Dynamic observation
//! must trap on both signed bounds before LLVM forms an inbounds byte address.

#[path = "support/core_program.rs"]
mod core_program;
#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use core_program::monomorphic_core_program;
use inkwell::context::Context;
use inkwell::memory_buffer::MemoryBuffer;
use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{MonomorphicLIRFunction, MonomorphicLIRProgram};

#[test]
fn literals_use_exact_private_storage_and_length_bearing_descriptors() {
    let program = monomorphic_core_program(
        "static-string-code-generation-contract.lace",
        "struct Envelope { let text: String }\n\
         enum Message { case Text(String); case Empty }\n\
         func empty() -> String { return \"\" }\n\
         func nul() -> String { return \"a\\0b\" }\n\
         func non_ascii() -> String { return \"\\u{e9}\" }\n\
         func relay(value: String) -> String { return value }\n\
         func tuple(value: String) -> (String, Int32) { return (value, 1) }\n\
         func array(value: String) -> Array<1, String> { return [value] }\n\
         func envelope(value: String) -> Envelope { return Envelope(text: value) }\n\
         func message(value: String) -> Message { return Message.Text(value) }\n\
         func count(value: String) -> Int {\n\
             return Core.utf8_code_unit_count(of: value)\n\
         }\n",
    );
    let llvm = generate_llvm(&program, TargetArtifactFormat::TextualLLVMIR);
    let TargetArtifact::TextualLLVMIR(llvm) = llvm else {
        panic!("a textual LLVM request should return text")
    };
    let object = generate_llvm(&program, TargetArtifactFormat::ObjectCode);
    let TargetArtifact::ObjectCode(object) = object else {
        panic!("an object request should return bytes")
    };
    let context = Context::create();
    let module = parse_module(&context, &llvm);

    for (function, expected_count) in [("empty", 0_u32), ("nul", 3), ("non_ascii", 2)] {
        let return_type = llvm_function(&module, function_named(&program, function))
            .get_type()
            .get_return_type()
            .expect("String results are materialized")
            .into_struct_type();
        assert_eq!(return_type.count_fields(), 2);
        assert!(return_type
            .get_field_type_at_index(0)
            .is_some_and(|type_| type_.is_pointer_type()));
        assert!(return_type
            .get_field_type_at_index(1)
            .is_some_and(|type_| type_.is_int_type()));
        assert!(
            llvm.lines().any(|line| {
                line.contains("private unnamed_addr constant")
                    && line.contains(&format!("[{expected_count} x i8]"))
            }),
            "missing exact {expected_count}-byte static storage:\n{llvm}",
        );
    }
    assert!(
        llvm.contains("c\"a\\00b\""),
        "embedded NUL is payload:\n{llvm}"
    );
    assert!(
        llvm.contains("c\"\\C3\\A9\""),
        "non-ASCII text uses exact canonical UTF-8:\n{llvm}",
    );
    assert!(
        llvm_function_definition(&llvm, function_named(&program, "count")).contains("extractvalue"),
        "count observes the descriptor rather than scanning storage:\n{llvm}",
    );
    assert!(!object.is_empty());
}

#[test]
fn dynamic_bounds_precede_addressing_while_known_access_needs_no_guard() {
    let program = monomorphic_core_program(
        "static-string-index-code-generation-contract.lace",
        "func known() -> Byte {\n\
             return Core.utf8_code_unit(of: \"A\\u{e9}\", at: 2)\n\
         }\n\
         func dynamic(value: String, index: Int) -> Byte {\n\
             return Core.utf8_code_unit(of: value, at: index)\n\
         }\n",
    );
    let llvm = generate_llvm(&program, TargetArtifactFormat::TextualLLVMIR);
    let TargetArtifact::TextualLLVMIR(llvm) = llvm else {
        panic!("a textual LLVM request should return text")
    };
    let known = llvm_function_definition(&llvm, function_named(&program, "known"));
    let dynamic = llvm_function_definition(&llvm, function_named(&program, "dynamic"));

    assert!(!known.contains("icmp slt"), "{known}");
    assert!(!known.contains("icmp sge"), "{known}");
    assert!(known.contains("getelementptr inbounds"), "{known}");
    assert!(known.contains("load i8"), "{known}");

    for marker in [
        "icmp slt",
        "icmp sge",
        "llvm.trap",
        "getelementptr inbounds",
        "load i8",
    ] {
        assert!(dynamic.contains(marker), "missing `{marker}`:\n{dynamic}");
    }
    let gep = dynamic.find("getelementptr inbounds").unwrap();
    let load = dynamic.find("load i8").unwrap();
    assert!(dynamic.find("icmp slt").unwrap() < gep, "{dynamic}");
    assert!(dynamic.find("icmp sge").unwrap() < gep, "{dynamic}");
    assert!(dynamic.find("llvm.trap").unwrap() < gep, "{dynamic}");
    assert!(gep < load, "{dynamic}");
}

#[test]
fn a_string_valued_conditional_join_uses_one_descriptor_phi() {
    let program = monomorphic_core_program(
        "static-string-cfg-code-generation-contract.lace",
        "func choose(condition: Bool, left: String, right: String) -> String {\n\
             var selected = left\n\
             if condition { selected = right }\n\
             return selected\n\
         }\n",
    );
    let llvm = generate_llvm(&program, TargetArtifactFormat::TextualLLVMIR);
    let TargetArtifact::TextualLLVMIR(llvm) = llvm else {
        panic!("a textual LLVM request should return text")
    };
    let choose = function_named(&program, "choose");
    let definition = llvm_function_definition(&llvm, choose);
    let context = Context::create();
    let module = parse_module(&context, &llvm);
    let descriptor_type = llvm_function(&module, choose)
        .get_type()
        .get_return_type()
        .expect("String results are materialized")
        .print_to_string()
        .to_string();
    let phi = definition
        .lines()
        .find(|line| line.contains(&format!(" = phi {descriptor_type} ")))
        .unwrap_or_else(|| {
            panic!("the String-valued join should emit one descriptor phi:\n{definition}")
        });

    assert!(phi.contains("%left"), "{phi}");
    assert!(phi.contains("%right"), "{phi}");
    assert_eq!(definition.matches(" = phi ").count(), 1, "{definition}");
    let object = generate_llvm(&program, TargetArtifactFormat::ObjectCode);
    let TargetArtifact::ObjectCode(object) = object else {
        panic!("an object request should return bytes")
    };
    assert!(!object.is_empty());
}

fn generate_llvm(program: &MonomorphicLIRProgram, format: TargetArtifactFormat) -> TargetArtifact {
    generate_target_artifact_with_llvm(program, format)
        .expect("runtime-ready static String values should lower through LLVM")
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("the fixture should contain `{name}`"))
}

fn llvm_function<'context>(
    module: &inkwell::module::Module<'context>,
    function: &MonomorphicLIRFunction,
) -> inkwell::values::FunctionValue<'context> {
    module
        .get_function(function.linkage_name())
        .unwrap_or_else(|| panic!("LLVM should define `{}`", function.linkage_name()))
}

fn parse_module<'context>(
    context: &'context Context,
    llvm: &str,
) -> inkwell::module::Module<'context> {
    let mut terminated = llvm.as_bytes().to_vec();
    terminated.push(0);
    let buffer = MemoryBuffer::create_from_memory_range_copy(&terminated, "string-contract.ll");
    context
        .create_module_from_ir(buffer)
        .expect("generated String LLVM should parse")
}

fn llvm_function_definition<'text>(
    llvm: &'text str,
    function: &MonomorphicLIRFunction,
) -> &'text str {
    let marker = format!("@{}(", function.linkage_name());
    let start = llvm
        .match_indices("define ")
        .find_map(|(start, _)| {
            llvm[start..]
                .find('\n')
                .filter(|line_end| llvm[start..start + *line_end].contains(&marker))
                .map(|_| start)
        })
        .unwrap_or_else(|| panic!("LLVM should define `{}`:\n{llvm}", function.linkage_name()));
    let end = llvm[start..]
        .find("\n}")
        .map(|offset| start + offset + 2)
        .unwrap_or(llvm.len());
    &llvm[start..end]
}
