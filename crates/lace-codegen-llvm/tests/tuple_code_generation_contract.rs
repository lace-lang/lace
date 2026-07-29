//! Black-box contracts for lowering sealed structural tuples into LLVM.
//!
//! LLVM may choose an internal aggregate identity and layout, but each
//! nonempty tuple must remain a first-class value across construction, calls,
//! returns, and projection. Logical Unit elements consume no payload while
//! retaining their ordinal and the surrounding nonempty structural shape.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use inkwell::context::Context;
use inkwell::memory_buffer::MemoryBuffer;
use inkwell::module::Module;
use inkwell::targets::TargetData;
use inkwell::types::BasicMetadataTypeEnum;
use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    lower_checked_program, monomorphize_lir, MonomorphicLIRFunction, MonomorphicLIRProgram,
};
use lace_sema::{check_module, KernelSyntaxInput};
use lace_source::SourceManager;

#[test]
fn mixed_tuple_values_cross_llvm_aggregate_boundaries() {
    let program = monomorphic_program(
        "func make(first: Int32, marker: Unit, last: Int32) \
             -> Tuple<Int32, Unit, Int32> {\n\
             return (first, marker, last)\n\
         }\n\
         func relay(value: (Int32, Unit, Int32)) -> Tuple<Int32, Unit, Int32> {\n\
             return value\n\
         }\n\
         func read_last(value: Tuple<Int32, Unit, Int32>) -> Int32 {\n\
             return value.2\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let context = Context::create();
    let module = parse_llvm_module(&context, &llvm_ir);
    let make_function = llvm_function(&module, function_named(&program, "make").linkage_name());
    let tuple_type = make_function
        .get_type()
        .get_return_type()
        .expect("a nonempty tuple return is materialized");
    let make = llvm_function_definition(&llvm_ir, function_named(&program, "make").linkage_name());
    let read_last = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "read_last").linkage_name(),
    );

    assert!(
        tuple_type.is_struct_type(),
        "a structural tuple should use an LLVM aggregate type"
    );
    assert!(
        make.lines()
            .any(|line| line.contains("insertvalue") && line.ends_with(", 0")),
        "the first materialized element should retain logical ordinal zero:\n{make}",
    );
    assert!(
        make.lines()
            .any(|line| line.contains("insertvalue") && line.ends_with(", 2")),
        "the element after Unit should retain logical ordinal two:\n{make}",
    );
    let relay_function = llvm_function(&module, function_named(&program, "relay").linkage_name());
    assert_eq!(
        relay_function.get_type().get_return_type(),
        Some(tuple_type),
        "one structural aggregate type should cross the return boundary"
    );
    assert_eq!(
        relay_function.get_type().get_param_types(),
        [BasicMetadataTypeEnum::from(tuple_type)],
        "one structural aggregate type should cross the parameter boundary"
    );
    assert!(
        read_last
            .lines()
            .any(|line| line.contains("extractvalue") && line.ends_with(", 2")),
        "projection should use the source tuple ordinal:\n{read_last}",
    );
    assert!(
        !object.is_empty(),
        "a closed structural tuple graph should form host object code",
    );
}

#[test]
fn tuple_control_flow_joins_use_materialized_aggregate_phis() {
    let program = monomorphic_program(
        "func choose(condition: Bool,\n\
                     first: Tuple<Int32, Unit, Int32>,\n\
                     second: Tuple<Int32, Unit, Int32>)\n\
             -> Tuple<Int32, Unit, Int32> {\n\
             var result = first\n\
             if condition { result = second }\n\
             return result\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let choose =
        llvm_function_definition(&llvm_ir, function_named(&program, "choose").linkage_name());

    assert!(
        choose.lines().any(|line| line.contains(" = phi ")),
        "a tuple-valued mutable join should use one materialized aggregate phi:\n{choose}"
    );
    assert!(
        !object.is_empty(),
        "a tuple-valued control-flow join should form host object code"
    );
}

#[test]
fn tuple_updates_use_exact_ordinals_and_erase_unit_replacement_work() {
    let program = monomorphic_program(
        "func replace(input: Tuple<Int32, Unit>, replacement: Int32) \
             -> Tuple<Int32, Unit> {\n\
             var current = input\n\
             current.0 = replacement\n\
             current.1 = ()\n\
             return current\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let replace =
        llvm_function_definition(&llvm_ir, function_named(&program, "replace").linkage_name());
    let insertions = replace
        .lines()
        .filter(|line| line.contains("insertvalue"))
        .collect::<Vec<_>>();

    assert_eq!(
        insertions.len(),
        1,
        "replacing Unit should reuse the aggregate produced by the materialized update:\n{replace}"
    );
    assert!(
        insertions[0].ends_with(", 0"),
        "the materialized replacement should use exact logical ordinal zero:\n{replace}"
    );
    assert!(
        !object.is_empty(),
        "a functionally updated tuple should form host object code"
    );
}

#[test]
fn a_struct_tuple_and_nested_struct_form_one_aggregate_layout() {
    let program = monomorphic_program(
        "struct Leaf { let value: Int32 }\n\
         struct Envelope { let payload: Tuple<Unit, Leaf> }\n\
         func make_leaf(value: Int32) -> Leaf { return Leaf(value: value) }\n\
         func make_envelope(value: Int32) -> Envelope {\n\
             return Envelope(payload: ((), make_leaf(value)))\n\
         }\n\
         func read(input: Envelope) -> Int32 { return input.payload.1.value }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let context = Context::create();
    let module = parse_llvm_module(&context, &llvm_ir);
    let leaf_type = llvm_function(
        &module,
        function_named(&program, "make_leaf").linkage_name(),
    )
    .get_type()
    .get_return_type()
    .expect("make_leaf returns one materialized nominal value")
    .into_struct_type();
    let envelope_type = llvm_function(
        &module,
        function_named(&program, "make_envelope").linkage_name(),
    )
    .get_type()
    .get_return_type()
    .expect("make_envelope returns one materialized nominal value")
    .into_struct_type();
    let envelope_fields = envelope_type.get_field_types();
    let [payload_type] = envelope_fields.as_slice() else {
        panic!("Envelope should retain its one logical payload field")
    };
    let payload_type = payload_type.into_struct_type();
    let payload_elements = payload_type.get_field_types();
    let [unit_type, payload_leaf_type] = payload_elements.as_slice() else {
        panic!("the structural payload should retain both logical elements")
    };

    assert_eq!(unit_type.into_struct_type().count_fields(), 0);
    assert_eq!(
        payload_leaf_type.into_struct_type(),
        leaf_type,
        "a tuple element should retain the exact contained nominal identity"
    );
    assert!(
        !object.is_empty(),
        "a struct containing a tuple containing a struct should form host object code"
    );
}

#[test]
fn nonempty_all_unit_tuples_keep_distinct_zero_sized_shapes() {
    let program = monomorphic_program(
        "func make_singleton() -> Tuple<Unit> { return Tuple(()) }\n\
         func make_pair() -> Tuple<Unit, Unit> { return ((), ()) }\n\
         func relay_pair(value: Tuple<Unit, Unit>) -> Tuple<Unit, Unit> {\n\
             return value\n\
         }\n\
         func read_second(value: Tuple<Unit, Unit>) -> Unit { return value.1 }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let context = Context::create();
    let module = parse_llvm_module(&context, &llvm_ir);
    let target_data = TargetData::create(
        module
            .get_data_layout()
            .as_str()
            .to_str()
            .expect("the configured LLVM data layout is UTF-8"),
    );
    let singleton = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "make_singleton").linkage_name(),
    );
    let pair = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "make_pair").linkage_name(),
    );
    let singleton_type = llvm_function(
        &module,
        function_named(&program, "make_singleton").linkage_name(),
    )
    .get_type()
    .get_return_type()
    .expect("a singleton tuple remains materialized")
    .into_struct_type();
    let pair_type = llvm_function(
        &module,
        function_named(&program, "make_pair").linkage_name(),
    )
    .get_type()
    .get_return_type()
    .expect("an all-Unit pair remains materialized")
    .into_struct_type();
    let read_second = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "read_second").linkage_name(),
    );

    assert_ne!(
        singleton_type, pair_type,
        "tuple arity participates in structural type identity",
    );
    assert_eq!(singleton_type.count_fields(), 1);
    assert_eq!(pair_type.count_fields(), 2);
    assert_eq!(
        target_data.get_store_size(&singleton_type),
        0,
        "a singleton Unit tuple has no target storage payload"
    );
    assert_eq!(
        target_data.get_store_size(&pair_type),
        0,
        "an all-Unit pair has no target storage payload"
    );
    assert!(
        !singleton.contains("insertvalue") && !pair.contains("insertvalue"),
        "Unit elements should not materialize LLVM payloads:\n{singleton}\n{pair}",
    );
    let relay_function = llvm_function(
        &module,
        function_named(&program, "relay_pair").linkage_name(),
    );
    assert_eq!(
        relay_function.get_type().get_return_type(),
        Some(pair_type.into()),
        "a zero-sized tuple remains returnable"
    );
    assert_eq!(
        relay_function.get_type().get_param_types(),
        [pair_type.into()],
        "a zero-sized tuple remains passable"
    );
    let read_second_function = llvm_function(
        &module,
        function_named(&program, "read_second").linkage_name(),
    );
    assert!(
        read_second_function.get_type().get_return_type().is_none(),
        "projecting Unit still produces an erased Unit result"
    );
    assert_eq!(
        read_second_function.get_type().get_param_types(),
        [pair_type.into()],
        "the all-Unit tuple base remains a materialized parameter"
    );
    assert!(
        !read_second.contains("extractvalue"),
        "projecting Unit should create no meaningful LLVM value:\n{read_second}",
    );
    assert!(
        !object.is_empty(),
        "distinct all-Unit tuple shapes should form host object code",
    );
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("closed structural tuples should lower to textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("a textual LLVM request returned object code")
    };
    llvm_ir
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("closed structural tuples should lower to host object code");
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("an object-code request returned textual LLVM IR")
    };
    object
}

fn parse_llvm_module<'ctx>(context: &'ctx Context, llvm_ir: &str) -> Module<'ctx> {
    let mut terminated_ir = llvm_ir.as_bytes().to_vec();
    terminated_ir.push(0);
    let buffer = MemoryBuffer::create_from_memory_range_copy(
        &terminated_ir,
        "tuple-code-generation-contract.ll",
    );
    context
        .create_module_from_ir(buffer)
        .unwrap_or_else(|error| panic!("generated tuple LLVM IR should parse: {error}"))
}

fn llvm_function<'ctx>(
    module: &Module<'ctx>,
    linkage_name: &str,
) -> inkwell::values::FunctionValue<'ctx> {
    module
        .get_function(linkage_name)
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`"))
}

fn llvm_function_header<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let linkage = format!("@{linkage_name}(");
    module
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&linkage))
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`:\n{module}"))
}

fn llvm_function_definition<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let header = llvm_function_header(module, linkage_name);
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

fn monomorphic_program(source: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let module = parse_plain_module(&mut sources, "tuple-code-generation-contract.lace", source)
        .expect("the tuple code-generation contract should parse");
    let checked = check_module(KernelSyntaxInput::new(kernel.module()), module.module())
        .expect("the tuple code-generation contract should pass semantic analysis");
    let generic = lower_checked_program(&checked)
        .expect("structural tuple values should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "structural tuple values should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("expected one monomorphic function named `{name}`"))
}
