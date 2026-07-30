//! Black-box contracts for the private LLVM representation of fixed Arrays.
//!
//! Array identity remains the compact logical pair `(N, T)` in sealed LIR.
//! LLVM may choose a private aggregate carrier, but construction must preserve
//! source element order, every nonempty Array must cross calls and control-flow
//! joins as one value, and structural operations must preserve their checked
//! LIR contracts. A proven index extracts one ordinal directly. A runtime index
//! tests both signed bounds before a backend-private spill, address, and load;
//! entry allocation keeps that mechanism safe inside loops. Zero-count Arrays
//! are more exacting: they remain materialized with an element-independent
//! empty carrier while requiring no storage, layout, or containment edge for
//! `T`. Unit elements likewise retain `N` logical slots and runtime bounds
//! checks even when every slot has zero store size.

#[path = "support/array_program.rs"]
mod array_program;
#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use inkwell::context::Context;
use inkwell::memory_buffer::MemoryBuffer;
use inkwell::module::Module;
use inkwell::targets::TargetData;
use inkwell::types::BasicMetadataTypeEnum;
use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{MonomorphicLIRFunction, MonomorphicLIRProgram};

use array_program::monomorphic_array_program;

#[test]
fn positive_arrays_cross_construction_call_return_and_count_boundaries() {
    let program = monomorphic_array_program(
        "array-code-generation-contract.lace",
        "func make(first: Int32, last: Int32) -> Array<3, Int32> {\n\
             return [first, 7, last]\n\
         }\n\
         func relay(value: Array [3] Int32) -> Array<3, Int32> {\n\
             return value\n\
         }\n\
         func count(value: Array<3, Int32>) -> Int { return value.count }\n\
         func count_made(first: Int32, last: Int32) -> Int {\n\
             return make(first, last).count\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let context = Context::create();
    let module = parse_llvm_module(&context, &llvm_ir);
    let make = function_named(&program, "make");
    let relay = function_named(&program, "relay");
    let array_type = llvm_function(&module, make.linkage_name())
        .get_type()
        .get_return_type()
        .expect("a positive Array return is materialized")
        .into_array_type();
    let make_definition = llvm_function_definition(&llvm_ir, make.linkage_name());
    let count_definition =
        llvm_function_definition(&llvm_ir, function_named(&program, "count").linkage_name());
    let count_made_definition = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "count_made").linkage_name(),
    );

    assert_eq!(array_type.len(), 3);
    assert!(array_type.get_element_type().is_int_type());
    assert_eq!(
        llvm_function(&module, relay.linkage_name())
            .get_type()
            .get_param_types(),
        [BasicMetadataTypeEnum::from(array_type)],
        "one Array carrier should cross the call boundary",
    );
    for ordinal in 0..3 {
        assert!(
            make_definition
                .lines()
                .any(|line| line.contains("insertvalue") && line.ends_with(&format!(", {ordinal}"))),
            "construction should insert logical element {ordinal} at the same physical ordinal:\n\
             {make_definition}",
        );
    }
    assert!(
        count_definition
            .lines()
            .any(|line| line.contains("ret i") && line.ends_with(" 3")),
        "Array.count should become the target-Int constant from its descriptor:\n\
         {count_definition}",
    );
    assert_eq!(
        count_made_definition
            .lines()
            .filter(|line| line.contains(" call "))
            .count(),
        1,
        "a value base should be evaluated exactly once before structural count:\n\
         {count_made_definition}",
    );
    assert!(!object.is_empty());
}

#[test]
fn zero_count_and_unit_element_arrays_retain_values_without_payload_storage() {
    let program = monomorphic_array_program(
        "zero-array-code-generation-contract.lace",
        "enum Never {}\n\
         func empty_int() -> Array<0, Int32> { return [] }\n\
         func empty_unit() -> Array<0, Unit> { return [] }\n\
         func empty_never() -> Array<0, Never> { return [] }\n\
         func units(first: Unit, second: Unit, third: Unit) -> Array<3, Unit> {\n\
             return [first, second, third]\n\
         }\n\
         func relay_empty(value: Array<0, Never>) -> Array<0, Never> { return value }\n\
         func relay_units(value: Array<3, Unit>) -> Array<3, Unit> { return value }\n\
         func unit_count(value: Array<3, Unit>) -> Int { return value.count }\n",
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
    let empty_int_type = return_type(&module, function_named(&program, "empty_int"));
    let empty_unit_type = return_type(&module, function_named(&program, "empty_unit"));
    let empty_never_type = return_type(&module, function_named(&program, "empty_never"));
    let units_type = return_type(&module, function_named(&program, "units")).into_array_type();
    let units_definition =
        llvm_function_definition(&llvm_ir, function_named(&program, "units").linkage_name());

    assert!(empty_int_type.is_struct_type());
    assert_eq!(
        empty_int_type, empty_unit_type,
        "distinct zero-count logical Arrays may share one empty physical carrier",
    );
    assert_eq!(empty_int_type, empty_never_type);
    assert_eq!(empty_int_type.into_struct_type().count_fields(), 0);
    assert_eq!(units_type.len(), 3);
    assert!(
        units_type.get_element_type().is_struct_type(),
        "each logical Unit slot should use a zero-sized stored placeholder",
    );
    assert_eq!(
        units_type
            .get_element_type()
            .into_struct_type()
            .count_fields(),
        0,
    );
    assert_eq!(
        target_data.get_store_size(&units_type),
        0,
        "three logical Unit slots require no target storage bytes",
    );
    assert!(
        !units_definition.contains("insertvalue"),
        "constructing an all-Unit Array should need no meaningful SSA insertion:\n\
         {units_definition}",
    );
    assert!(llvm_function_definition(
        &llvm_ir,
        function_named(&program, "unit_count").linkage_name(),
    )
    .lines()
    .any(|line| line.contains("ret i") && line.ends_with(" 3")),);
    assert!(!object.is_empty());
}

#[test]
fn mixed_tuple_and_array_nesting_uses_the_sealed_cross_kind_order() {
    let program = monomorphic_array_program(
        "nested-array-code-generation-contract.lace",
        "func rows(left: Int32, right: Int32) -> Array<2, Tuple<Int32, Unit>> {\n\
             return [(left, ()), (right, ())]\n\
         }\n\
         func wrap(values: Array<2, Int32>) -> Tuple<Unit, Array<2, Int32>> {\n\
             return ((), values)\n\
         }\n\
         func matrix() -> Array<2, Array<2, Int32>> {\n\
             return [[1, 2], [3, 4]]\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let context = Context::create();
    let module = parse_llvm_module(&context, &llvm_ir);

    let rows = return_type(&module, function_named(&program, "rows")).into_array_type();
    assert_eq!(rows.len(), 2);
    assert!(rows.get_element_type().is_struct_type());
    let wrap = return_type(&module, function_named(&program, "wrap")).into_struct_type();
    assert_eq!(wrap.count_fields(), 2);
    assert!(wrap.get_field_type_at_index(1).unwrap().is_array_type());
    let matrix = return_type(&module, function_named(&program, "matrix")).into_array_type();
    assert_eq!(matrix.len(), 2);
    assert_eq!(
        matrix.get_element_type().into_array_type().len(),
        2,
        "an Array child must be concrete before its parent layout is formed",
    );
    assert!(!object.is_empty());
}

#[test]
fn array_control_flow_joins_use_materialized_aggregate_phis() {
    let program = monomorphic_array_program(
        "array-phi-code-generation-contract.lace",
        "func choose(\n\
             condition: Bool,\n\
             first: Array<2, Int32>,\n\
             second: Array<2, Int32>) -> Array<2, Int32> {\n\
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
        choose.lines().any(|line| line.contains(" = phi [2 x i32]")),
        "an Array-valued join should use one materialized aggregate phi:\n{choose}",
    );
    assert!(!object.is_empty());
}

#[test]
fn count_results_use_target_int_phis() {
    let program = monomorphic_array_program(
        "array-count-phi-code-generation-contract.lace",
        "func choose_count(\n\
             condition: Bool,\n\
             first: Array<2, Int32>,\n\
             second: Array<3, Int32>) -> Int {\n\
             var result = first.count\n\
             if condition { result = second.count }\n\
             return result\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let choose = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "choose_count").linkage_name(),
    );

    assert!(
        choose.lines().any(|line| line.contains(" = phi i")),
        "structural count must participate in the ordinary target-Int phi path:\n{choose}",
    );
    assert!(!object.is_empty());
}

#[test]
fn known_and_runtime_indices_choose_direct_extraction_or_a_guarded_payload_access() {
    let program = monomorphic_array_program(
        "array-selection-code-generation-contract.lace",
        "func known(values: Array<3, Int32>) -> Int32 {\n\
             return values[1]\n\
         }\n\
         func dynamic(values: Array<3, Int32>, index: Int) -> Int32 {\n\
             return values[index]\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let known =
        llvm_function_definition(&llvm_ir, function_named(&program, "known").linkage_name());
    let dynamic =
        llvm_function_definition(&llvm_ir, function_named(&program, "dynamic").linkage_name());

    assert!(
        known
            .lines()
            .any(|line| line.contains("extractvalue [3 x i32]") && line.ends_with(", 1")),
        "a proven source index should become one exact aggregate extraction:\n{known}",
    );
    for runtime_operation in ["llvm.trap", "alloca ", "getelementptr", "load "] {
        assert!(
            !known.contains(runtime_operation),
            "a proven source index must not need `{runtime_operation}`:\n{known}",
        );
    }

    for guard_operation in [
        "icmp slt",
        "icmp sge",
        " or i1 ",
        "@llvm.trap()",
        "unreachable",
    ] {
        assert!(
            dynamic.contains(guard_operation),
            "a runtime index must include `{guard_operation}` before payload access:\n{dynamic}",
        );
    }
    for payload_operation in [
        "alloca [3 x i32]",
        "store [3 x i32]",
        "getelementptr inbounds [3 x i32]",
        "load i32",
    ] {
        assert!(
            dynamic.contains(payload_operation),
            "a valid runtime index must use `{payload_operation}` to select the payload:\n\
             {dynamic}",
        );
    }
    assert_text_order(
        dynamic,
        ".continue:",
        "store [3 x i32]",
        "the Array carrier may be spilled only in the proven-valid continuation",
    );
    assert!(!object.is_empty());
}

#[test]
fn unit_selection_preserves_runtime_bounds_without_manufacturing_payload_access() {
    let program = monomorphic_array_program(
        "unit-array-selection-code-generation-contract.lace",
        "func known(values: Array<3, Unit>) -> Unit {\n\
             return values[1]\n\
         }\n\
         func dynamic(values: Array<3, Unit>, index: Int) -> Unit {\n\
             return values[index]\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let known =
        llvm_function_definition(&llvm_ir, function_named(&program, "known").linkage_name());
    let dynamic =
        llvm_function_definition(&llvm_ir, function_named(&program, "dynamic").linkage_name());

    for unnecessary_operation in [
        "extractvalue",
        "alloca ",
        "store ",
        "getelementptr",
        "load ",
    ] {
        assert!(
            !known.contains(unnecessary_operation),
            "a proven Unit selection has no payload operation `{unnecessary_operation}`:\n{known}",
        );
        assert!(
            !dynamic.contains(unnecessary_operation),
            "a runtime Unit selection has no payload operation `{unnecessary_operation}`:\n\
             {dynamic}",
        );
    }
    assert!(
        !known.contains("@llvm.trap()"),
        "a proven Unit selection needs no runtime guard:\n{known}",
    );
    for guard_operation in [
        "icmp slt",
        "icmp sge",
        " or i1 ",
        "@llvm.trap()",
        "unreachable",
    ] {
        assert!(
            dynamic.contains(guard_operation),
            "Unit erasure must retain the runtime guard operation `{guard_operation}`:\n{dynamic}",
        );
    }
    assert!(!object.is_empty());
}

#[test]
fn runtime_selection_consumes_current_call_phi_and_nested_array_values() {
    let program = monomorphic_array_program(
        "array-selection-ssa-code-generation-contract.lace",
        "func make(first: Int32, second: Int32) -> Array<2, Int32> {\n\
             return [first, second]\n\
         }\n\
         func from_call(first: Int32, second: Int32, index: Int) -> Int32 {\n\
             return make(first, second)[index]\n\
         }\n\
         func current(\n\
             original: Array<2, Int32>,\n\
             replacement: Array<2, Int32>,\n\
             index: Int) -> Int32 {\n\
             var values = original\n\
             values = replacement\n\
             return values[index]\n\
         }\n\
         func from_phi(\n\
             condition: Bool,\n\
             first: Array<2, Int32>,\n\
             second: Array<2, Int32>,\n\
             index: Int) -> Int32 {\n\
             var values = first\n\
             if condition { values = second }\n\
             return values[index]\n\
         }\n\
         func nested(\n\
             values: Array<2, Array<2, Int32>>,\n\
             row: Int,\n\
             column: Int) -> Int32 {\n\
             return values[row][column]\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let from_call = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "from_call").linkage_name(),
    );
    let current =
        llvm_function_definition(&llvm_ir, function_named(&program, "current").linkage_name());
    let from_phi = llvm_function_definition(
        &llvm_ir,
        function_named(&program, "from_phi").linkage_name(),
    );
    let nested =
        llvm_function_definition(&llvm_ir, function_named(&program, "nested").linkage_name());

    assert!(
        from_call.contains("call [2 x i32]") && from_call.contains("store [2 x i32]"),
        "selection should consume the aggregate returned by a call:\n{from_call}",
    );
    assert!(
        current
            .lines()
            .any(|line| line.contains("store [2 x i32] %replacement")),
        "selection after assignment must consume the current SSA value, not its initializer:\n\
         {current}",
    );
    assert!(
        from_phi.contains(" = phi [2 x i32]") && from_phi.contains("store [2 x i32]"),
        "a selected Array may arrive through an ordinary aggregate phi:\n{from_phi}",
    );
    assert_eq!(
        nested.matches("@llvm.trap()").count(),
        2,
        "both dimensions of a nested dynamic selection require their own guard:\n{nested}",
    );
    assert_eq!(
        nested.matches("getelementptr inbounds").count(),
        2,
        "both dimensions should be addressed only after their corresponding guards:\n{nested}",
    );
    assert!(
        nested.contains("load [2 x i32]"),
        "the first selection should produce the inner Array carrier:\n{nested}",
    );
    assert!(!object.is_empty());
}

#[test]
fn runtime_selection_inside_a_loop_uses_entry_allocations_and_a_physical_backedge() {
    let program = monomorphic_array_program(
        "loop-array-selection-code-generation-contract.lace",
        "func repeat(\n\
             values: Array<2, Int32>,\n\
             index: Int,\n\
             running: Bool) -> Int32 {\n\
             var selected = values[index]\n\
             while running { selected = values[index] }\n\
             return selected\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);
    let repeat =
        llvm_function_definition(&llvm_ir, function_named(&program, "repeat").linkage_name());
    let header_offset = repeat
        .find("while.0.header:")
        .unwrap_or_else(|| panic!("the source loop should retain its LLVM header:\n{repeat}"));
    let allocation_offsets = repeat
        .match_indices("alloca [2 x i32]")
        .map(|(offset, _)| offset)
        .collect::<Vec<_>>();

    assert_eq!(
        allocation_offsets.len(),
        2,
        "each dynamic selection should own one reusable scratch slot:\n{repeat}",
    );
    assert!(
        allocation_offsets
            .iter()
            .all(|offset| *offset < header_offset),
        "all dynamic-selection scratch slots must be allocated before the loop header:\n{repeat}",
    );
    assert!(
        has_guard_continuation_branch_to(repeat, "while.0.header"),
        "the checked continuation in the loop body must own the physical backedge:\n{repeat}",
    );
    assert!(!object.is_empty());
}

#[test]
fn arrays_nest_inside_nominal_products_and_sums() {
    let program = monomorphic_array_program(
        "nominal-array-code-generation-contract.lace",
        "enum Never {}\n\
         struct Box { let values: Array<2, Int32> }\n\
         struct EmptyBox { let values: Array<0, Never> }\n\
         enum Choice { case Values(Array<2, Int32>) }\n\
         func box(values: Array<2, Int32>) -> Box { return Box(values: values) }\n\
         func empty_box() -> EmptyBox { return EmptyBox(values: []) }\n\
         func choice(values: Array<2, Int32>) -> Choice {\n\
             return Choice.Values(values)\n\
         }\n",
    );
    let llvm_ir = generate_llvm_ir(&program);
    let object = generate_object(&program);

    assert!(
        llvm_function_definition(&llvm_ir, function_named(&program, "box").linkage_name())
            .contains("insertvalue"),
        "a nominal field should store one already-materialized Array value",
    );
    assert!(
        llvm_function_definition(&llvm_ir, function_named(&program, "choice").linkage_name(),)
            .contains("insertvalue"),
        "an enum payload product should store one already-materialized Array value",
    );
    assert!(!object.is_empty());
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("runtime-ready Arrays should lower to textual LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("a textual LLVM request returned object code")
    };
    llvm_ir
}

fn generate_object(program: &MonomorphicLIRProgram) -> Vec<u8> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)
        .expect("runtime-ready Arrays should lower to host object code");
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("an object-code request returned textual LLVM IR")
    };
    object
}

fn parse_llvm_module<'ctx>(context: &'ctx Context, llvm_ir: &str) -> Module<'ctx> {
    let mut terminated_ir = llvm_ir.as_bytes().to_vec();
    terminated_ir.push(0);
    let buffer =
        MemoryBuffer::create_from_memory_range_copy(&terminated_ir, "array-code-generation.ll");
    context
        .create_module_from_ir(buffer)
        .unwrap_or_else(|error| panic!("generated Array LLVM IR should parse: {error}"))
}

fn llvm_function<'ctx>(
    module: &Module<'ctx>,
    linkage_name: &str,
) -> inkwell::values::FunctionValue<'ctx> {
    module
        .get_function(linkage_name)
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`"))
}

fn return_type<'ctx>(
    module: &Module<'ctx>,
    function: &MonomorphicLIRFunction,
) -> inkwell::types::BasicTypeEnum<'ctx> {
    llvm_function(module, function.linkage_name())
        .get_type()
        .get_return_type()
        .unwrap_or_else(|| {
            panic!(
                "`{}` should have a materialized return",
                function.display_name()
            )
        })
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

fn assert_text_order(text: &str, first: &str, second: &str, contract: &str) {
    let first_offset = text
        .find(first)
        .unwrap_or_else(|| panic!("missing `{first}` while checking {contract}:\n{text}"));
    let second_offset = text
        .find(second)
        .unwrap_or_else(|| panic!("missing `{second}` while checking {contract}:\n{text}"));
    assert!(
        first_offset < second_offset,
        "{contract}; expected `{first}` before `{second}`:\n{text}",
    );
}

fn has_guard_continuation_branch_to(definition: &str, destination: &str) -> bool {
    let expected_branch = format!("br label %{destination}");
    let mut is_guard_continuation = false;

    for line in definition.lines() {
        let block_label = line
            .split_once(';')
            .map_or(line, |(label, _)| label)
            .trim_end();
        if !line.starts_with(char::is_whitespace) && block_label.ends_with(':') {
            is_guard_continuation = block_label.ends_with(".continue:");
            continue;
        }
        if is_guard_continuation && line.trim() == expected_branch {
            return true;
        }
    }
    false
}
