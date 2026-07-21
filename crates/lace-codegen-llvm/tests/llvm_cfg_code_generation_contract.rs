// # LLVM Control-Flow Code Generation Contracts
//
// A sealed monomorphic LIR program has already proved its block ownership,
// reachability, edge types, and dominance. LLVM code generation must preserve
// those facts without rediscovering source semantics and without confusing a
// block's vector position or display name with its stable identity.
//
// These black-box tests consume immutable fixtures from `lace-ir`'s explicit
// test-support feature for graphs whose hidden kernel calls ordinary Lace
// source cannot name, and for deliberately reordered block presentations. The
// fixtures still cross the production specialization and sealing boundaries.
// They let this crate specify the observable LLVM graph independently of the
// backend implementation, while keeping builders and mutation outside the
// backend's reach.
//
// The contracts exercise four distinct translation pressures:
//
// - a dominance-compatible traversal must make ordinary definitions available
//   even when their uses appear first in the LIR presentation;
// - block parameters become LLVM phi nodes whose incoming values are attached
//   by exact predecessor edges; and
// - Unit block parameters remain semantic LIR values but erase together with
//   their incoming arguments at the LLVM boundary; and
// - a checked operation that splits one logical block must expose its generated
//   continuation as the physical predecessor of any outgoing phi edge.

use std::collections::BTreeMap;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationError, TargetArtifact,
    TargetArtifactFormat,
};
use lace_ir::cfg_test_support::{
    body_defined_backedge_in_reversed_presentation, checked_add_int32_on_reversed_loop_backedge,
    forward_dominated_use_in_reversed_presentation, generic_diamond_in_allocation_order,
    generic_diamond_in_reversed_presentation,
};
use lace_ir::{MonomorphicLIRFunction, MonomorphicLIRProgram, MonomorphicLIRType};
use lace_target::Target;

#[test]
fn reversed_forward_graph_emits_a_dominating_definition_before_its_successor_use() {
    let program = forward_dominated_use_in_reversed_presentation();
    let function = only_function_named_with_result(
        &program,
        "forward_dominated_use",
        MonomorphicLIRType::Int32,
    );
    assert_eq!(
        function.blocks()[0].display_name(),
        Some("successor"),
        "the fixture must keep the use block first in presentation order"
    );

    let llvm_ir = generate_llvm_ir(&program).expect("the reversed forward graph should generate");
    let body = llvm_function_definition(&llvm_ir, function);
    let entry_position = body
        .find("entry:")
        .expect("the LLVM function should contain the exact entry block");
    let successor_position = body
        .find("successor:")
        .expect("the LLVM function should contain the exact successor block");

    assert!(entry_position < successor_position, "{body}");
    assert!(body.contains("br label %successor"), "{body}");
    assert!(body.contains("ret i32 37"), "{body}");
}

#[test]
fn stable_block_identity_makes_diamond_output_independent_of_presentation() {
    let allocation_order = generic_diamond_in_allocation_order();
    let reversed = generic_diamond_in_reversed_presentation();
    let allocation_select =
        only_function_named_with_result(&allocation_order, "select", MonomorphicLIRType::Int32);
    let reversed_select =
        only_function_named_with_result(&reversed, "select", MonomorphicLIRType::Int32);

    assert_eq!(
        block_indices_by_display_name(allocation_select),
        block_indices_by_display_name(reversed_select),
        "reordering presentation must preserve each source-stable block index"
    );
    assert_eq!(allocation_select.blocks()[0].display_name(), Some("entry"));
    assert_eq!(reversed_select.blocks()[0].display_name(), Some("join"));

    let allocation_llvm =
        generate_llvm_ir(&allocation_order).expect("the allocation-order diamond should generate");
    let reversed_llvm = generate_llvm_ir(&reversed).expect("the reversed diamond should generate");
    assert_eq!(allocation_llvm, reversed_llvm);
}

#[test]
fn bool_diamond_lowers_its_condition_and_merge_to_i1() {
    let program = generic_diamond_in_reversed_presentation();
    let select = only_function_named_with_result(&program, "select", MonomorphicLIRType::Bool);
    let llvm_ir = generate_llvm_ir(&program).expect("the Bool diamond should generate");
    let body = llvm_function_definition(&llvm_ir, select);

    assert!(body.contains("br i1 %condition"), "{body}");
    assert!(
        body.lines().any(|line| {
            line.contains(" = phi i1 ")
                && line.contains("%when_true")
                && line.contains("%when_false")
        }),
        "the Bool join should be one i1 phi with both exact predecessors:\n{body}"
    );
}

#[test]
fn int32_generic_specialization_lowers_its_join_to_a_phi() {
    let program = generic_diamond_in_reversed_presentation();
    let select = only_function_named_with_result(&program, "select", MonomorphicLIRType::Int32);
    let llvm_ir = generate_llvm_ir(&program).expect("the Int32 diamond should generate");
    let body = llvm_function_definition(&llvm_ir, select);

    assert!(
        body.lines().any(|line| {
            line.contains(" = phi i32 ")
                && line.contains("%left")
                && line.contains("%right")
                && line.contains("%when_true")
                && line.contains("%when_false")
        }),
        "the specialized generic join should retain both typed incoming values:\n{body}"
    );
}

#[test]
fn unit_diamond_erases_its_join_parameter_and_edge_arguments() {
    let program = generic_diamond_in_reversed_presentation();
    let select = only_function_named_with_result(&program, "select", MonomorphicLIRType::Unit);
    let llvm_ir = generate_llvm_ir(&program).expect("the Unit diamond should generate");
    let body = llvm_function_definition(&llvm_ir, select);

    assert!(body.starts_with("define void "), "{body}");
    assert!(body.contains("br i1 %condition"), "{body}");
    assert!(body.contains("ret void"), "{body}");
    assert!(
        !body.contains(" phi "),
        "the erased Unit join must not materialize an LLVM phi:\n{body}"
    );
}

#[test]
fn body_defined_backedge_patches_a_loop_phi_and_emits_verified_object_code() {
    let program = body_defined_backedge_in_reversed_presentation();
    let function =
        only_function_named_with_result(&program, "loop_shape", MonomorphicLIRType::Int32);
    let llvm_ir = generate_llvm_ir(&program).expect("the reversed backedge should generate");
    let body = llvm_function_definition(&llvm_ir, function);
    let phi = body
        .lines()
        .find(|line| line.contains(" = phi i32 "))
        .unwrap_or_else(|| panic!("the loop header should materialize its carried value:\n{body}"));

    assert!(phi.contains("%initial"), "{phi}");
    assert!(phi.contains("%entry"), "{phi}");
    assert!(phi.contains("1, %body"), "{phi}");
    let object = generate_object(&program).expect("the CFG should pass verification and emit");
    assert!(!object.is_empty());
}

#[test]
fn checked_add_continuation_is_the_physical_loop_backedge_predecessor() {
    let program = checked_add_int32_on_reversed_loop_backedge();
    let function =
        only_function_named_with_result(&program, "checked_add_loop", MonomorphicLIRType::Int32);
    let llvm_ir = generate_llvm_ir(&program).expect("the checked loop backedge should generate");
    let body = llvm_function_definition(&llvm_ir, function);
    let phi = body
        .lines()
        .find(|line| line.contains(" = phi i32 ") && line.contains("%initial"))
        .unwrap_or_else(|| panic!("the loop header should materialize its carried value:\n{body}"));

    assert!(phi.contains("%initial") && phi.contains("%entry"), "{phi}");
    let backedge = phi
        .split("], [ ")
        .nth(1)
        .and_then(|incoming| incoming.strip_suffix(" ]"))
        .unwrap_or_else(|| panic!("the header phi should have a second incoming pair: {phi}"));
    let (value, predecessor) = backedge
        .split_once(", ")
        .unwrap_or_else(|| panic!("the backedge should contain value and predecessor: {phi}"));
    let checked_prefix = value
        .strip_suffix(".value")
        .unwrap_or_else(|| panic!("the checked backedge should carry its value result: {phi}"));
    assert!(
        checked_prefix.starts_with("%lace.checked.")
            && predecessor == format!("{checked_prefix}.continue"),
        "the checked result must arrive from its generated continuation:\n{phi}\n\n{body}"
    );
    assert!(
        !phi.contains("%body"),
        "the logical LIR body is not the physical backedge predecessor:\n{phi}"
    );
    let continuation_label = format!("{}:", predecessor.trim_start_matches('%'));
    let mut continuation = body
        .lines()
        .skip_while(|line| !line.trim_start().starts_with(continuation_label.as_str()));
    assert!(
        continuation.next().is_some(),
        "missing `{continuation_label}`:\n{body}"
    );
    assert_eq!(
        continuation.next().map(str::trim),
        Some("br label %header"),
        "the checked continuation itself must own the logical backedge"
    );
    let object = generate_object(&program).expect("the checked loop should verify and emit");
    assert!(!object.is_empty());
}

/// Returns each diagnostic display name's source-stable block index.
fn block_indices_by_display_name(function: &MonomorphicLIRFunction) -> BTreeMap<&str, usize> {
    function
        .blocks()
        .iter()
        .map(|block| {
            (
                block
                    .display_name()
                    .expect("every diamond fixture block has diagnostic metadata"),
                block.id().index(),
            )
        })
        .collect()
}

/// Finds the one concrete specialization identified by source name and result type.
fn only_function_named_with_result<'program>(
    program: &'program MonomorphicLIRProgram,
    display_name: &str,
    result_type: MonomorphicLIRType,
) -> &'program MonomorphicLIRFunction {
    let matching = program
        .functions()
        .iter()
        .filter(|function| {
            function.display_name() == display_name && function.return_type() == result_type
        })
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!(
            "expected one `{display_name}` returning {result_type:?}, found {}",
            matching.len()
        )
    };
    function
}

/// Extracts one complete definition by its exact monomorphic linkage symbol.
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
