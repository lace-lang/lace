//! Public contracts for target-owned integers at the monomorphic LIR seal.
//!
//! Target facilities give semantic checking logical C and POSIX types plus an
//! exact target description. Specialization may close those types, but it must
//! not turn equal-width carriers into the same language type or infer their ABI
//! from Rust. The sealed graph therefore retains three distinct logical target
//! integer types and the selected target evidence that will guide later
//! physical lowering.
//!
//! The contracts below deliberately exercise values through generic calls,
//! mutable-local CFG joins, aggregate fields, and wide constants. Those paths
//! collectively catch a partial implementation that updates only function
//! signatures or only the final type enum.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;
#[path = "support/target_program.rs"]
mod target_program;

use std::collections::HashSet;

use lace_ir::{
    dump_monomorphic_lir, dump_type_specialized_lir, lower_checked_program, monomorphize_lir,
    plan_monomorphic_specializations, MonomorphicLIRBlock, MonomorphicLIRBranchDestination,
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRInstruction,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRStoredFieldMutability,
    MonomorphicLIRStructDefinition, MonomorphicLIRTargetIntegerType, MonomorphicLIRTerminatorKind,
    MonomorphicLIRType,
};
use lace_target::{resolve_target, Target};
use target_program::{check_target_program, TargetModules};

const SPECIALIZATION_SOURCE: &str = "import C\n\
     import POSIX\n\
     alias Count = C.Size\n\
     func merge<T>(condition: Bool, old: T, replacement: T) -> T {\n\
         var current = old\n\
         if condition { current = replacement }\n\
         return current\n\
     }\n\
     func merge_c_int(condition: Bool, old: C.Int, replacement: C.Int) -> C.Int {\n\
         return merge<C.Int>(condition, old, replacement)\n\
     }\n\
     func merge_c_size(condition: Bool, old: C.Size, replacement: C.Size) -> C.Size {\n\
         return merge<C.Size>(condition, old, replacement)\n\
     }\n\
     func merge_count_alias(condition: Bool, old: Count, replacement: Count) -> Count {\n\
         return merge<Count>(condition, old, replacement)\n\
     }\n\
     func merge_posix_ssize(\n\
         condition: Bool,\n\
         old: POSIX.SSize,\n\
         replacement: POSIX.SSize\n\
     ) -> POSIX.SSize {\n\
         return merge<POSIX.SSize>(condition, old, replacement)\n\
     }\n";

const AGGREGATE_SOURCE: &str = "import C\n\
     import POSIX\n\
     struct ScalarBundle {\n\
         var signed_value: C.Int\n\
         let count: C.Size\n\
         var offset: POSIX.SSize\n\
         let marker: Unit\n\
     }\n\
     func make() -> ScalarBundle {\n\
         return ScalarBundle(\n\
             signed_value: 2_147_483_647,\n\
             count: 18_446_744_073_709_551_615,\n\
             offset: 9_223_372_036_854_775_807,\n\
             marker: ())\n\
     }\n\
     func replace(input: ScalarBundle, replacement: C.Int) -> C.Int {\n\
         var current = input\n\
         current.signed_value = replacement\n\
         return current.signed_value\n\
     }\n";

// A mutable generic local becomes an SSA join rather than an address-backed
// slot. Closing three target-owned substitutions must update every definition
// and edge in that graph, while keeping the logically distinct keys and their
// linkage names apart.
//
#[test]
fn target_integers_close_through_functions_cfg_locals_calls_and_specializations() {
    let first_generic = lower(SPECIALIZATION_SOURCE);
    let expected_target = resolve_target(Target::Host);
    assert_eq!(first_generic.target_description(), expected_target);

    let first_plan = plan_monomorphic_specializations(&first_generic)
        .expect("target integer substitutions should form a finite specialization graph");
    assert_eq!(first_plan.target_description(), expected_target);
    let first_specialized_dump = dump_type_specialized_lir(&first_generic, &first_plan);
    let first = monomorphize_lir(&first_generic)
        .expect("all three target integer types should enter monomorphic LIR");
    assert_eq!(first.target_description(), expected_target);

    let second_generic = lower(SPECIALIZATION_SOURCE);
    let second_plan = plan_monomorphic_specializations(&second_generic)
        .expect("an independent target integer graph should plan");
    let second_specialized_dump = dump_type_specialized_lir(&second_generic, &second_plan);
    let second =
        monomorphize_lir(&second_generic).expect("an independent target integer graph should seal");

    assert_eq!(
        first_plan.target_description(),
        second_plan.target_description()
    );
    assert_eq!(first.target_description(), second.target_description());
    assert_eq!(first_specialized_dump, second_specialized_dump);
    assert_eq!(dump_monomorphic_lir(&first), dump_monomorphic_lir(&second));

    let cases = [
        (
            "merge_c_int",
            MonomorphicLIRTargetIntegerType::CInt,
            "C.Int",
        ),
        (
            "merge_c_size",
            MonomorphicLIRTargetIntegerType::CSize,
            "C.Size",
        ),
        (
            "merge_posix_ssize",
            MonomorphicLIRTargetIntegerType::POSIXSSize,
            "POSIX.SSize",
        ),
    ];
    let logical_types = cases
        .iter()
        .map(|(_, target_integer, _)| MonomorphicLIRType::TargetInteger(*target_integer))
        .collect::<Vec<_>>();
    assert_eq!(logical_types.iter().collect::<HashSet<_>>().len(), 3);
    assert!(logical_types
        .iter()
        .all(|type_| *type_ != MonomorphicLIRType::Int32));

    let merge_instances = functions_named(&first, "merge");
    assert_eq!(merge_instances.len(), cases.len());
    for ((wrapper_name, _, qualified_name), expected_type) in cases.into_iter().zip(logical_types) {
        let merge = only_function_named_with_return_type(&first, "merge", expected_type);
        assert_merge_cfg(merge, expected_type);

        let wrapper = only_function_named(&first, wrapper_name);
        assert_eq!(wrapper.return_type(), expected_type);
        let [condition, old, replacement] = wrapper.parameters() else {
            panic!("`{wrapper_name}` should retain three ordered parameters");
        };
        assert_eq!(condition.type_(), MonomorphicLIRType::Bool);
        assert_eq!(old.type_(), expected_type);
        assert_eq!(replacement.type_(), expected_type);
        let [call] = only_block(wrapper).instructions() else {
            panic!("`{wrapper_name}` should contain one call to its merge instance");
        };
        let MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::Function(target),
            arguments,
            ..
        } = call.kind()
        else {
            panic!("`{wrapper_name}` should call an exact monomorphic function");
        };
        assert_eq!(*target, merge.id());
        assert_eq!(
            arguments,
            &[condition.value(), old.value(), replacement.value()]
        );
        assert_eq!(call.result_type(), expected_type);

        assert!(first_specialized_dump.contains(qualified_name));
        assert!(dump_monomorphic_lir(&first).contains(qualified_name));
    }

    let c_size_merge = only_function_named_with_return_type(
        &first,
        "merge",
        target_integer(MonomorphicLIRTargetIntegerType::CSize),
    );
    let alias_wrapper = only_function_named(&first, "merge_count_alias");
    assert_eq!(
        alias_wrapper.return_type(),
        target_integer(MonomorphicLIRTargetIntegerType::CSize),
    );
    let [alias_call] = only_block(alias_wrapper).instructions() else {
        panic!("the alias wrapper should contain one canonical C.Size call");
    };
    assert!(matches!(
        alias_call.kind(),
        MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::Function(target),
            ..
        } if *target == c_size_merge.id()
    ));

    let first_linkages = merge_instances
        .iter()
        .map(|function| function.linkage_name())
        .collect::<HashSet<_>>();
    assert_eq!(first_linkages.len(), 3);
    assert_eq!(
        stable_merge_linkages(&first),
        stable_merge_linkages(&second),
        "specialization linkage must encode logical target identity, not owner IDs or ABI width",
    );
    assert!(
        !first_specialized_dump.contains("Int32")
            && !dump_monomorphic_lir(&first).contains("Int32"),
        "target integer runtime positions must not narrow through Lace Int32",
    );
}

// Target-derived literal bounds have already been checked before LIR. The
// monomorphic instruction retains the mathematical value as `i128`; its result
// type, not the Rust payload type, identifies which selected-target layout a
// later backend must use. The unsigned C.Size maximum makes narrowing visible.
//
#[test]
fn target_integer_constants_and_fields_seal_without_losing_logical_types() {
    let first = monomorphize(AGGREGATE_SOURCE);
    let second = monomorphize(AGGREGATE_SOURCE);
    let bundle = struct_named(&first, "ScalarBundle");
    let [signed_value, count, offset, marker] = bundle.fields() else {
        panic!("ScalarBundle should retain all four ordered logical fields");
    };
    assert_eq!(
        signed_value.type_(),
        target_integer(MonomorphicLIRTargetIntegerType::CInt)
    );
    assert_eq!(
        signed_value.mutability(),
        MonomorphicLIRStoredFieldMutability::Mutable
    );
    assert_eq!(
        count.type_(),
        target_integer(MonomorphicLIRTargetIntegerType::CSize)
    );
    assert_eq!(
        count.mutability(),
        MonomorphicLIRStoredFieldMutability::Immutable
    );
    assert_eq!(
        offset.type_(),
        target_integer(MonomorphicLIRTargetIntegerType::POSIXSSize)
    );
    assert_eq!(
        offset.mutability(),
        MonomorphicLIRStoredFieldMutability::Mutable
    );
    assert_eq!(marker.type_(), MonomorphicLIRType::Unit);
    assert_eq!(
        marker.mutability(),
        MonomorphicLIRStoredFieldMutability::Immutable
    );

    let make = only_function_named(&first, "make");
    let [c_int, c_size, posix_ssize, unit, construction] = only_block(make).instructions() else {
        panic!("make should materialize four fields before constructing ScalarBundle");
    };
    assert_integer_constant(
        c_int,
        2_147_483_647,
        target_integer(MonomorphicLIRTargetIntegerType::CInt),
    );
    assert_integer_constant(
        c_size,
        18_446_744_073_709_551_615_i128,
        target_integer(MonomorphicLIRTargetIntegerType::CSize),
    );
    assert_integer_constant(
        posix_ssize,
        9_223_372_036_854_775_807_i128,
        target_integer(MonomorphicLIRTargetIntegerType::POSIXSSize),
    );
    assert!(matches!(
        unit.kind(),
        MonomorphicLIRInstructionKind::UnitConstant
    ));
    assert_eq!(unit.result_type(), MonomorphicLIRType::Unit);
    let MonomorphicLIRInstructionKind::ConstructStruct {
        constructor,
        initializers,
    } = construction.kind()
    else {
        panic!("make should end by constructing ScalarBundle");
    };
    assert_eq!(*constructor, bundle.constructor());
    assert_eq!(
        initializers
            .iter()
            .map(|initializer| (initializer.field(), initializer.value()))
            .collect::<Vec<_>>(),
        vec![
            (signed_value.id(), c_int.result()),
            (count.id(), c_size.result()),
            (offset.id(), posix_ssize.result()),
            (marker.id(), unit.result()),
        ],
    );

    let replace = only_function_named(&first, "replace");
    assert_eq!(
        replace.return_type(),
        target_integer(MonomorphicLIRTargetIntegerType::CInt)
    );
    let [input, replacement] = replace.parameters() else {
        panic!("replace should retain its aggregate and C.Int parameters");
    };
    assert_eq!(input.type_(), bundle.type_());
    assert_eq!(replacement.type_(), signed_value.type_());
    let [update, projection] = only_block(replace).instructions() else {
        panic!("replace should retain one field update followed by one projection");
    };
    let MonomorphicLIRInstructionKind::UpdateField { base, field, value } = update.kind() else {
        panic!("the mutable local assignment should update one exact field");
    };
    assert_eq!(*base, input.value());
    assert_eq!(*field, signed_value.id());
    assert_eq!(*value, replacement.value());
    assert_eq!(update.result_type(), bundle.type_());
    let MonomorphicLIRInstructionKind::ProjectField { base, field } = projection.kind() else {
        panic!("the returned field expression should remain an exact projection");
    };
    assert_eq!(*base, update.result());
    assert_eq!(*field, signed_value.id());
    assert_eq!(projection.result_type(), signed_value.type_());

    let first_dump = dump_monomorphic_lir(&first);
    assert_eq!(first_dump, dump_monomorphic_lir(&second));
    for fragment in [
        "var signed_value: C.Int",
        "let count: C.Size",
        "var offset: POSIX.SSize",
        "let marker: Unit",
        "integer 18446744073709551615 : C.Size",
        "integer 9223372036854775807 : POSIX.SSize",
    ] {
        assert!(
            first_dump.contains(fragment),
            "missing `{fragment}` from:\n{first_dump}"
        );
    }
}

fn assert_merge_cfg(function: &MonomorphicLIRFunction, value_type: MonomorphicLIRType) {
    let [condition, old, replacement] = function.parameters() else {
        panic!("one merge specialization should retain its three runtime parameters");
    };
    assert_eq!(condition.type_(), MonomorphicLIRType::Bool);
    assert_eq!(old.type_(), value_type);
    assert_eq!(replacement.type_(), value_type);
    assert_eq!(function.return_type(), value_type);

    let entry = function
        .find_block(function.entry_block_id())
        .expect("the merge entry block should resolve");
    let MonomorphicLIRTerminatorKind::ConditionalBranch {
        condition: actual_condition,
        true_destination,
        false_destination,
    } = entry.terminator().kind()
    else {
        panic!("merge should retain its source conditional");
    };
    assert_eq!(*actual_condition, condition.value());
    assert!(true_destination.incoming().is_empty());
    let join = function
        .find_block(false_destination.target())
        .expect("the false edge should target the mutable-local join");
    assert_destination(false_destination, join, &[old.value()]);

    let true_arm = function
        .find_block(true_destination.target())
        .expect("the written replacement arm should resolve");
    let MonomorphicLIRTerminatorKind::Branch(true_to_join) = true_arm.terminator().kind() else {
        panic!("the replacement arm should continue to the common join");
    };
    assert_destination(true_to_join, join, &[replacement.value()]);
    let [merged] = join.parameters() else {
        panic!("the mutable target integer should enter through one SSA join parameter");
    };
    assert_eq!(merged.type_(), value_type);
    let MonomorphicLIRTerminatorKind::Return(returned) = join.terminator().kind() else {
        panic!("the merge join should return its closed target integer");
    };
    assert_eq!(*returned, merged.value());
}

fn assert_destination(
    destination: &MonomorphicLIRBranchDestination,
    target: &MonomorphicLIRBlock,
    arguments: &[lace_ir::MonomorphicLIRValueID],
) {
    assert_eq!(destination.target(), target.id());
    assert_eq!(existing_edge_values(destination), arguments);
}

fn assert_integer_constant(
    instruction: &MonomorphicLIRInstruction,
    expected_value: i128,
    expected_type: MonomorphicLIRType,
) {
    assert!(matches!(
        instruction.kind(),
        MonomorphicLIRInstructionKind::IntegerConstant(value) if *value == expected_value
    ));
    assert_eq!(instruction.result_type(), expected_type);
}

const fn target_integer(target: MonomorphicLIRTargetIntegerType) -> MonomorphicLIRType {
    MonomorphicLIRType::TargetInteger(target)
}

fn stable_merge_linkages(program: &MonomorphicLIRProgram) -> Vec<(&'static str, String)> {
    let mut linkages = [
        ("C.Int", MonomorphicLIRTargetIntegerType::CInt),
        ("C.Size", MonomorphicLIRTargetIntegerType::CSize),
        ("POSIX.SSize", MonomorphicLIRTargetIntegerType::POSIXSSize),
    ]
    .into_iter()
    .map(|(name, target)| {
        (
            name,
            only_function_named_with_return_type(program, "merge", target_integer(target))
                .linkage_name()
                .to_owned(),
        )
    })
    .collect::<Vec<_>>();
    linkages.sort();
    linkages
}

fn functions_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> Vec<&'program MonomorphicLIRFunction> {
    program
        .functions()
        .iter()
        .filter(|function| function.display_name() == expected_name)
        .collect()
}

fn only_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = functions_named(program, expected_name);
    let [function] = matching.as_slice() else {
        panic!("expected one `{expected_name}` function, found {matching:#?}");
    };
    function
}

fn only_function_named_with_return_type<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
    expected_return_type: MonomorphicLIRType,
) -> &'program MonomorphicLIRFunction {
    let matching = functions_named(program, expected_name)
        .into_iter()
        .filter(|function| function.return_type() == expected_return_type)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!(
            "expected one `{expected_name}` returning {expected_return_type:?}, found {matching:#?}"
        );
    };
    function
}

fn existing_edge_values(
    destination: &lace_ir::MonomorphicLIRBranchDestination,
) -> Vec<lace_ir::MonomorphicLIRValueID> {
    destination
        .incoming()
        .iter()
        .map(|incoming| {
            let lace_ir::MonomorphicLIRIncomingOperand::Value(value) = incoming else {
                panic!("an ordinary scalar edge carries only predecessor values")
            };
            *value
        })
        .collect()
}

fn only_block(function: &MonomorphicLIRFunction) -> &MonomorphicLIRBlock {
    let [block] = function.blocks() else {
        panic!("the source function should seal with one straight-line block");
    };
    assert_eq!(block.id(), function.entry_block_id());
    block
}

fn struct_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program MonomorphicLIRStructDefinition {
    program
        .struct_definitions()
        .iter()
        .find(|definition| definition.display_name() == expected_name)
        .unwrap_or_else(|| panic!("expected one reachable struct named `{expected_name}`"))
}

fn monomorphize(source: &str) -> MonomorphicLIRProgram {
    let generic = lower(source);
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "target scalar runtime values should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn lower(source: &str) -> lace_ir::GenericLIRProgram {
    let checked = check_target_program(source, TargetModules::CAndPOSIX);
    lower_checked_program(&checked).expect("target scalar source should lower to generic LIR")
}
