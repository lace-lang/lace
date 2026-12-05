// # LLVM Code Generation Contract Tests
//
// These tests exercise the public backend boundary with sealed monomorphic LIR.
// Each source fixture passes through checking, generic LIR, and explicit
// monomorphization before LLVM can observe it. These tests therefore state the
// backend's contract in Lace terms while acknowledging a narrower LLVM value
// model: Bool, Int32, and closed nominal structs stay first-class, while direct
// Unit-producing and Unit-consuming positions are erased consistently. Every
// sealed program in the current runtime vocabulary must materialize in either
// artifact format.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use std::collections::HashSet;

use lace_codegen_llvm::{
    generate_target_artifact_with_llvm, LLVMCodeGenerationError, TargetArtifact,
    TargetArtifactFormat,
};
use lace_ir::{
    MonomorphicLIRCallable, MonomorphicLIRFunction, MonomorphicLIRInstructionKind,
    MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram,
};

#[test]
fn nominal_structs_generate_identified_aggregate_values() {
    let program = monomorphic_program(
        "struct Point { let x: Int32 }\n\
         func make() -> Point { return Point(x: 1) }\n",
    );

    let llvm_ir = generate_llvm_ir(&program).expect("closed nominal aggregates should generate");
    let object = generate_object(&program).expect("closed nominal aggregates should form objects");

    assert!(llvm_ir.contains("%lace.struct.0 = type { i32 }"));
    assert!(llvm_ir.contains("ret %lace.struct.0 { i32 1 }"));
    assert!(!object.is_empty());
}

#[test]
fn generates_textual_llvm_ir_and_host_object_for_a_linkable_main() {
    let program = monomorphic_program("func main() -> Int32 { return 0 }\n");
    let llvm_ir = generate_llvm_ir(&program).expect("main should generate textual LLVM IR");
    let object = generate_object(&program).expect("main should generate a host object");

    assert!(llvm_ir.contains("define i32 @main()"));
    assert!(llvm_ir.contains("ret i32 0"));
    assert!(!object.is_empty());
}

#[test]
fn returned_parameters_are_seeded_for_textual_and_object_emission() {
    let program = monomorphic_program("func forward(value: Int32) -> Int32 { return value }\n");
    let forward = only_function_named(&program, "forward");
    let llvm_ir = generate_llvm_ir(&program).expect("a returned parameter should generate");
    let object = generate_object(&program).expect("a returned parameter should form an object");

    assert!(llvm_ir.contains(&format!(
        "define i32 @{}(i32 %value)",
        forward.linkage_name()
    )));
    assert!(llvm_ir.contains("ret i32 %value"));
    assert!(!object.is_empty());
}

#[test]
fn bool_parameters_constants_calls_and_results_use_llvm_i1() {
    let program = monomorphic_program(
        "func identity<T>(value: T) -> T { return value }\n\
         func keep(value: Bool) -> Bool { return value }\n\
         func literal_truth() -> Bool { return true }\n\
         func truth() -> Bool { return keep(true) }\n\
         func falsehood() -> Bool { return false }\n\
         func generic_truth() -> Bool { return identity<Bool>(true) }\n",
    );
    let identity = only_function_named(&program, "identity");
    let keep = only_function_named(&program, "keep");
    let llvm_ir = generate_llvm_ir(&program).expect("materialized Bool values should generate");
    let object = generate_object(&program).expect("materialized Bool values should form an object");

    assert!(llvm_ir.contains(&format!(
        "define i1 @{}(i1 %value)",
        identity.linkage_name()
    )));
    assert!(llvm_ir.contains(&format!("define i1 @{}(i1 %value)", keep.linkage_name())));
    assert!(llvm_ir.contains(&format!("call i1 @{}(i1 true)", keep.linkage_name())));
    assert!(llvm_ir.contains(&format!("call i1 @{}(i1 true)", identity.linkage_name())));
    assert!(llvm_ir.contains("ret i1 true"));
    assert!(llvm_ir.contains("ret i1 false"));
    assert!(!object.is_empty());
}

#[test]
fn erasing_unit_preserves_surrounding_bool_and_int32_parameters() {
    let program = monomorphic_program(
        "func keep(flag: Bool, ignored: Unit, number: Int32) -> Bool { return flag }\n\
         func relay(flag: Bool, number: Int32) -> Bool { return keep(flag, (), number) }\n",
    );
    let keep = only_function_named(&program, "keep");
    let llvm_ir =
        generate_llvm_ir(&program).expect("mixed Bool, Unit, and Int32 signatures should generate");

    assert!(llvm_ir.contains(&format!(
        "define i1 @{}(i1 %flag, i32 %number)",
        keep.linkage_name()
    )));
    assert!(llvm_ir.contains(&format!(
        "call i1 @{}(i1 %flag, i32 %number)",
        keep.linkage_name()
    )));
}

#[test]
fn immutable_local_aliases_reach_llvm_without_storage_operations() {
    let program = monomorphic_program(
        "func identity<T>(value: T) -> T {\n\
             let local = value\n\
             return local\n\
         }\n\
         func relay_unit(value: Unit) -> Unit {\n\
             let local = value\n\
             return local\n\
         }\n\
         func main() -> Int32 {\n\
             let unit = relay_unit(())\n\
             let _ = unit\n\
             let answer: Int32 = identity<Int32>(37)\n\
             return answer\n\
         }\n",
    );
    let identity = only_function_named(&program, "identity");
    let relay_unit = only_function_named(&program, "relay_unit");
    let llvm_ir = generate_llvm_ir(&program).expect("immutable SSA aliases should generate");
    let object = generate_object(&program).expect("immutable SSA aliases should form an object");

    assert!(llvm_ir.contains(&format!(
        "define i32 @{}(i32 %value)",
        identity.linkage_name()
    )));
    assert!(llvm_ir.contains("ret i32 %value"));
    assert!(llvm_ir.contains(&format!("define void @{}()", relay_unit.linkage_name())));
    assert!(llvm_ir.contains("ret void"));
    for storage_operation in ["alloca", " load ", " store "] {
        assert!(
            !llvm_ir.contains(storage_operation),
            "immutable SSA aliases must not introduce `{storage_operation}`:\n{llvm_ir}"
        );
    }
    assert!(!object.is_empty());
}

#[test]
fn forward_calls_use_predeclared_exact_targets_in_textual_and_object_emission() {
    let program = monomorphic_program(
        "func caller(value: Int32) -> Int32 { return later(value) }\n\
         func later(value: Int32) -> Int32 { return value }\n",
    );
    let caller = only_function_named(&program, "caller");
    let later = only_function_named(&program, "later");
    assert_eq!(only_called_function(&program, caller).id(), later.id());

    let llvm_ir = generate_llvm_ir(&program).expect("a forward call should generate");
    let object = generate_object(&program).expect("a forward call should form an object");
    assert!(llvm_ir.contains(&format!("call i32 @{}(i32 %value)", later.linkage_name())));
    assert!(llvm_ir.contains(&format!("define i32 @{}(i32 %value)", later.linkage_name())));
    assert!(!object.is_empty());
}

#[test]
fn mutual_recursion_uses_the_complete_predeclared_function_graph() {
    let program = monomorphic_program(
        "func first(value: Int32) -> Int32 { return second(value) }\n\
         func second(value: Int32) -> Int32 { return first(value) }\n",
    );
    let first = only_function_named(&program, "first");
    let second = only_function_named(&program, "second");
    assert_eq!(only_called_function(&program, first).id(), second.id());
    assert_eq!(only_called_function(&program, second).id(), first.id());

    let llvm_ir = generate_llvm_ir(&program).expect("mutual recursion should generate");
    let object = generate_object(&program).expect("mutual recursion should form an object");
    assert!(llvm_ir.contains(&format!("call i32 @{}(i32 %value)", second.linkage_name())));
    assert!(llvm_ir.contains(&format!("call i32 @{}(i32 %value)", first.linkage_name())));
    assert!(!object.is_empty());
}

#[test]
fn same_key_generic_recursion_calls_its_one_concrete_instance() {
    let program = monomorphic_program(
        "func loop<T>(value: T) -> T { return loop<T>(value) }\n\
         func caller(value: Int32) -> Int32 { return loop<Int32>(value) }\n",
    );
    let loop_ = only_function_named(&program, "loop");
    assert_eq!(only_called_function(&program, loop_).id(), loop_.id());

    let llvm_ir = generate_llvm_ir(&program).expect("same-key recursion should generate");
    let object = generate_object(&program).expect("same-key recursion should form an object");
    assert!(llvm_ir.contains(&format!("call i32 @{}(i32 %value)", loop_.linkage_name())));
    assert!(!object.is_empty());
}

#[test]
fn distinct_type_and_value_specializations_keep_exact_stable_linkage() {
    const SOURCE: &str = "func tag<T>() -> Int32 { return 1 }\n\
         func from_i32() -> Int32 { return tag<Int32>() }\n\
         func from_int() -> Int32 { return tag<Int>() }\n\
         func value<N: Int32>() -> Int32 { return N }\n\
         func three() -> Int32 { return value<3>() }\n\
         func four() -> Int32 { return value<4>() }\n\
         func main() -> Int32 { return value<3>() }\n";
    let first = monomorphic_program(SOURCE);
    let second = monomorphic_program(SOURCE);
    let first_llvm = generate_llvm_ir(&first).expect("specializations should generate");
    let second_llvm = generate_llvm_ir(&second).expect("repeated lowering should generate");
    let object = generate_object(&first).expect("specializations should form an object");

    assert_eq!(first_llvm, second_llvm);
    let linkage_names = first
        .functions()
        .iter()
        .map(|function| function.linkage_name())
        .collect::<HashSet<_>>();
    assert_eq!(linkage_names.len(), first.functions().len());
    assert_eq!(only_function_named(&first, "main").linkage_name(), "main");
    assert!(first_llvm.contains("define i32 @main()"));
    for function in first.functions() {
        assert!(
            first_llvm.contains(&format!("define i32 @{}(", function.linkage_name())),
            "LLVM should define exact monomorphic linkage `{}`:\n{first_llvm}",
            function.linkage_name()
        );
    }

    let tags = functions_named(&first, "tag");
    assert_eq!(tags.len(), 2);
    assert_ne!(tags[0].linkage_name(), tags[1].linkage_name());
    assert_ne!(
        only_called_function(&first, only_function_named(&first, "from_i32")).id(),
        only_called_function(&first, only_function_named(&first, "from_int")).id()
    );

    let values = functions_named(&first, "value");
    assert_eq!(values.len(), 2);
    let value_three = function_returning_constant(&values, 3);
    let value_four = function_returning_constant(&values, 4);
    assert_ne!(value_three.linkage_name(), value_four.linkage_name());
    assert_eq!(
        only_called_function(&first, only_function_named(&first, "three")).id(),
        value_three.id()
    );
    assert_eq!(
        only_called_function(&first, only_function_named(&first, "four")).id(),
        value_four.id()
    );
    assert_eq!(
        only_called_function(&first, only_function_named(&first, "main")).id(),
        value_three.id()
    );
    assert!(first_llvm.contains("ret i32 3"));
    assert!(first_llvm.contains("ret i32 4"));
    assert!(!object.is_empty());
}

#[test]
fn explicit_bare_and_implicit_unit_completion_generate_void_returns() {
    let program = monomorphic_program(
        "func explicit_unit() -> Unit { return () }\n\
         func bare_return() -> Unit { return }\n\
         func implicit_completion() -> Unit {}\n",
    );
    let llvm_ir = generate_llvm_ir(&program).expect("every Unit completion form should generate");

    // All three source forms produce a semantic Unit value in monomorphic LIR.
    // LLVM does not need to materialize that zero-information value, so every
    // form follows the same `void` return convention at this boundary.
    //
    for name in ["explicit_unit", "bare_return", "implicit_completion"] {
        let function = only_function_named(&program, name);
        assert!(
            llvm_ir.contains(&format!("define void @{}()", function.linkage_name())),
            "`{name}` should erase its Unit result from LLVM:\n{llvm_ir}"
        );
    }
    assert_eq!(llvm_ir.matches("ret void").count(), 3);
    assert!(!llvm_ir.contains("{}"));
}

#[test]
fn unit_parameters_arguments_and_call_results_are_erased_together() {
    let program = monomorphic_program(
        "func keep(value: Unit) -> Unit { return value }\n\
         func relay(value: Unit) -> Unit { return keep(value) }\n",
    );
    let keep = only_function_named(&program, "keep");
    let relay = only_function_named(&program, "relay");
    assert_eq!(only_called_function(&program, relay).id(), keep.id());

    let llvm_ir = generate_llvm_ir(&program).expect("erased Unit calls should generate");

    assert!(llvm_ir.contains(&format!("define void @{}()", keep.linkage_name())));
    assert!(llvm_ir.contains(&format!("define void @{}()", relay.linkage_name())));
    let erased_call = format!("call void @{}()", keep.linkage_name());
    assert!(llvm_ir.lines().any(|line| line.trim() == erased_call));
    assert!(!llvm_ir.contains(&format!("= {erased_call}")));
    assert_eq!(llvm_ir.matches("ret void").count(), 2);
    assert!(!llvm_ir.contains("%value"));
    assert!(!llvm_ir.contains("{}"));
}

#[test]
fn erasing_unit_parameters_preserves_the_order_of_surrounding_values() {
    let program = monomorphic_program(
        "func select_second(leading: Unit, first: Int32, middle: Unit, second: Int32, trailing: Unit) -> Int32 { return second }\n\
         func relay(first: Int32, second: Int32) -> Int32 { return select_second((), first, (), second, ()) }\n",
    );
    let select_second = only_function_named(&program, "select_second");
    let relay = only_function_named(&program, "relay");
    assert_eq!(
        only_called_function(&program, relay).id(),
        select_second.id()
    );

    let llvm_ir = generate_llvm_ir(&program).expect("mixed Unit and Int32 parameters should map");

    // Erasure is a positional mapping, not a separate all-Unit calling path.
    // Removing fields one, three, and five must leave the two Int32 values in
    // their original relative order at both sides of the call.
    //
    assert!(llvm_ir.contains(&format!(
        "define i32 @{}(i32 %first, i32 %second)",
        select_second.linkage_name()
    )));
    assert!(llvm_ir.contains("ret i32 %second"));
    assert!(llvm_ir.contains(&format!(
        "call i32 @{}(i32 %first, i32 %second)",
        select_second.linkage_name()
    )));
    for erased_parameter in ["%leading", "%middle", "%trailing"] {
        assert!(!llvm_ir.contains(erased_parameter));
    }
}

#[test]
fn programs_with_erased_unit_values_materialize_as_host_object_code() {
    let program = monomorphic_program(
        "func keep(value: Unit) -> Unit { return value }\n\
         func complete() -> Unit { return keep(()) }\n\
         func main() -> Int32 { complete()\n return 23 }\n",
    );
    let object = generate_object(&program).expect("a program using Unit should form an object");

    assert!(!object.is_empty());
}

#[test]
fn source_standard_int32_wrappers_retain_ordinary_calls_and_checked_llvm_operations() {
    let program = monomorphic_program_with_prelude(
        "func evaluate(left: Int32, right: Int32, limit: Int32) -> Int32 {\n\
             let squared: Int32 = right * right\n\
             let quotient: Int32 = squared / right\n\
             let remainder: Int32 = quotient % limit\n\
             let sum: Int32 = left + remainder\n\
             if sum < limit {\n\
                 let return_squared: Int32 = right * right\n\
                 return left - return_squared\n\
             } else {\n\
                 return 99\n\
             }\n\
         }\n\
         func main() -> Int32 { return evaluate(8, 2, 20) }\n",
    );
    let evaluate = only_function_named(&program, "evaluate");
    // Typed intermediates keep this backend contract focused on wrapper calls;
    // recursive expected-type propagation through nested overloads is not yet
    // part of the compiler capability.
    // Exact monomorphic call targets prove that source association selected
    // ordinary wrappers. The LLVM call assertions below separately prove that
    // code generation preserves those edges instead of rewriting by spelling.
    let called_by_evaluate = evaluate
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction.kind() {
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::Function(function),
                ..
            } => Some(*function),
            _ => None,
        })
        .collect::<HashSet<_>>();
    let llvm_ir = generate_llvm_ir(&program).expect("standard operators should generate");
    let object = generate_object(&program).expect("standard operators should form an object");
    let evaluate_llvm = llvm_function_definition(&llvm_ir, evaluate.linkage_name());

    for (name, expected_kernel) in [
        ("+", MonomorphicLIRKernelIntrinsic::CheckedAddInt32),
        ("-", MonomorphicLIRKernelIntrinsic::CheckedSubtractInt32),
        ("*", MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt32),
        ("/", MonomorphicLIRKernelIntrinsic::CheckedDivideInt32),
        ("%", MonomorphicLIRKernelIntrinsic::CheckedRemainderInt32),
        ("<", MonomorphicLIRKernelIntrinsic::SignedLessThanInt32),
    ] {
        let wrapper = only_function_named(&program, name);
        assert!(
            called_by_evaluate.contains(&wrapper.id()),
            "ordinary `{name}` source should call its standard wrapper"
        );
        let [block] = wrapper.blocks() else {
            panic!("the standard `{name}` wrapper should retain one block")
        };
        let [instruction] = block.instructions() else {
            panic!("the standard `{name}` wrapper should retain one kernel call")
        };
        let MonomorphicLIRInstructionKind::Call {
            callable: MonomorphicLIRCallable::KernelIntrinsic(actual_kernel),
            ..
        } = instruction.kind()
        else {
            panic!("the standard `{name}` wrapper should preserve its kernel identity")
        };
        assert_eq!(*actual_kernel, expected_kernel);
        let wrapper_llvm = llvm_function_definition(&llvm_ir, wrapper.linkage_name());
        assert!(
            evaluate_llvm.lines().any(|line| {
                line.contains(" call ") && line.contains(&format!("@{}(", wrapper.linkage_name()))
            }),
            "`evaluate` should retain an ordinary LLVM call to `{name}`:\n{evaluate_llvm}"
        );
        match expected_kernel {
            MonomorphicLIRKernelIntrinsic::CheckedAddInt32 => {
                assert_checked_wrapper_llvm(wrapper_llvm, "llvm.sadd.with.overflow.i32")
            }
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt32 => {
                assert_checked_wrapper_llvm(wrapper_llvm, "llvm.ssub.with.overflow.i32")
            }
            MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt32 => {
                assert_checked_wrapper_llvm(wrapper_llvm, "llvm.smul.with.overflow.i32")
            }
            MonomorphicLIRKernelIntrinsic::CheckedDivideInt32 => {
                assert_checked_division_wrapper_llvm(wrapper_llvm, "sdiv")
            }
            MonomorphicLIRKernelIntrinsic::CheckedRemainderInt32 => {
                assert_checked_division_wrapper_llvm(wrapper_llvm, "srem")
            }
            MonomorphicLIRKernelIntrinsic::SignedLessThanInt32 => {
                assert!(wrapper_llvm.contains("icmp slt i32 %left, %right"));
                for forbidden in ["with.overflow", "llvm.trap", "unreachable", "lace.checked."] {
                    assert!(
                        !wrapper_llvm.contains(forbidden),
                        "comparison wrapper must not contain `{forbidden}`:\n{wrapper_llvm}"
                    );
                }
            }
            MonomorphicLIRKernelIntrinsic::WidenInt32ToInt
            | MonomorphicLIRKernelIntrinsic::CheckedAddInt
            | MonomorphicLIRKernelIntrinsic::CheckedSubtractInt
            | MonomorphicLIRKernelIntrinsic::SignedLessThanInt
            | MonomorphicLIRKernelIntrinsic::Trap
            | MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt => {
                unreachable!("the Int32 operator fixture cannot select this kernel role")
            }
        }
    }
    assert!(!object.is_empty());
}

/// Returns one complete LLVM function definition selected by stable linkage.
fn llvm_function_definition<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let linkage = format!("@{linkage_name}(");
    let start = module
        .match_indices("define ")
        .find_map(|(start, _)| {
            module[start..]
                .lines()
                .next()
                .is_some_and(|line| line.contains(&linkage))
                .then_some(start)
        })
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`:\n{module}"));
    let definition = &module[start..];
    let end = definition
        .find("\n}\n")
        .map(|end| end + "\n}\n".len())
        .unwrap_or_else(|| panic!("LLVM definition `{linkage_name}` should close:\n{definition}"));

    &definition[..end]
}

fn assert_checked_wrapper_llvm(wrapper: &str, intrinsic: &str) {
    assert!(
        wrapper.contains(&format!(
            "call {{ i32, i1 }} @{intrinsic}(i32 %left, i32 %right)"
        )),
        "checked wrapper should call `{intrinsic}`:\n{wrapper}"
    );
    let extractions = wrapper
        .lines()
        .filter(|line| line.contains("extractvalue { i32, i1 }"))
        .collect::<Vec<_>>();
    assert_eq!(extractions.len(), 2, "{wrapper}");
    assert!(extractions.iter().any(|line| line.ends_with(", 0")));
    assert!(extractions.iter().any(|line| line.ends_with(", 1")));

    let branch = wrapper
        .lines()
        .find(|line| line.trim_start().starts_with("br i1 %lace.checked."))
        .expect("a checked wrapper should branch on its extracted overflow bit");
    let destinations = branch.trim().split(", label %").collect::<Vec<_>>();
    let [condition, when_true, when_false] = destinations.as_slice() else {
        panic!("an overflow branch should have true and false destinations: {branch}")
    };
    assert!(condition.ends_with(".overflow"), "{branch}");
    assert!(when_true.ends_with(".trap"), "{branch}");
    assert!(when_false.ends_with(".continue"), "{branch}");
    assert!(wrapper.contains("call void @llvm.trap()"));
    assert!(wrapper.lines().any(|line| line.trim() == "unreachable"));
}

fn assert_checked_division_wrapper_llvm(wrapper: &str, instruction: &str) {
    for comparison in [
        "icmp eq i32 %right, 0",
        "icmp eq i32 %left, -2147483648",
        "icmp eq i32 %right, -1",
    ] {
        assert!(
            wrapper.contains(comparison),
            "checked division should prove `{comparison}`:\n{wrapper}"
        );
    }
    assert!(wrapper.contains(" = and i1 "));
    assert!(wrapper.contains(" = or i1 "));
    assert!(wrapper.contains("call void @llvm.trap()"));
    assert!(wrapper.lines().any(|line| line.trim() == "unreachable"));

    let invalid_branch = wrapper
        .find("br i1 %lace.checked.division.")
        .expect("the invalid-pair predicate should control a branch");
    let continuation = wrapper
        .find(".continue:")
        .unwrap_or_else(|| panic!("valid operands should enter a named continuation:\n{wrapper}"));
    let operation = wrapper
        .find(&format!(" = {instruction} i32 %left, %right"))
        .unwrap_or_else(|| panic!("the continuation should contain `{instruction}`:\n{wrapper}"));
    assert!(
        invalid_branch < continuation && continuation < operation,
        "`{instruction}` must remain behind the checked continuation:\n{wrapper}"
    );
    let other_instruction = if instruction == "sdiv" {
        "srem"
    } else {
        "sdiv"
    };
    assert!(
        !wrapper.contains(&format!(" = {other_instruction} i32 ")),
        "the wrapper must emit only its selected operation:\n{wrapper}"
    );
}

#[test]
fn checked_int32_arithmetic_uses_llvm_overflow_intrinsics_and_traps() {
    use lace_ir::cfg_test_support::{
        checked_add_int32_with_successor_parameter,
        checked_multiply_int32_with_successor_parameter,
        checked_subtract_int32_with_successor_parameter,
    };

    for (program, llvm_intrinsic) in [
        (
            checked_add_int32_with_successor_parameter(),
            "llvm.sadd.with.overflow.i32",
        ),
        (
            checked_subtract_int32_with_successor_parameter(),
            "llvm.ssub.with.overflow.i32",
        ),
        (
            checked_multiply_int32_with_successor_parameter(),
            "llvm.smul.with.overflow.i32",
        ),
    ] {
        let llvm_ir = generate_llvm_ir(&program).expect("checked arithmetic should generate");
        let object = generate_object(&program).expect("checked arithmetic should form an object");

        assert!(llvm_ir.contains(&format!(
            "call {{ i32, i1 }} @{llvm_intrinsic}(i32 %left, i32 %right)"
        )));
        assert!(llvm_ir.contains(&format!(
            "declare {{ i32, i1 }} @{llvm_intrinsic}(i32, i32)"
        )));
        let extractions = llvm_ir
            .lines()
            .filter(|line| line.contains("extractvalue { i32, i1 }"))
            .collect::<Vec<_>>();
        assert_eq!(extractions.len(), 2, "{llvm_ir}");
        assert!(extractions.iter().any(|line| line.ends_with(", 0")));
        assert!(extractions.iter().any(|line| line.ends_with(", 1")));
        let overflow_branch = llvm_ir
            .lines()
            .find(|line| line.trim_start().starts_with("br i1 %lace.checked."))
            .expect("the extracted overflow bit should control one branch");
        let destinations = overflow_branch
            .trim()
            .split(", label %")
            .collect::<Vec<_>>();
        let [condition, when_true, when_false] = destinations.as_slice() else {
            panic!("the overflow branch should have true and false destinations: {overflow_branch}")
        };
        assert!(condition.ends_with(".overflow"), "{overflow_branch}");
        assert!(
            when_true.ends_with(".trap"),
            "overflow true must enter the trap path: {overflow_branch}"
        );
        assert!(
            when_false.ends_with(".continue"),
            "overflow false must enter the continuation: {overflow_branch}"
        );
        assert!(llvm_ir.contains("call void @llvm.trap()"));
        assert!(llvm_ir.contains("unreachable"));
        for forbidden in [
            " add i32 ",
            " sub i32 ",
            " mul i32 ",
            " add nsw ",
            " sub nsw ",
            " mul nsw ",
            "poison",
            "@abort(",
        ] {
            assert!(
                !llvm_ir.contains(forbidden),
                "checked arithmetic must not use `{forbidden}` as overflow authority:\n{llvm_ir}"
            );
        }
        assert!(!object.is_empty());
    }
}

#[test]
fn checked_arithmetic_continuation_is_the_phi_predecessor() {
    use lace_ir::cfg_test_support::checked_add_int32_with_successor_parameter;

    let program = checked_add_int32_with_successor_parameter();
    let llvm_ir = generate_llvm_ir(&program).expect("the checked-add phi graph should verify");
    let object =
        generate_object(&program).expect("the checked-add phi graph should form an object");
    let phi_line = llvm_ir
        .lines()
        .find(|line| line.contains(" = phi i32 "))
        .expect("the successor block parameter should lower to one i32 phi");

    assert!(
        phi_line.contains("lace.checked.") && phi_line.contains(".continue"),
        "the phi must name the generated physical continuation as its predecessor:\n{phi_line}\n\n{llvm_ir}"
    );
    assert!(!object.is_empty());
}

#[test]
fn signed_int32_less_than_uses_slt_and_canonical_i1_without_a_trap_path() {
    use lace_ir::cfg_test_support::signed_less_than_int32_with_successor_parameter;

    let program = signed_less_than_int32_with_successor_parameter();
    let llvm_ir = generate_llvm_ir(&program).expect("signed less-than should generate");
    let object = generate_object(&program).expect("signed less-than should form an object");

    assert!(llvm_ir.contains("icmp slt i32 %left, %right"));
    assert!(llvm_ir.contains(" = phi i1 "));
    assert!(llvm_ir.contains("ret i1"));
    for forbidden in [
        "icmp ult",
        "with.overflow",
        "llvm.trap",
        "unreachable",
        "lace.checked.",
    ] {
        assert!(
            !llvm_ir.contains(forbidden),
            "signed comparison must not introduce `{forbidden}`:\n{llvm_ir}"
        );
    }
    assert!(!object.is_empty());
}

#[test]
fn signed_int32_less_than_evaluates_negative_equal_and_ordered_constant_operands() {
    use lace_ir::cfg_test_support::signed_less_than_int32_constants;

    for (left, right, expected) in [(-1, 0, true), (4, 4, false), (2, 7, true), (7, 2, false)] {
        let program = signed_less_than_int32_constants(left, right);
        let llvm_ir =
            generate_llvm_ir(&program).expect("constant signed less-than should generate");
        let object =
            generate_object(&program).expect("constant signed less-than should form an object");

        assert!(
            llvm_ir.contains(&format!("ret i1 {expected}")),
            "signed less-than should evaluate {left} < {right} as {expected}:\n{llvm_ir}"
        );
        assert!(!llvm_ir.contains("llvm.trap"));
        assert!(!object.is_empty());
    }
}

fn generate_llvm_ir(program: &MonomorphicLIRProgram) -> Result<String, LLVMCodeGenerationError> {
    let artifact =
        generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)?;
    let TargetArtifact::TextualLLVMIR(llvm_ir) = artifact else {
        unreachable!("LLVM IR target artifact request returned object code")
    };
    Ok(llvm_ir)
}

fn generate_object(program: &MonomorphicLIRProgram) -> Result<Vec<u8>, LLVMCodeGenerationError> {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::ObjectCode)?;
    let TargetArtifact::ObjectCode(object) = artifact else {
        unreachable!("object target artifact request returned LLVM IR")
    };
    Ok(object)
}

fn monomorphic_program(text: &str) -> MonomorphicLIRProgram {
    use lace_sema::{check_module, KernelSyntaxInput};
    use lace_source::SourceManager;

    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let source_id = sources.add_source("llvm-code-generation-contract.lace", text);
    let syntax = parse_module(&sources, source_id);
    let checked = check_module(KernelSyntaxInput::new(kernel.module()), &syntax)
        .expect("test source should pass semantic analysis");
    monomorphize_checked_program(&checked)
}

/// Checks ordinary standard-library source before sealing it for LLVM.
fn monomorphic_program_with_prelude(text: &str) -> MonomorphicLIRProgram {
    use lace_sema::{
        check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
        PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
    };
    use lace_source::SourceManager;

    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("llvm-standard-int32-contract.lace", text);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and standard Int32 source should check");

    monomorphize_checked_program(&checked)
}

fn parse_module(
    sources: &lace_source::SourceManager,
    source_id: lace_source::SourceID,
) -> lace_syntax::ModuleSyntax {
    use lace_literate::TokenRange;
    use lace_source::BytePosition;

    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}

fn monomorphize_checked_program(checked: &lace_sema::CheckedProgram) -> MonomorphicLIRProgram {
    use lace_ir::{lower_checked_program, monomorphize_lir};

    let generic = lower_checked_program(checked)
        .expect("the code-generation contract source should lower to generic LIR");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "test source should seal as monomorphic LIR: {:?}",
            error.diagnostics()
        )
    })
}

fn functions_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> Vec<&'program MonomorphicLIRFunction> {
    program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect()
}

fn only_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIRFunction {
    let matching = functions_named(program, name);
    let [function] = matching.as_slice() else {
        panic!("expected one monomorphic `{name}`, found {matching:#?}")
    };
    function
}

fn only_called_function<'program>(
    program: &'program MonomorphicLIRProgram,
    caller: &MonomorphicLIRFunction,
) -> &'program MonomorphicLIRFunction {
    let calls = caller
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction.kind() {
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::Function(target),
                ..
            } => Some(*target),
            MonomorphicLIRInstructionKind::BooleanConstant(_)
            | MonomorphicLIRInstructionKind::IntegerConstant(_)
            | MonomorphicLIRInstructionKind::StringLiteral(_)
            | MonomorphicLIRInstructionKind::StringCodeUnitCount { .. }
            | MonomorphicLIRInstructionKind::StringCodeUnit { .. }
            | MonomorphicLIRInstructionKind::UnitConstant
            | MonomorphicLIRInstructionKind::ConstructTuple { .. }
            | MonomorphicLIRInstructionKind::ConstructArray { .. }
            | MonomorphicLIRInstructionKind::RepeatArray { .. }
            | MonomorphicLIRInstructionKind::ArrayCount { .. }
            | MonomorphicLIRInstructionKind::CheckArrayIndex { .. }
            | MonomorphicLIRInstructionKind::SelectArrayElement { .. }
            | MonomorphicLIRInstructionKind::UpdateArrayElements { .. }
            | MonomorphicLIRInstructionKind::ProjectTupleElement { .. }
            | MonomorphicLIRInstructionKind::UpdateTupleElement { .. }
            | MonomorphicLIRInstructionKind::ConstructStruct { .. }
            | MonomorphicLIRInstructionKind::ConstructEnumCase { .. }
            | MonomorphicLIRInstructionKind::ProjectField { .. }
            | MonomorphicLIRInstructionKind::UpdateField { .. }
            | MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::KernelIntrinsic(_),
                ..
            } => None,
            MonomorphicLIRInstructionKind::Call {
                callable:
                    MonomorphicLIRCallable::ForeignFunction(_)
                    | MonomorphicLIRCallable::CompilerOperation(_),
                ..
            }
            | MonomorphicLIRInstructionKind::CheckForeignByteRegionBounds { .. }
            | MonomorphicLIRInstructionKind::ForeignCall { .. } => panic!(
                "`{}` unexpectedly contains an external call",
                caller.display_name()
            ),
        })
        .collect::<Vec<_>>();
    let [target] = calls.as_slice() else {
        panic!("expected one function call in `{}`", caller.display_name())
    };
    program
        .function(*target)
        .expect("a sealed call target belongs to its program")
}

fn function_returning_constant<'functions>(
    functions: &[&'functions MonomorphicLIRFunction],
    expected: i32,
) -> &'functions MonomorphicLIRFunction {
    let matching = functions
        .iter()
        .copied()
        .filter(|function| {
            function.blocks().iter().any(|block| {
                block.instructions().iter().any(|instruction| {
                    matches!(
                        instruction.kind(),
                        MonomorphicLIRInstructionKind::IntegerConstant(value)
                            if *value == i128::from(expected)
                    )
                })
            })
        })
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one specialization returning `{expected}`, found {matching:#?}")
    };
    function
}
