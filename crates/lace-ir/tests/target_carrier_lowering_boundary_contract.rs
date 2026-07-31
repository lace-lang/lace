//! Generic-LIR contracts for authenticated target-owned types and values.
//!
//! Semantic checking owns authentication and target-dependent literal bounds.
//! Generic LIR must preserve those checked facts without copying semantic arena
//! identities or prematurely choosing a native representation. These contracts
//! therefore observe three independent promises: every program retains its
//! selected target and admitted facility inventory; target carrier and pointer
//! types are structural generic terms; and target integer literals become
//! ordinary typed SSA constants. Monomorphic publication closes scalar target
//! integers and opaque raw or typed pointers without copying their physical ABI
//! layouts.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;
#[path = "support/target_program.rs"]
mod target_program;

use std::collections::HashSet;

use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_type_specialized_lir, lower_checked_program,
    monomorphize_lir, plan_monomorphic_specializations, GenericLIRBuiltinType,
    GenericLIRCallableReference, GenericLIRCompileTimeTermKind, GenericLIRCompilerOperationKind,
    GenericLIRConcreteValue, GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRTargetCarrier, GenericLIRTargetPointerConstructorKind, GenericLIRType,
    LIRCallAuthorization, LIRCallableEffects, MonomorphicLIRCPointerBaseType,
    MonomorphicLIRCallable, MonomorphicLIRInstructionKind, MonomorphicLIRProgram,
    MonomorphicLIRTargetIntegerType, MonomorphicLIRTargetPointerType, MonomorphicLIRType,
    PlannedCallable,
};
use lace_sema::EnvironmentModuleRole;
use lace_target::{resolve_target, Target};
use target_program::{check_target_program, TargetModules};

// The selected target is an input to semantic checking, not a fact for generic
// lowering to resolve again. Equality with the checked program's complete
// description protects that single-authority boundary more directly than
// comparing one target name or one ABI field.
//
#[test]
fn generic_lir_retains_the_exact_selected_target_description() {
    let checked = check_target_program("func main() -> Int32 { return 0 }\n", TargetModules::None);
    let expected_target = checked.target_description();

    let lowered = lower_checked_program(&checked).expect("ordinary source should lower");

    assert_eq!(lowered.target_description(), expected_target);
    assert_eq!(expected_target, resolve_target(Target::Host));
}

// Target declarations enter phase-owned, kind-local inventories. They remain
// metadata: no carrier, constructor, or operation may impersonate a Lace
// function root merely because its environment component was admitted.
//
#[test]
fn admitted_target_metadata_is_phase_owned_and_never_an_executable_root() {
    let checked = check_target_program(
        "import C\nimport POSIX\nfunc main() -> Int32 { return 0 }\n",
        TargetModules::CAndPOSIX,
    );
    let lowered = lower_checked_program(&checked)
        .expect("unused authenticated metadata should lower without executable work");

    let carriers = lowered.target_carrier_declarations();
    assert_eq!(carriers.len(), 4);
    for (declaration, (expected_carrier, expected_role)) in carriers.iter().zip([
        (GenericLIRTargetCarrier::CInt, EnvironmentModuleRole::C),
        (GenericLIRTargetCarrier::CSize, EnvironmentModuleRole::C),
        (
            GenericLIRTargetCarrier::CRawPointer,
            EnvironmentModuleRole::C,
        ),
        (
            GenericLIRTargetCarrier::POSIXSSize,
            EnvironmentModuleRole::POSIX,
        ),
    ]) {
        assert_eq!(declaration.carrier(), expected_carrier);
        assert_eq!(declaration.environment_module_role(), expected_role);
        assert_target_carrier_type(&lowered, declaration.declared_type(), expected_carrier);
    }
    assert_eq!(
        carriers
            .iter()
            .map(|declaration| declaration.id())
            .collect::<HashSet<_>>()
            .len(),
        carriers.len(),
    );

    let [pointer_constructor] = lowered.target_pointer_constructor_declarations() else {
        panic!("the authenticated C component should contribute exactly C.Ptr");
    };
    assert_eq!(
        pointer_constructor.kind(),
        GenericLIRTargetPointerConstructorKind::CPtr,
    );
    assert_eq!(
        pointer_constructor.environment_module_role(),
        EnvironmentModuleRole::C,
    );
    assert_builtin_type(
        &lowered,
        pointer_constructor.parameter_type(),
        GenericLIRBuiltinType::Type,
    );

    let operation = lowered
        .compiler_operation_declarations()
        .iter()
        .find(|operation| {
            operation.kind()
                == GenericLIRCompilerOperationKind::Target(
                    lace_ir::GenericLIRTargetOperationKind::CEqual,
                )
        })
        .expect("the authenticated C component should contribute C.equal");
    assert_eq!(
        operation.kind(),
        GenericLIRCompilerOperationKind::Target(lace_ir::GenericLIRTargetOperationKind::CEqual),
    );
    assert_eq!(
        operation.environment_module_role(),
        EnvironmentModuleRole::C,
    );
    assert_eq!(operation.effects(), LIRCallableEffects::SAFE);
    let [left, right] = operation.parameters() else {
        panic!("C.equal should retain its two ordered logical parameters");
    };
    assert_eq!(left.external_label(), Some("left"));
    assert_eq!(right.external_label(), Some("right"));
    assert_target_carrier_type(&lowered, left.type_(), GenericLIRTargetCarrier::CInt);
    assert_target_carrier_type(&lowered, right.type_(), GenericLIRTargetCarrier::CInt);
    assert_builtin_type(
        &lowered,
        operation.result_type(),
        GenericLIRBuiltinType::Bool,
    );

    let repeated = lower_checked_program(&checked).expect("independent lowering should succeed");
    assert_ne!(
        carriers[0].id(),
        repeated.target_carrier_declarations()[0].id()
    );
    assert!(lowered
        .target_carrier_declaration(carriers[0].id())
        .is_some());
    assert!(repeated
        .target_carrier_declaration(carriers[0].id())
        .is_none());
    assert_ne!(
        pointer_constructor.id(),
        repeated.target_pointer_constructor_declarations()[0].id(),
    );
    assert!(lowered
        .target_pointer_constructor_declaration(pointer_constructor.id())
        .is_some());
    assert!(repeated
        .target_pointer_constructor_declaration(pointer_constructor.id())
        .is_none());
    assert_ne!(
        operation.id(),
        repeated.compiler_operation_declarations()[0].id()
    );
    assert!(lowered
        .compiler_operation_declaration(operation.id())
        .is_some());
    assert!(repeated
        .compiler_operation_declaration(operation.id())
        .is_none());

    let plan = plan_monomorphic_specializations(&lowered)
        .expect("inactive target metadata must not affect reachability planning");
    assert_eq!(plan.roots().len(), 1);
    let monomorphic = monomorphize_lir(&lowered)
        .expect("inactive target metadata must not require a runtime representation");
    assert_eq!(monomorphic.functions().len(), 1);
    assert_eq!(monomorphic.functions()[0].display_name(), "main");
}

#[test]
fn target_metadata_and_recursive_pointer_terms_dump_in_stable_logical_order() {
    let source = "import C\n\
                  import POSIX\n\
                  func token<T: Type>() -> Int32 { return 0 }\n\
                  func nested() -> Int32 { return token<C.Ptr<C.Ptr<C.Int>>>() }\n";
    let first = lower_checked_program(&check_target_program(source, TargetModules::CAndPOSIX))
        .expect("the dump fixture should lower to generic LIR");
    let first_dump = dump_lir_program(&first);

    let ordered_fragments = [
        "target carriers",
        "C.Int",
        "C.Size",
        "C.RawPtr",
        "POSIX.SSize",
        "target pointer constructors",
        "C.Ptr<T: Type>",
        "compiler operations",
        "C.equal(left: C.Int, right: C.Int) -> Bool",
        "module",
    ];
    let mut previous_end = 0;
    for fragment in ordered_fragments {
        let relative_start = first_dump[previous_end..]
            .find(fragment)
            .unwrap_or_else(|| {
                panic!("generic-LIR dump should contain `{fragment}`:\n{first_dump}")
            });
        previous_end += relative_start + fragment.len();
    }
    assert!(first_dump.contains("C.Ptr<C.Ptr<C.Int>>"));

    let second = lower_checked_program(&check_target_program(source, TargetModules::CAndPOSIX))
        .expect("an independent dump fixture should lower to generic LIR");
    assert_eq!(
        first_dump,
        dump_lir_program(&second),
        "target dumps must not reveal program-owner or semantic-arena identity",
    );
}

// Contextual target literals already carry their authenticated logical type in
// HIR. Generic lowering preserves both the mathematical value and that exact
// type on the SSA definition; it does not convert through `Int` or `Int32`.
// `C.RawPtr` has no literal form, while `C.Ptr<T>` is recursive rather than a
// scalar carrier. Both pointer forms nevertheless remain lossless in ordinary
// generic-LIR signatures before the monomorphic pointer boundary.
//
#[test]
fn target_carrier_runtime_types_and_integer_values_lower_structurally() {
    let checked = check_target_program(
        "import C\n\
         import POSIX\n\
         func c_int() -> C.Int { return 2_147_483_647 }\n\
         func c_size() -> C.Size { return 18_446_744_073_709_551_615 }\n\
         func posix_ssize() -> POSIX.SSize { return 9_223_372_036_854_775_807 }\n\
         func raw_identity(value: C.RawPtr) -> C.RawPtr { return value }\n\
         func nested_identity(value: C.Ptr<C.Ptr<C.Int>>) -> C.Ptr<C.Ptr<C.Int>> {\n\
             return value\n\
         }\n",
        TargetModules::CAndPOSIX,
    );
    let lowered = lower_checked_program(&checked)
        .expect("generic LIR should preserve target values without choosing their layout");

    for (name, expected_carrier, expected_value) in [
        ("c_int", GenericLIRTargetCarrier::CInt, 2_147_483_647_i128),
        (
            "c_size",
            GenericLIRTargetCarrier::CSize,
            18_446_744_073_709_551_615_i128,
        ),
        (
            "posix_ssize",
            GenericLIRTargetCarrier::POSIXSSize,
            9_223_372_036_854_775_807_i128,
        ),
    ] {
        let function = function_named(&lowered, name);
        assert_target_carrier_type(&lowered, function.return_type(), expected_carrier);
        let [block] = function.blocks() else {
            panic!("`{name}` should lower to one entry block");
        };
        let [constant] = block.instructions() else {
            panic!("`{name}` should lower to one target integer constant");
        };
        assert!(matches!(
            constant.kind(),
            GenericLIRInstructionKind::IntegerConstant(value) if *value == expected_value
        ));
        assert_target_carrier_type(&lowered, constant.result_type(), expected_carrier);
    }

    let raw_identity = function_named(&lowered, "raw_identity");
    let [raw_parameter] = raw_identity.parameters() else {
        panic!("raw_identity should retain one runtime parameter");
    };
    assert_target_carrier_type(
        &lowered,
        raw_parameter.type_(),
        GenericLIRTargetCarrier::CRawPointer,
    );
    assert_target_carrier_type(
        &lowered,
        raw_identity.return_type(),
        GenericLIRTargetCarrier::CRawPointer,
    );

    let nested_identity = function_named(&lowered, "nested_identity");
    let [nested_parameter] = nested_identity.parameters() else {
        panic!("nested_identity should retain one recursive pointer parameter");
    };
    for type_ in [nested_parameter.type_(), nested_identity.return_type()] {
        let inner_pointer = assert_target_pointer_term(&lowered, type_.term());
        let pointee = assert_target_pointer_term(&lowered, inner_pointer.term());
        assert_target_carrier_type(&lowered, pointee, GenericLIRTargetCarrier::CInt);
    }
}

// A typed pointer is a recursive type term, not another spelling for the raw
// pointer carrier. Specialization must retain that recursive structure in its
// key and encode it deterministically into native linkage. Nested typed
// pointers make accidental one-level or string-based encodings visible.
//
#[test]
fn recursive_typed_pointers_are_distinct_and_mangle_deterministically() {
    let source = "import C\n\
                  func token<T: Type>() -> Int32 { return 0 }\n\
                  func raw() -> Int32 { return token<C.RawPtr>() }\n\
                  func typed() -> Int32 { return token<C.Ptr<C.Int>>() }\n\
                  func nested() -> Int32 { return token<C.Ptr<C.Ptr<C.Int>>>() }\n";
    let first = lower_checked_program(&check_target_program(source, TargetModules::C))
        .expect("recursive pointer arguments should be representable in generic LIR");

    let raw_argument = only_call_type_argument(&first, "raw");
    assert_target_carrier_term(&first, raw_argument, GenericLIRTargetCarrier::CRawPointer);
    let typed_argument = only_call_type_argument(&first, "typed");
    let typed_pointee = assert_target_pointer_term(&first, typed_argument);
    assert_target_carrier_type(&first, typed_pointee, GenericLIRTargetCarrier::CInt);
    let nested_argument = only_call_type_argument(&first, "nested");
    let nested_pointee = assert_target_pointer_term(&first, nested_argument);
    let nested_inner_pointee = assert_target_pointer_term(&first, nested_pointee.term());
    assert_target_carrier_type(&first, nested_inner_pointee, GenericLIRTargetCarrier::CInt);

    let first_linkages = specialized_token_linkages(&first);
    assert_eq!(first_linkages.len(), 3);
    assert_eq!(
        first_linkages.iter().collect::<HashSet<_>>().len(),
        first_linkages.len(),
        "raw, typed, and nested pointer keys must not collide",
    );

    let second = lower_checked_program(&check_target_program(source, TargetModules::C))
        .expect("independent recursive-pointer lowering should succeed");
    assert_eq!(
        first_linkages,
        specialized_token_linkages(&second),
        "mangling must not contain program-owner or semantic-arena identity",
    );
}

#[test]
fn unused_target_pointer_storage_is_metadata_not_a_runtime_root() {
    let checked = check_target_program(
        "import C\n\
         struct Box {\n\
             let raw: C.RawPtr\n\
             let nested: C.Ptr<C.Ptr<C.Int>>\n\
         }\n\
         func main() -> Int32 { return 0 }\n",
        TargetModules::C,
    );
    let lowered = lower_checked_program(&checked)
        .expect("a dormant pointer-shaped field should be representable generically");

    assert_eq!(lowered.struct_definitions().len(), 1);
    let plan = plan_monomorphic_specializations(&lowered)
        .expect("an unused pointer-shaped struct should not enter runtime reachability");
    assert!(plan.struct_instances().is_empty());
    let monomorphic = monomorphize_lir(&lowered)
        .expect("an unused pointer-shaped struct needs no physical representation");
    assert!(monomorphic.struct_definitions().is_empty());
}

// Runtime readiness admits both target pointers and ordinary Lace Int. Their
// coexistence in one aggregate must not merge their distinct logical identities
// or grant Int any foreign ABI authority.
//
#[test]
fn a_target_pointer_and_lace_int_preserve_distinct_ready_field_types() {
    let checked = check_target_program(
        "import C\n\
         struct MixedClosure {\n\
             let admitted: C.RawPtr\n\
             let integer: Int\n\
         }\n",
        TargetModules::C,
    );
    let lowered = lower_checked_program(&checked)
        .expect("target pointers and ordinary Int should both enter generic LIR");
    let [mixed] = lowered.struct_definitions() else {
        panic!("MixedClosure should publish one complete nominal definition")
    };
    let [pointer, int] = mixed.fields() else {
        panic!("MixedClosure should retain both fields in source order")
    };
    assert!(matches!(
        lowered
            .term(pointer.declared_type().term())
            .expect("the pointer field type should resolve")
            .kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::TargetCarrierType(
            GenericLIRTargetCarrier::CRawPointer
        ))
    ));
    assert_builtin_type(&lowered, int.declared_type(), GenericLIRBuiltinType::Int);
}

// The monomorphic vocabulary preserves every distinction in the initial closed
// pointer subset while remaining independent of specialization-plan IDs. The
// nested forms exercise both possible terminal categories: a target integer
// and C.RawPtr as a foreign object in its own right. Pointer-valued nominal
// fields prove that a pointee relationship is not mistaken for by-value
// nominal containment.
//
#[test]
fn reachable_raw_and_recursive_pointer_values_publish_distinct_closed_types() {
    let source = "import C\n\
                  import POSIX\n\
                  struct PointerBox {\n\
                      let raw: C.RawPtr\n\
                      let raw_pointee: C.Ptr<C.RawPtr>\n\
                      let size: C.Ptr<C.Size>\n\
                      let nested_integer: C.Ptr<C.Ptr<C.Int>>\n\
                      let nested_posix: C.Ptr<C.Ptr<POSIX.SSize>>\n\
                  }\n\
                  func keep(value: PointerBox) -> PointerBox { return value }\n";
    let first = lower_checked_program(&check_target_program(source, TargetModules::CAndPOSIX))
        .expect("generic LIR should preserve pointer-shaped runtime fields");
    let first = monomorphize_lir(&first)
        .expect("the complete authenticated target-pointer subset should publish");

    let [definition] = first.struct_definitions() else {
        panic!("PointerBox should publish one nominal definition")
    };
    let [raw, raw_pointee, size, nested_integer, nested_posix] = definition.fields() else {
        panic!("PointerBox should retain its five pointer-shaped fields")
    };
    assert_eq!(
        raw.type_(),
        MonomorphicLIRType::TargetPointer(MonomorphicLIRTargetPointerType::CRawPointer),
    );
    assert_c_pointer_type(
        raw_pointee.type_(),
        1,
        MonomorphicLIRCPointerBaseType::CRawPointer,
        "C.Ptr<C.RawPtr>",
    );
    assert_c_pointer_type(
        size.type_(),
        1,
        MonomorphicLIRCPointerBaseType::TargetInteger(MonomorphicLIRTargetIntegerType::CSize),
        "C.Ptr<C.Size>",
    );
    assert_c_pointer_type(
        nested_integer.type_(),
        2,
        MonomorphicLIRCPointerBaseType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt),
        "C.Ptr<C.Ptr<C.Int>>",
    );
    assert_c_pointer_type(
        nested_posix.type_(),
        2,
        MonomorphicLIRCPointerBaseType::TargetInteger(MonomorphicLIRTargetIntegerType::POSIXSSize),
        "C.Ptr<C.Ptr<POSIX.SSize>>",
    );

    let keep = monomorphic_function_named(&first, "keep");
    let [parameter] = keep.parameters() else {
        panic!("keep should retain one nominal parameter")
    };
    assert_eq!(parameter.type_(), definition.type_());
    assert_eq!(keep.return_type(), definition.type_());

    let first_dump = dump_monomorphic_lir(&first);
    for name in [
        "C.RawPtr",
        "C.Ptr<C.RawPtr>",
        "C.Ptr<C.Size>",
        "C.Ptr<C.Ptr<C.Int>>",
        "C.Ptr<C.Ptr<POSIX.SSize>>",
    ] {
        assert!(first_dump.contains(name), "missing `{name}`:\n{first_dump}");
    }
    let second = lower_checked_program(&check_target_program(source, TargetModules::CAndPOSIX))
        .expect("an independent pointer-shaped program should lower");
    let second =
        monomorphize_lir(&second).expect("an independent pointer-shaped program should publish");
    assert_eq!(
        first_dump,
        dump_monomorphic_lir(&second),
        "closed structural pointer types must not expose plan or program-owner IDs",
    );
}

// A target operation is neither a Lace function nor a kernel intrinsic. Its
// call identity resolves the authenticated target inventory directly, while
// the ordinary call instruction retains its evaluated logical operands.
// Planning and sealing publish that bodyless operation without dispatching
// again from the written `equal` spelling.
//
#[test]
fn a_reachable_compiler_operation_seals_as_an_authenticated_bodyless_callable() {
    let source = "import C\n\
         func main() -> Int32 {\n\
             let _ = C.equal(left: 0, right: 0)\n\
             return 0\n\
         }\n";
    let lowered = lower_checked_program(&check_target_program(source, TargetModules::C))
        .expect("generic LIR should retain an authenticated target-operation call");
    let operation = lowered
        .compiler_operation_declarations()
        .iter()
        .find(|operation| {
            operation.kind()
                == GenericLIRCompilerOperationKind::Target(
                    lace_ir::GenericLIRTargetOperationKind::CEqual,
                )
        })
        .expect("the C environment should contribute C.equal");
    let main = function_named(&lowered, "main");
    let [left, right, call, _zero] = main.blocks()[0].instructions() else {
        panic!("main should evaluate two operands before the target-operation call");
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::CompilerOperation(callable),
        arguments,
        authorization,
    } = call.kind()
    else {
        panic!("C.equal should retain the distinct target-operation identity");
    };

    assert_eq!(*callable, operation.id());
    assert_eq!(
        lowered
            .compiler_operation_declaration(*callable)
            .expect("the call identity should resolve in its owning target inventory"),
        operation,
    );
    assert_eq!(arguments, &[left.result(), right.result()]);
    assert_eq!(*authorization, LIRCallAuthorization::Unmarked);
    assert_builtin_type(&lowered, call.result_type(), GenericLIRBuiltinType::Bool);
    assert!(dump_lir_program(&lowered).contains("call compiler operation C.equal(%0, %1) : Bool"));

    let plan = plan_monomorphic_specializations(&lowered)
        .expect("the authenticated scalar target operation should form a complete plan");
    let [planned_operation] = plan.compiler_operations() else {
        panic!("the reachable call should publish exactly one target operation")
    };
    assert!(plan.foreign_functions().is_empty());
    let [planned_main] = plan.instances() else {
        panic!("C.equal must not reserve a function instance or root")
    };
    let [planned_call] = planned_main.calls() else {
        panic!("main should retain its one target-operation call edge")
    };
    assert!(matches!(
        planned_call.target(),
        PlannedCallable::CompilerOperation(target) if target == planned_operation.id()
    ));

    let specialized = dump_type_specialized_lir(&lowered, &plan);
    assert!(specialized.contains("compiler_operation C.equal"));
    assert!(specialized.contains("call compiler_operation"));
    assert!(!specialized.contains("function equal"));

    let sealed = monomorphize_lir(&lowered)
        .expect("the authenticated operation should cross monomorphic publication");
    let [sealed_operation] = sealed.compiler_operations() else {
        panic!("the sealed program should publish exactly one target operation")
    };
    assert!(sealed.foreign_functions().is_empty());
    assert_eq!(
        sealed_operation.kind().qualified_name(),
        "C.equal",
        "the closed authenticated kind, not source-name lookup, identifies the operation",
    );
    let [left, right] = sealed_operation.parameters() else {
        panic!("C.equal should retain two logical parameters")
    };
    let c_int = MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt);
    assert_eq!(left.external_label(), Some("left"));
    assert_eq!(right.external_label(), Some("right"));
    assert_eq!(left.type_(), c_int);
    assert_eq!(right.type_(), c_int);
    assert_eq!(sealed_operation.result_type(), MonomorphicLIRType::Bool);
    assert_eq!(sealed_operation.effects(), LIRCallableEffects::SAFE);

    let sealed_main = sealed
        .functions()
        .iter()
        .find(|function| function.display_name() == "main")
        .expect("sealed main should remain present");
    let [left, right, call, _zero] = sealed_main.blocks()[0].instructions() else {
        panic!("sealed main should retain its two operands, call, and return literal")
    };
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::CompilerOperation(target),
        arguments,
        authorization,
    } = call.kind()
    else {
        panic!("the sealed call should name the target-operation inventory")
    };
    assert_eq!(*target, sealed_operation.id());
    assert_eq!(arguments, &[left.result(), right.result()]);
    assert_eq!(*authorization, LIRCallAuthorization::Unmarked);
    assert_eq!(call.result_type(), MonomorphicLIRType::Bool);
    let dump = dump_monomorphic_lir(&sealed);
    assert!(dump.contains("compiler_operation C.equal"));
    assert!(!dump.contains("function equal"));
}

fn assert_target_carrier_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRTargetCarrier,
) {
    assert_target_carrier_term(program, type_.term(), expected);
}

fn assert_target_carrier_term(
    program: &GenericLIRProgram,
    term: lace_ir::GenericLIRCompileTimeTermID,
    expected: GenericLIRTargetCarrier,
) {
    let term = program
        .term(term)
        .expect("a structural target-carrier term should belong to its program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(
            GenericLIRConcreteValue::TargetCarrierType(actual)
        ) if *actual == expected
    ));
}

fn assert_target_pointer_term(
    program: &GenericLIRProgram,
    term: lace_ir::GenericLIRCompileTimeTermID,
) -> GenericLIRType {
    let term = program
        .term(term)
        .expect("a structural target-pointer term should belong to its program");
    let GenericLIRCompileTimeTermKind::TargetPointerType {
        constructor,
        pointee,
    } = term.kind()
    else {
        panic!("expected a structural C.Ptr term, found {:?}", term.kind());
    };
    let declaration = program
        .target_pointer_constructor_declaration(*constructor)
        .expect("a pointer term's constructor should resolve in the same program");
    assert_eq!(
        declaration.kind(),
        GenericLIRTargetPointerConstructorKind::CPtr,
    );
    *pointee
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(type_.term())
        .expect("a built-in type term should belong to its program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn only_call_type_argument(
    program: &GenericLIRProgram,
    caller_name: &str,
) -> lace_ir::GenericLIRCompileTimeTermID {
    let caller = function_named(program, caller_name);
    let [instruction] = caller.blocks()[0].instructions() else {
        panic!("`{caller_name}` should retain exactly one generic call");
    };
    let GenericLIRInstructionKind::Call { callable, .. } = instruction.kind() else {
        panic!("`{caller_name}` should lower its return expression as a call");
    };
    let lace_ir::GenericLIRCallableReference::Function(target) = callable else {
        panic!("`{caller_name}` should call the ordinary token function");
    };
    let environment = program
        .environment(target.environment())
        .expect("the token call's substitution environment should resolve");
    let lace_ir::GenericLIRSubstitutionEnvironmentKind::Frame { arguments, .. } =
        environment.kind()
    else {
        panic!("the token call should carry one explicit generic frame");
    };
    let [argument] = arguments.as_slice() else {
        panic!("the token call should carry exactly one type argument");
    };
    *argument
}

fn specialized_token_linkages(program: &GenericLIRProgram) -> Vec<String> {
    let monomorphic = monomorphize_lir(program)
        .expect("compile-time-only pointer arguments need no runtime pointer representation");
    let mut linkages = monomorphic
        .functions()
        .iter()
        .filter(|function| function.display_name() == "token")
        .map(|function| function.linkage_name().to_owned())
        .collect::<Vec<_>>();
    linkages.sort();
    linkages
}

fn assert_c_pointer_type(
    type_: MonomorphicLIRType,
    expected_application_count: usize,
    expected_base_type: MonomorphicLIRCPointerBaseType,
    expected_qualified_name: &str,
) {
    let MonomorphicLIRType::TargetPointer(MonomorphicLIRTargetPointerType::CPtr(pointer)) = type_
    else {
        panic!("expected a closed C.Ptr type, found {type_:#?}")
    };
    assert_eq!(
        pointer.constructor_application_count().get(),
        expected_application_count,
    );
    assert_eq!(pointer.base_type(), expected_base_type);
    assert_eq!(pointer.qualified_name(), expected_qualified_name);
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program lace_ir::MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == expected_name)
        .unwrap_or_else(|| panic!("expected a monomorphic function named `{expected_name}`"))
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("expected a generic-LIR function named `{expected_name}`"))
}
