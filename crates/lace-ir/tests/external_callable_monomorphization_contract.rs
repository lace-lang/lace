//! Public contracts for bodyless callables in sealed monomorphic LIR.
//!
//! Generic LIR owns complete checked metadata for every foreign declaration and
//! authenticated target operation, including declarations that are never used.
//! Native consumers need a different view: only reachable callables, each with
//! a fresh owner-qualified identity, a closed logical signature, and no
//! fictitious Lace body. Foreign declarations additionally retain the checked
//! ordinal ABI map and share one canonical exact-symbol contract when their ABI
//! compatibility views are equal. Opaque pointer callables preserve their raw
//! or recursively typed logical signatures even though every admitted pointer
//! maps to the selected target's one C pointer ABI layout.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;
#[path = "support/target_program.rs"]
mod target_program;

use lace_ir::{
    dump_monomorphic_lir, dump_type_specialized_lir, lower_checked_program, monomorphize_lir,
    plan_monomorphic_specializations, GenericLIRProgram, LIRCallAuthorization, LIRForeignABIResult,
    LIRForeignABIValueType, MonomorphicLIRCPointerBaseType, MonomorphicLIRCallable,
    MonomorphicLIRCompilerOperationKind, MonomorphicLIRExternalCallable,
    MonomorphicLIRInstructionKind, MonomorphicLIRProgram, MonomorphicLIRTargetIntegerType,
    MonomorphicLIRTargetPointerType, MonomorphicLIRType, PlannedExternalCallable,
};
use lace_target::{resolve_target, ForeignCallingConvention, Target};
use target_program::{check_target_program, TargetModules};

const METADATA_SOURCE: &str = "import C\n\
     foreign(\"\\u{43}\", symbol: \"exchange_\\u{e9}\") unsafe func exchange(\
         first leading: Unit,\
         in value: C.Int,\
         last trailing: Unit\
     ) -> C.Int;\n\
     func invoke(value: C.Int) -> C.Int {\n\
         return unsafe exchange(first: (), in: value, last: ())\n\
     }\n";

// This test intentionally compares the generic and sealed records field by
// field. The monomorphic record must own closed types and identities, but it
// must copy checked source/linkage evidence rather than attempting to infer it
// again from a name, Rust type, or eventual LLVM type.
#[test]
fn reachable_foreign_metadata_seals_losslessly_with_a_closed_logical_signature() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower(METADATA_SOURCE);
    let [source] = generic.foreign_function_declarations() else {
        panic!("the generic fixture should retain one foreign declaration")
    };
    let plan = plan_monomorphic_specializations(&generic)
        .expect("the scalar foreign call should form a complete plan");
    let specialized = dump_type_specialized_lir(&generic, &plan);
    assert!(specialized.contains("foreign exchange"));
    assert!(specialized.contains("unsafe call foreign"));
    assert!(!specialized.contains("function exchange"));

    let sealed = monomorphize_lir(&generic).expect("the scalar foreign call should seal");
    let [foreign] = sealed.foreign_functions() else {
        panic!("the sealed program should publish one reachable foreign function")
    };
    assert_eq!(foreign.display_name(), "exchange");
    assert_eq!(foreign.code_block_index(), source.code_block_index());
    assert_eq!(foreign.declaration_span(), source.declaration_span());
    assert_eq!(foreign.name_span(), source.name_span());
    assert_eq!(foreign.signature_span(), source.signature_span());
    assert_eq!(foreign.terminator_span(), source.terminator_span());

    let unit = MonomorphicLIRType::Unit;
    let c_int = MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt);
    let parameters = foreign.parameters();
    assert_eq!(parameters.len(), 3);
    assert_eq!(
        parameters
            .iter()
            .map(|parameter| (
                parameter.logical_ordinal(),
                parameter.external_label(),
                parameter.internal_name(),
                parameter
                    .type_()
                    .value_type()
                    .expect("the scalar fixture has only ordinary value parameters"),
            ))
            .collect::<Vec<_>>(),
        [
            (0, Some("first"), "leading", unit),
            (1, Some("in"), "value", c_int),
            (2, Some("last"), "trailing", unit),
        ],
    );
    let logical = foreign.signature();
    assert_eq!(
        logical
            .parameters()
            .iter()
            .map(|parameter| {
                (
                    parameter.external_label(),
                    parameter
                        .type_()
                        .value_type()
                        .expect("the scalar fixture has only ordinary value parameters"),
                )
            })
            .collect::<Vec<_>>(),
        [
            (Some("first"), unit),
            (Some("in"), c_int),
            (Some("last"), unit),
        ],
    );
    assert!(logical.effects().requires_unsafe_authorization());
    assert_eq!(logical.result_type(), c_int);

    let target = sealed.target_description();
    let c_abi = target
        .c_abi()
        .expect("the guarded target should publish C ABI facts");
    let lowering = foreign.abi_lowering_signature();
    let [slot] = lowering.parameters() else {
        panic!("only the logical C.Int parameter should materialize at the ABI")
    };
    assert_eq!(slot.logical_parameter_ordinal(), 1);
    assert_eq!(
        slot.abi_type(),
        LIRForeignABIValueType::Integer(c_abi.int()),
    );
    assert_eq!(
        lowering.result(),
        LIRForeignABIResult::Direct(LIRForeignABIValueType::Integer(c_abi.int())),
    );

    let symbol = sealed
        .foreign_symbol_contract(foreign.linkage().symbol_contract())
        .expect("the linkage should resolve its canonical same-program symbol contract");
    assert_eq!(symbol.symbol().as_bytes(), b"exchange_\xc3\xa9");
    assert_eq!(symbol.target_description(), sealed.target_description());
    assert_eq!(symbol.calling_convention(), ForeignCallingConvention::C,);
    assert_eq!(
        symbol.compatibility_signature().parameter_types(),
        [LIRForeignABIValueType::Integer(c_abi.int())],
    );
    assert_eq!(symbol.compatibility_signature().result(), lowering.result(),);

    let invoke = function_named(&sealed, "invoke");
    let [_leading, _trailing, call] = invoke.blocks()[0].instructions() else {
        panic!("invoke should retain its two Unit operands and foreign call")
    };
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::ForeignFunction(target),
        arguments,
        authorization,
    } = call.kind()
    else {
        panic!("the sealed instruction should call the foreign inventory")
    };
    assert_eq!(*target, foreign.id());
    assert_eq!(
        arguments.len(),
        3,
        "ABI erasure must not rewrite logical SSA"
    );
    assert!(matches!(
        authorization,
        LIRCallAuthorization::ExplicitUnsafe { .. }
    ));
    assert_eq!(call.result_type(), c_int);
}

const SAME_SYMBOL_SOURCE: &str = "import C\n\
     foreign(\"C\", symbol: \"shared_\\u{e9}\") unsafe func first(\
         before ignored_before: Unit,\
         value item: C.Int,\
         after ignored_after: Unit\
     );\n\
     foreign(\"\\u{43}\", symbol: \"shared_é\") unsafe func second(\
         in item: C.Int\
     ) -> Unit;\n\
     func invoke(value: C.Int) -> Unit {\n\
         unsafe second(in: value)\n\
         return unsafe first(before: (), value: value, after: ())\n\
     }\n";

// Equal symbol contracts authorize one eventual LLVM declaration; they never
// erase distinct Lace callable identities or their logical Unit/label shapes.
#[test]
fn compatible_same_symbol_callables_remain_distinct_but_share_one_contract() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let first_generic = lower(SAME_SYMBOL_SOURCE);
    let first_plan = plan_monomorphic_specializations(&first_generic)
        .expect("both compatible callables should plan");
    assert_eq!(
        first_plan
            .foreign_functions()
            .iter()
            .map(|foreign| foreign.display_name())
            .collect::<Vec<_>>(),
        ["second", "first"],
        "typed inventory follows first reachability rather than declaration order",
    );
    let first = monomorphize_lir(&first_generic).expect("both compatible calls should seal");
    let [second, first_foreign] = first.foreign_functions() else {
        panic!("the sealed program should retain two reachable Lace declarations")
    };
    assert_eq!(second.display_name(), "second");
    assert_eq!(first_foreign.display_name(), "first");
    assert_ne!(second.id(), first_foreign.id());
    assert_ne!(second.signature(), first_foreign.signature());
    assert_eq!(
        second.linkage().symbol_contract(),
        first_foreign.linkage().symbol_contract(),
    );
    let [contract] = first.reachable_foreign_symbol_contracts() else {
        panic!("equal exact-symbol contracts should be canonicalized once")
    };
    assert_eq!(contract.symbol().as_bytes(), b"shared_\xc3\xa9");

    let second_generic = lower(SAME_SYMBOL_SOURCE);
    let second_plan = plan_monomorphic_specializations(&second_generic)
        .expect("an independent copy should plan deterministically");
    let second_program =
        monomorphize_lir(&second_generic).expect("an independent copy should seal");
    assert_eq!(
        dump_type_specialized_lir(&first_generic, &first_plan),
        dump_type_specialized_lir(&second_generic, &second_plan),
    );
    assert_eq!(
        dump_monomorphic_lir(&first),
        dump_monomorphic_lir(&second_program),
    );

    assert!(second_program.foreign_function(second.id()).is_none());
    assert!(second_program
        .foreign_function(first_foreign.id())
        .is_none());
    assert!(second_program
        .foreign_symbol_contract(contract.id())
        .is_none());
}

const MIXED_EXTERNAL_SOURCE: &str = "import C\n\
     foreign(\"C\", symbol: \"observe\") unsafe func observe(in value: C.Int);\n\
     func invoke(value: C.Int) -> Bool {\n\
         let _ = unsafe observe(in: value)\n\
         return C.equal(left: value, right: value)\n\
     }\n";

// The cross-kind ledger is a semantic observation surface, not a concatenation
// of the two typed arenas. Its enum excludes ordinary functions and kernel
// intrinsics, while its order follows the one source-reachability traversal.
#[test]
fn mixed_external_ledger_preserves_global_first_reachability() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let generic = lower(MIXED_EXTERNAL_SOURCE);
    let plan = plan_monomorphic_specializations(&generic)
        .expect("the mixed scalar external calls should form a complete plan");
    let [PlannedExternalCallable::ForeignFunction(foreign), PlannedExternalCallable::CompilerOperation(operation)] =
        plan.external_callables()
    else {
        panic!("the plan should retain foreign then target first-reachability order")
    };
    assert_eq!(
        plan.foreign_function(*foreign)
            .expect("the ledger's foreign identity should resolve")
            .display_name(),
        "observe",
    );
    assert_eq!(
        plan.compiler_operation(*operation)
            .expect("the ledger's target identity should resolve")
            .source(),
        generic.compiler_operation_declarations()[0].id(),
    );

    let sealed = monomorphize_lir(&generic).expect("the mixed scalar calls should seal");
    let [MonomorphicLIRExternalCallable::ForeignFunction(foreign), MonomorphicLIRExternalCallable::CompilerOperation(operation)] =
        sealed.reachable_external_callables()
    else {
        panic!("the sealed program should retain the planner's global external order")
    };
    assert_eq!(
        sealed
            .foreign_function(*foreign)
            .expect("the sealed ledger's foreign identity should resolve")
            .display_name(),
        "observe",
    );
    assert_eq!(
        sealed
            .compiler_operation(*operation)
            .expect("the sealed ledger's target identity should resolve")
            .kind(),
        MonomorphicLIRCompilerOperationKind::Target(
            lace_ir::MonomorphicLIRTargetOperationKind::CEqual,
        ),
    );
}

// Pointer publication keeps two views deliberately separate. Logical callable
// signatures distinguish raw, typed, and nested typed pointers. The checked
// ABI projection maps all three to the target's one pointer layout, without
// changing their Lace type equality or retaining specialization-plan IDs.
//
#[test]
fn reachable_pointer_foreign_calls_publish_distinct_logical_and_shared_abi_shapes() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "import C\n\
         foreign(\"C\", symbol: \"round_trip_raw\")\n\
         unsafe func round_trip_raw(value: C.RawPtr) -> C.RawPtr;\n\
         foreign(\"C\", symbol: \"round_trip_raw_pointee\")\n\
         unsafe func round_trip_raw_pointee(value: C.Ptr<C.RawPtr>) -> C.Ptr<C.RawPtr>;\n\
         foreign(\"C\", symbol: \"round_trip_nested\")\n\
         unsafe func round_trip_nested(\n\
             value: C.Ptr<C.Ptr<C.Int>>\n\
         ) -> C.Ptr<C.Ptr<C.Int>>;\n\
         func invoke_raw(value: C.RawPtr) -> C.RawPtr {\n\
             return unsafe round_trip_raw(value)\n\
         }\n\
         func invoke_raw_pointee(value: C.Ptr<C.RawPtr>) -> C.Ptr<C.RawPtr> {\n\
             return unsafe round_trip_raw_pointee(value)\n\
         }\n\
         func invoke_nested(\n\
             value: C.Ptr<C.Ptr<C.Int>>\n\
         ) -> C.Ptr<C.Ptr<C.Int>> {\n\
             return unsafe round_trip_nested(value)\n\
         }\n";
    let generic = lower(source);
    let plan = plan_monomorphic_specializations(&generic)
        .expect("planning should preserve pointer-shaped signatures losslessly");
    assert_eq!(plan.foreign_functions().len(), 3);
    let sealed = monomorphize_lir(&generic)
        .expect("raw and recursive target-pointer calls should publish atomically");
    let [raw, raw_pointee, nested] = sealed.foreign_functions() else {
        panic!("the sealed program should retain three pointer callables")
    };

    let raw_type = raw.signature().parameters()[0]
        .type_()
        .value_type()
        .expect("the pointer fixture has an ordinary value parameter");
    assert_eq!(
        raw_type,
        MonomorphicLIRType::TargetPointer(MonomorphicLIRTargetPointerType::CRawPointer),
    );
    assert_pointer_foreign_contract(&sealed, raw, raw_type);

    let raw_pointee_type = raw_pointee.signature().parameters()[0]
        .type_()
        .value_type()
        .expect("the pointer fixture has an ordinary value parameter");
    assert_c_pointer_type(
        raw_pointee_type,
        1,
        MonomorphicLIRCPointerBaseType::CRawPointer,
        "C.Ptr<C.RawPtr>",
    );
    assert_pointer_foreign_contract(&sealed, raw_pointee, raw_pointee_type);

    let nested_type = nested.signature().parameters()[0]
        .type_()
        .value_type()
        .expect("the pointer fixture has an ordinary value parameter");
    assert_c_pointer_type(
        nested_type,
        2,
        MonomorphicLIRCPointerBaseType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt),
        "C.Ptr<C.Ptr<C.Int>>",
    );
    assert_pointer_foreign_contract(&sealed, nested, nested_type);

    assert_ne!(raw_type, raw_pointee_type);
    assert_ne!(raw_pointee_type, nested_type);
    let dump = dump_monomorphic_lir(&sealed);
    for name in ["C.RawPtr", "C.Ptr<C.RawPtr>", "C.Ptr<C.Ptr<C.Int>>"] {
        assert!(dump.contains(name), "missing `{name}`:\n{dump}");
    }
}

fn assert_pointer_foreign_contract(
    program: &MonomorphicLIRProgram,
    foreign: &lace_ir::MonomorphicLIRForeignFunction,
    expected_logical_type: MonomorphicLIRType,
) {
    let [parameter] = foreign.signature().parameters() else {
        panic!("a pointer round trip should have one logical parameter")
    };
    assert_eq!(
        parameter
            .type_()
            .value_type()
            .expect("the pointer fixture has an ordinary value parameter"),
        expected_logical_type,
    );
    assert_eq!(foreign.signature().result_type(), expected_logical_type);

    let pointer_layout = program
        .target_description()
        .c_abi()
        .expect("the pointer contract requires selected C ABI facts")
        .pointer();
    let [slot] = foreign.abi_lowering_signature().parameters() else {
        panic!("a pointer round trip should have one ABI parameter")
    };
    assert_eq!(slot.logical_parameter_ordinal(), 0);
    assert_eq!(
        slot.abi_type(),
        LIRForeignABIValueType::Pointer(pointer_layout),
    );
    assert_eq!(
        foreign.abi_lowering_signature().result(),
        LIRForeignABIResult::Direct(LIRForeignABIValueType::Pointer(pointer_layout)),
    );

    let contract = program
        .foreign_symbol_contract(foreign.linkage().symbol_contract())
        .expect("a sealed foreign pointer callable retains its symbol contract");
    assert_eq!(
        contract.compatibility_signature().parameter_types(),
        &[LIRForeignABIValueType::Pointer(pointer_layout)],
    );
    assert_eq!(
        contract.compatibility_signature().result(),
        LIRForeignABIResult::Direct(LIRForeignABIValueType::Pointer(pointer_layout)),
    );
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

fn function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    expected_name: &str,
) -> &'program lace_ir::MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == expected_name)
        .unwrap_or_else(|| panic!("expected monomorphic function `{expected_name}`"))
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn lower(source: &str) -> GenericLIRProgram {
    let checked = check_target_program(source, TargetModules::C);
    lower_checked_program(&checked).expect("the external-callable fixture should lower")
}
