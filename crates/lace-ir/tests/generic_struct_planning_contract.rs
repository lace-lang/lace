//! Reachable closed-instance planning for generic nominal structs.
//!
//! Generic LIR keeps one binder-bearing source template. Native planning then
//! closes only the nominal applications used by reachable runtime types and
//! fields. The closed canonical application joins the source template in the
//! instance key: equal applications share one instance, swapped or otherwise
//! different applications remain distinct, and transitive fields reserve their
//! own exact instances.
//!
//! Finite layout is also a property of reachable closed instances rather than
//! dormant source templates. Planning follows by-value fields through tuple
//! structure while tracking the active source-template lineage. Re-entering an
//! active template diagnoses the requesting source field, including when
//! substitution changes the canonical application at each step. Opaque target
//! pointers terminate containment, and target carriers create neither foreign
//! declarations nor external-symbol inventory.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;
#[path = "support/target_program.rs"]
mod target_program;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    CanonicalSpecializationTermKind, CanonicalSpecializationValue, GenericLIRBuiltinType,
    GenericLIRDeclarationKind, GenericLIRProgram, MonomorphizationPlan, PlannedStructInstance,
};
use lace_sema::{check_module, CheckedProgram};
use target_program::{check_target_program, TargetModules};

#[test]
fn equal_pair_applications_deduplicate_while_swapped_arguments_remain_distinct() {
    let lir = lower(
        "struct Pair<First, Second> {\n\
             let first: First\n\
             let second: Second\n\
         }\n\
         func use(\n\
             first: Pair<Int32, Bool>,\n\
             repeated: Pair<Int32, Bool>,\n\
             swapped: Pair<Bool, Int32>\n\
         ) -> Unit { return () }\n",
    );
    let plan = plan(&lir);
    let pair = struct_named(&lir, "Pair");
    let instances = instances_for(&plan, pair.id());

    assert_eq!(
        instances.len(),
        2,
        "two equal uses share one Pair instance while swapped arguments reserve another",
    );
    assert_ne!(instances[0].key().type_(), instances[1].key().type_());
    let mut saw_forward = false;
    let mut saw_swapped = false;
    for instance in instances {
        let term = plan
            .term(instance.key().type_())
            .expect("a planned Pair key should resolve");
        let CanonicalSpecializationTermKind::Specialization { arguments, .. } = term.kind() else {
            panic!("a planned Pair key should retain its closed application");
        };
        let [first_argument, second_argument] = arguments.as_slice() else {
            panic!("a planned Pair key should retain both type arguments");
        };
        let [first_field, second_field] = instance.fields() else {
            panic!("a planned Pair instance should close both fields");
        };
        assert_eq!(
            (first_field.type_(), second_field.type_()),
            (*first_argument, *second_argument),
            "each Pair instance should close its fields in source binder order",
        );
        saw_forward |= is_builtin(&plan, first_field.type_(), GenericLIRBuiltinType::Int32)
            && is_builtin(&plan, second_field.type_(), GenericLIRBuiltinType::Bool);
        saw_swapped |= is_builtin(&plan, first_field.type_(), GenericLIRBuiltinType::Bool)
            && is_builtin(&plan, second_field.type_(), GenericLIRBuiltinType::Int32);
    }
    assert!(saw_forward && saw_swapped);
}

#[test]
fn a_function_binder_closes_through_the_nested_struct_telescope() {
    let lir = lower(
        "struct Pair<First, Second> {\n\
             let first: First\n\
             let second: Second\n\
         }\n\
         func project<Outer>(value: Pair<Outer, Bool>) -> Outer {\n\
             return value.first\n\
         }\n\
         func use(value: Pair<Int32, Bool>) -> Int32 {\n\
             return project<Int32>(value)\n\
         }\n",
    );
    let plan = plan(&lir);
    let pair = struct_named(&lir, "Pair");
    let pair_instances = instances_for(&plan, pair.id());
    let [instance] = pair_instances.as_slice() else {
        panic!("the layered function and struct binders should close to one Pair instance");
    };
    let [first, second] = instance.fields() else {
        panic!("Pair should retain both closed fields");
    };

    assert_builtin(&plan, first.type_(), lace_ir::GenericLIRBuiltinType::Int32);
    assert_builtin(&plan, second.type_(), lace_ir::GenericLIRBuiltinType::Bool);
}

#[test]
fn nested_nominal_and_tuple_fields_close_transitively() {
    let lir = lower(
        "struct Box<Value> { let value: Value }\n\
         struct Holder<Value> {\n\
             let payload: Tuple<Box<Value>, Box<Tuple<Value, Unit>>>\n\
         }\n\
         func consume(value: Holder<Int32>) -> Unit { return () }\n",
    );
    let plan = plan(&lir);
    let holder = struct_named(&lir, "Holder");
    let box_ = struct_named(&lir, "Box");

    assert_eq!(instances_for(&plan, holder.id()).len(), 1);
    assert_eq!(
        instances_for(&plan, box_.id()).len(),
        2,
        "Box<Int32> and Box<Tuple<Int32, Unit>> are distinct transitive instances",
    );
    assert_eq!(
        plan.struct_instances().len(),
        3,
        "only the reachable Holder and its two Box children enter the plan",
    );
}

#[test]
fn unused_recursive_templates_are_inert() {
    let lir = lower(
        "struct Direct<Value> { let next: Direct<Value> }\n\
         struct Left<Value> { let right: Right<Value> }\n\
         struct Right<Value> { let left: Left<Value> }\n\
         struct Expanding<Value> {\n\
             let next: Expanding<Tuple<Value, Unit>>\n\
         }\n\
         func main() -> Int32 { return 0 }\n",
    );
    let plan = plan(&lir);

    assert!(
        plan.struct_instances().is_empty(),
        "dormant recursive templates are neither roots nor runtime layouts",
    );
}

#[test]
fn shared_sibling_fields_reuse_one_nested_instance() {
    let lir = lower(
        "struct Leaf<Value> { let value: Value }\n\
         struct Fork<Value> {\n\
             let left: Leaf<Value>\n\
             let right: Leaf<Value>\n\
         }\n\
         func consume(value: Fork<Int32>) -> Unit { return () }\n",
    );
    let plan = plan(&lir);
    let leaf = struct_named(&lir, "Leaf");

    assert_eq!(
        instances_for(&plan, leaf.id()).len(),
        1,
        "equal sibling applications share one planned Leaf instance",
    );
}

#[test]
fn target_carriers_and_pointer_pointees_are_internal_non_containment_leaves() {
    let checked = check_target_program(
        "import C\n\
         struct Cell<Value> {\n\
             let value: Value\n\
             let pointer: C.Ptr<C.Ptr<C.Int>>\n\
         }\n\
         func read(cell: Cell<C.Int>) -> C.Int { return cell.value }\n",
        TargetModules::C,
    );
    let lir = lower_checked_program(&checked)
        .expect("a target-carrier generic struct should publish Generic LIR");
    let plan = plan(&lir);
    let cell = struct_named(&lir, "Cell");

    assert_eq!(instances_for(&plan, cell.id()).len(), 1);
    assert_eq!(plan.struct_instances().len(), 1);
    assert!(lir.foreign_function_declarations().is_empty());
    assert!(plan.foreign_functions().is_empty());
    assert!(plan.foreign_symbol_contracts().is_empty());
}

#[test]
fn direct_mutual_and_expanding_cycles_are_deterministic_and_field_anchored() {
    struct Case {
        source: &'static str,
        annotation: &'static str,
    }
    let cases = [
        Case {
            source: "struct Direct<Value> { let next: Direct<Value> }\n\
                     func consume(value: Direct<Int32>) -> Unit { return () }\n",
            annotation: ": Direct<Value>",
        },
        Case {
            source: "struct Left<Value> { let right: Right<Value> }\n\
                     struct Right<Value> { let left: Left<Value> }\n\
                     func consume(value: Left<Int32>) -> Unit { return () }\n",
            annotation: ": Left<Value>",
        },
        Case {
            source: "struct Expanding<Value> {\n\
                         let next: Expanding<Tuple<Value, Unit>>\n\
                     }\n\
                     func consume(value: Expanding<Int32>) -> Unit { return () }\n",
            annotation: ": Expanding<Tuple<Value, Unit>>",
        },
        Case {
            source: "struct TupleCycle<Value> {\n\
                         let next: Tuple<Unit, TupleCycle<Value>>\n\
                     }\n\
                     func consume(value: TupleCycle<Int32>) -> Unit { return () }\n",
            annotation: ": Tuple<Unit, TupleCycle<Value>>",
        },
    ];

    for case in cases {
        let lir = lower(case.source);
        let error = plan_monomorphic_specializations(&lir)
            .expect_err("a reachable by-value recursive lineage is not finite");
        let [diagnostic] = error.diagnostics() else {
            panic!(
                "one recursive lineage should produce one focused diagnostic: {:#?}",
                error.diagnostics()
            );
        };

        assert_eq!(
            diagnostic.message(),
            "recursive by-value struct containment after specialization",
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this field re-enters an active struct template by value",
        );
        let span = diagnostic.primary().span();
        assert_eq!(
            &case.source[span.start().offset()..span.end().offset()],
            case.annotation,
            "the requesting field annotation should own the diagnostic",
        );
    }
}

#[test]
fn tuple_nested_unsupported_runtime_types_keep_the_source_field_annotation() {
    let source = "struct Cell<Value> { let payload: Tuple<Unit, Value> }\n\
                  func consume(value: Cell<Int>) -> Unit { return () }\n";
    let lir = lower(source);
    let error = plan_monomorphic_specializations(&lir)
        .expect_err("the reachable closed field contains unsupported runtime Int");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one unsupported field should produce one diagnostic: {:#?}",
            error.diagnostics()
        );
    };

    assert_eq!(
        diagnostic.message(),
        "native specialization cannot represent a reachable struct field type",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this field closes to a runtime type outside the current native subset",
    );
    let span = diagnostic.primary().span();
    assert_eq!(
        &source[span.start().offset()..span.end().offset()],
        ": Tuple<Unit, Value>",
    );
}

#[test]
fn constrained_concrete_generic_structs_remain_a_typed_capability_boundary() {
    let module = StandardKernelModule::parse(
        file!(),
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         struct Box<Value: Marker> { let value: Value }\n\
         func consume(value: Box<Int32>) -> Unit { return () }\n",
    );
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("constrained concrete struct evidence remains unsupported");
    let [diagnostic] = error.diagnostics() else {
        panic!("one constrained application should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "constrained generic struct `Box` cannot be applied in this prototype yet",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "generic struct conformance evidence is not resolved here yet",
    );
}

#[test]
fn planning_succeeds_before_the_explicit_monomorphic_publication_boundary() {
    let lir = lower(
        "struct Box<Value> { let value: Value }\n\
         func consume(value: Box<Int32>) -> Unit { return () }\n",
    );

    let plan = plan(&lir);
    assert_eq!(plan.struct_instances().len(), 1);

    let error = monomorphize_lir(&lir)
        .expect_err("type-specialized and monomorphic publication belong to increment 3");
    assert_eq!(
        error.diagnostics()[0].message(),
        "monomorphic LIR cannot represent this logical runtime type",
    );
}

#[test]
fn direct_non_generic_struct_planning_remains_unchanged() {
    let lir = lower(
        "struct Direct {\n\
             let first: Int32\n\
             let second: Bool\n\
         }\n\
         func consume(value: Direct) -> Unit { return () }\n",
    );
    let plan = plan(&lir);
    let direct = struct_named(&lir, "Direct");
    let instances = instances_for(&plan, direct.id());
    let [instance] = instances.as_slice() else {
        panic!("a reachable direct struct should retain one planned instance");
    };
    let key = plan
        .term(instance.key().type_())
        .expect("a direct planned key should resolve");
    assert!(matches!(
        key.kind(),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::NominalStructType(source)
        ) if *source == direct.id()
    ));
    let [first, second] = instance.fields() else {
        panic!("the direct struct should retain both closed fields");
    };
    assert_builtin(&plan, first.type_(), GenericLIRBuiltinType::Int32);
    assert_builtin(&plan, second.type_(), GenericLIRBuiltinType::Bool);
}

fn assert_builtin(
    plan: &MonomorphizationPlan,
    type_: lace_ir::CanonicalSpecializationTermID,
    expected: lace_ir::GenericLIRBuiltinType,
) {
    let term = plan
        .term(type_)
        .expect("a closed built-in type should resolve");
    assert!(matches!(
        term.kind(),
        CanonicalSpecializationTermKind::Concrete(
            CanonicalSpecializationValue::BuiltinType(actual)
        ) if *actual == expected
    ));
}

fn is_builtin(
    plan: &MonomorphizationPlan,
    type_: lace_ir::CanonicalSpecializationTermID,
    expected: lace_ir::GenericLIRBuiltinType,
) -> bool {
    plan.term(type_).is_some_and(|term| {
        matches!(
            term.kind(),
            CanonicalSpecializationTermKind::Concrete(
                CanonicalSpecializationValue::BuiltinType(actual)
            ) if *actual == expected
        )
    })
}

fn instances_for(
    plan: &MonomorphizationPlan,
    source: lace_ir::GenericLIRStructID,
) -> Vec<&PlannedStructInstance> {
    plan.struct_instances()
        .iter()
        .filter(|instance| instance.key().source() == source)
        .collect()
}

fn struct_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program lace_ir::GenericLIRStructDefinition {
    program
        .struct_definitions()
        .iter()
        .find(|definition| {
            let declaration = program
                .declaration(definition.declaration())
                .expect("a struct definition should retain its declaration");
            assert!(matches!(
                declaration.kind(),
                GenericLIRDeclarationKind::Struct(id) if id == definition.id()
            ));
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("generic LIR should contain struct `{expected_name}`"))
}

fn plan(program: &GenericLIRProgram) -> MonomorphizationPlan {
    plan_monomorphic_specializations(program)
        .expect("the contract source should have a finite closed-instance plan")
}

fn lower(text: &str) -> GenericLIRProgram {
    lower_checked_program(&checked_program(text))
        .expect("the generic struct planning fixture should publish Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic struct planning fixture should pass semantic analysis")
}
