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
    GenericLIRDeclarationKind, GenericLIRProgram, MonomorphicLIRTargetIntegerType,
    MonomorphicLIRTargetPointerType, MonomorphicLIRType, MonomorphizationPlan,
    PlannedStructInstance,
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

    let program =
        monomorphize_lir(&lir).expect("a planned target-carrier struct should publish exactly");
    let read = monomorphic_function_named(&program, "read");
    let [cell_parameter] = read.parameters() else {
        panic!("read should retain its Cell<C.Int> parameter")
    };
    let MonomorphicLIRType::Struct(cell_id) = cell_parameter.type_() else {
        panic!("read should receive the exact planned Cell<C.Int> instance")
    };
    let cell = program
        .struct_definition(cell_id)
        .expect("the reachable Cell<C.Int> identity should resolve");
    let [value, pointer] = cell.fields() else {
        panic!("Cell should retain its two logical fields")
    };
    assert_eq!(
        value.type_(),
        MonomorphicLIRType::TargetInteger(MonomorphicLIRTargetIntegerType::CInt),
    );
    assert!(matches!(
        pointer.type_(),
        MonomorphicLIRType::TargetPointer(MonomorphicLIRTargetPointerType::CPtr(_))
    ));
    assert!(program.foreign_functions().is_empty());
    assert!(program.reachable_foreign_symbol_contracts().is_empty());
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
            "recursive by-value aggregate containment after specialization",
        );
        assert_eq!(
            diagnostic.primary().message(),
            "this runtime-possible aggregate path re-enters an active nominal template by value",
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
fn tuple_nested_int_fields_cross_planning_and_monomorphic_publication() {
    let source = "struct Cell<Value> { let payload: Tuple<Unit, Value> }\n\
                  func consume(value: Cell<Int>) -> Unit { return () }\n";
    let lir = lower(source);
    let plan = plan(&lir);
    let cell = struct_named(&lir, "Cell");
    let instances = instances_for(&plan, cell.id());
    let [instance] = instances.as_slice() else {
        panic!("Cell<Int> should reserve one exact reachable instance")
    };
    assert!(instance.requires_runtime_layout());

    let program = monomorphize_lir(&lir)
        .expect("a tuple containing ordinary Int should cross monomorphic publication");
    let [cell] = program.struct_definitions() else {
        panic!("the reachable Cell<Int> should publish one nominal definition")
    };
    let [payload] = cell.fields() else {
        panic!("Cell<Int> should retain its one tuple-valued field")
    };
    let MonomorphicLIRType::Tuple(tuple) = payload.type_() else {
        panic!("the closed generic field should remain a structural tuple")
    };
    let tuple = program
        .tuple_type(tuple)
        .expect("the published tuple identity should resolve");
    assert_eq!(
        tuple.elements(),
        &[MonomorphicLIRType::Unit, MonomorphicLIRType::Int],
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
fn every_planned_generic_struct_instance_crosses_monomorphic_publication() {
    let lir = lower(
        "struct Pair<First, Second> {\n\
             var first: First\n\
             let second: Second\n\
         }\n\
         struct Marked<Value> {\n\
             let marker: Unit\n\
             let value: Value\n\
         }\n\
         struct Outer<Value> { let child: Inner<Value> }\n\
         struct Inner<Value> { let value: Value }\n\
         struct Tag<Phantom> {}\n\
         func make_forward(first: Int32, second: Bool) -> Pair<Int32, Bool> {\n\
             return Pair<Int32, Bool>(first: first, second: second)\n\
         }\n\
         func make_swapped(first: Bool, second: Int32) -> Pair<Bool, Int32> {\n\
             return Pair<Bool, Int32>(first: first, second: second)\n\
         }\n\
         func relay_forward(value: Pair<Int32, Bool>) -> Pair<Int32, Bool> { return value }\n\
         func relay_swapped(value: Pair<Bool, Int32>) -> Pair<Bool, Int32> { return value }\n\
         func replace_forward(value: Pair<Int32, Bool>, replacement: Int32) -> Pair<Int32, Bool> {\n\
             var copy = value\n\
             copy.first = replacement\n\
             return copy\n\
         }\n\
         func read_swapped(value: Pair<Bool, Int32>) -> Int32 { return value.second }\n\
         func relay_marked(value: Marked<Pair<Int32, Bool>>) -> Marked<Pair<Int32, Bool>> {\n\
             return value\n\
         }\n\
         func relay_outer(value: Outer<Int32>) -> Outer<Int32> { return value }\n\
         func relay_int_tag(value: Tag<Int32>) -> Tag<Int32> { return value }\n\
         func relay_bool_tag(value: Tag<Bool>) -> Tag<Bool> { return value }\n",
    );

    let plan = plan(&lir);
    assert_eq!(plan.struct_instances().len(), 7);

    let program = monomorphize_lir(&lir)
        .expect("every authoritative planned instance should publish as monomorphic LIR");
    assert_eq!(
        program.struct_definitions().len(),
        plan.struct_instances().len()
    );
    let first = returned_struct(&program, "relay_forward");
    let second = returned_struct(&program, "relay_swapped");
    assert_ne!(
        first.id(),
        second.id(),
        "distinct planned applications need distinct monomorphic nominal identities",
    );
    assert!(first
        .fields()
        .iter()
        .all(|field| field.id().structure() == first.id()));
    assert!(second
        .fields()
        .iter()
        .all(|field| field.id().structure() == second.id()));
    assert_eq!(
        first
            .fields()
            .iter()
            .map(|field| field.type_())
            .collect::<Vec<_>>(),
        vec![MonomorphicLIRType::Int32, MonomorphicLIRType::Bool],
    );
    assert_eq!(
        second
            .fields()
            .iter()
            .map(|field| field.type_())
            .collect::<Vec<_>>(),
        vec![MonomorphicLIRType::Bool, MonomorphicLIRType::Int32],
    );

    let forward_construction = monomorphic_instructions_named(&program, "make_forward")
        .iter()
        .find_map(|instruction| {
            let lace_ir::MonomorphicLIRInstructionKind::ConstructStruct {
                constructor,
                initializers,
            } = instruction.kind()
            else {
                return None;
            };
            Some((*constructor, initializers))
        })
        .expect("the forward memberwise construction should survive sealing");
    assert_eq!(forward_construction.0.structure(), first.id());
    assert_eq!(
        forward_construction
            .1
            .iter()
            .map(|initializer| initializer.field())
            .collect::<Vec<_>>(),
        first
            .fields()
            .iter()
            .map(|field| field.id())
            .collect::<Vec<_>>(),
    );
    let swapped_construction = monomorphic_instructions_named(&program, "make_swapped")
        .iter()
        .find_map(|instruction| {
            let lace_ir::MonomorphicLIRInstructionKind::ConstructStruct {
                constructor,
                initializers,
            } = instruction.kind()
            else {
                return None;
            };
            Some((*constructor, initializers))
        })
        .expect("the swapped memberwise construction should survive sealing");
    assert_eq!(swapped_construction.0.structure(), second.id());
    assert_eq!(
        swapped_construction
            .1
            .iter()
            .map(|initializer| initializer.field())
            .collect::<Vec<_>>(),
        second
            .fields()
            .iter()
            .map(|field| field.id())
            .collect::<Vec<_>>(),
    );

    let replaced_field = monomorphic_instructions_named(&program, "replace_forward")
        .iter()
        .find_map(|instruction| {
            let lace_ir::MonomorphicLIRInstructionKind::UpdateField { field, .. } =
                instruction.kind()
            else {
                return None;
            };
            Some(*field)
        })
        .expect("the specialized functional field update should survive sealing");
    assert_eq!(replaced_field, first.fields()[0].id());
    let projected_field = monomorphic_instructions_named(&program, "read_swapped")
        .iter()
        .find_map(|instruction| {
            let lace_ir::MonomorphicLIRInstructionKind::ProjectField { field, .. } =
                instruction.kind()
            else {
                return None;
            };
            Some(*field)
        })
        .expect("the specialized field projection should survive sealing");
    assert_eq!(projected_field, second.fields()[1].id());

    let marked = returned_struct(&program, "relay_marked");
    let [marker, value] = marked.fields() else {
        panic!("Marked should retain Unit before its applied value")
    };
    assert_eq!(marker.id().structure(), marked.id());
    assert_eq!(marker.id().ordinal(), 0);
    assert_eq!(marker.type_(), MonomorphicLIRType::Unit);
    assert_eq!(value.id().structure(), marked.id());
    assert_eq!(value.id().ordinal(), 1);
    assert_eq!(value.type_(), first.type_());

    let outer = returned_struct(&program, "relay_outer");
    let [child] = outer.fields() else {
        panic!("Outer should retain its one transitive child")
    };
    let MonomorphicLIRType::Struct(inner_id) = child.type_() else {
        panic!("Outer<Int32> should close its forward Inner<Int32> field")
    };
    let inner = program
        .struct_definition(inner_id)
        .expect("the transitive forward child should publish");
    assert_eq!(
        inner
            .fields()
            .iter()
            .map(|field| field.type_())
            .collect::<Vec<_>>(),
        vec![MonomorphicLIRType::Int32],
    );

    let int_tag = returned_struct(&program, "relay_int_tag");
    let bool_tag = returned_struct(&program, "relay_bool_tag");
    assert_ne!(
        int_tag.id(),
        bool_tag.id(),
        "equal-shaped applications with different arguments remain nominally distinct",
    );
    assert!(int_tag.fields().is_empty());
    assert!(bool_tag.fields().is_empty());

    let published_ids = program
        .struct_definitions()
        .iter()
        .map(|definition| definition.id())
        .collect::<Vec<_>>();
    let unique_ids = published_ids
        .iter()
        .copied()
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(
        unique_ids.len(),
        plan.struct_instances().len(),
        "each exact planned instance publishes one and only one nominal identity",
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

fn monomorphic_function_named<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    name: &str,
) -> &'program lace_ir::MonomorphicLIRFunction {
    let matches = program
        .functions()
        .iter()
        .filter(|function| function.display_name() == name)
        .collect::<Vec<_>>();
    let [function] = matches.as_slice() else {
        panic!("expected one monomorphic function named `{name}`")
    };
    function
}

fn returned_struct<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    function_name: &str,
) -> &'program lace_ir::MonomorphicLIRStructDefinition {
    let MonomorphicLIRType::Struct(structure) =
        monomorphic_function_named(program, function_name).return_type()
    else {
        panic!("`{function_name}` should return one exact nominal instance")
    };
    program
        .struct_definition(structure)
        .expect("the exact nominal return type should resolve in its program")
}

fn monomorphic_instructions_named<'program>(
    program: &'program lace_ir::MonomorphicLIRProgram,
    function_name: &str,
) -> Vec<&'program lace_ir::MonomorphicLIRInstruction> {
    monomorphic_function_named(program, function_name)
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .collect()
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
