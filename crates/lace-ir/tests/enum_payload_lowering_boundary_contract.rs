//! Public enum-payload preservation contracts below checked HIR.
//!
//! Generic LIR retains each case's complete ordered payload product and each
//! construction's exact slot/value correspondence. Specialization then closes
//! those logical products without turning a source ordinal into a packed
//! runtime tag. The complete source case sequence and the ordered subset that
//! may occur at runtime remain distinct in every published representation.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    dump_lir_program, dump_monomorphic_lir, dump_monomorphization_plan, dump_type_specialized_lir,
    lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRBuiltinType, GenericLIRCompileTimeTermKind, GenericLIRConcreteValue,
    GenericLIREnumDefinition, GenericLIRIncomingOperand, GenericLIRInstructionKind,
    GenericLIRProgram, GenericLIRTerminatorKind, MonomorphicLIREnumDefinition,
    MonomorphicLIRIncomingOperand, MonomorphicLIRInstructionKind, MonomorphicLIRProgram,
    MonomorphicLIRTerminatorKind, MonomorphicLIRType,
};
use lace_sema::check_module;

const PAYLOAD_FIXTURE: &str = "enum Impossible {}\n\
     enum Message {\n\
         case Dead(Impossible)\n\
         case Live(code: Int32, Bool)\n\
     }\n\
     func make(code: Int32) -> Message {\n\
         return Message.Live(code: code, true)\n\
     }\n";

#[test]
fn generic_lir_preserves_payload_slots_construction_and_sparse_runtime_cases() {
    let lir = lower(PAYLOAD_FIXTURE);
    let impossible = generic_enum_named(&lir, "Impossible");
    let message = generic_enum_named(&lir, "Message");
    let [dead, live] = message.cases() else {
        panic!("Message should retain its complete source case inventory");
    };

    assert!(impossible.cases().is_empty());
    assert!(impossible.runtime_possible_cases().is_empty());
    assert_eq!(dead.id().ordinal(), 0);
    assert_eq!(live.id().ordinal(), 1);
    assert_eq!(
        message.runtime_possible_cases(),
        [live.id()],
        "the runtime-possible inventory omits the impossible first source case",
    );
    assert_eq!(
        message.runtime_possible_cases()[0].ordinal(),
        1,
        "runtime position zero must not replace the stable source ordinal",
    );

    let [dead_reason] = dead.payload() else {
        panic!("Dead should retain its impossible payload slot");
    };
    assert_eq!(dead_reason.id().case(), dead.id());
    assert_eq!(dead_reason.id().ordinal(), 0);
    assert_eq!(dead_reason.external_label(), None);
    assert_eq!(dead_reason.declared_type(), impossible.type_());

    let [live_code, live_flag] = live.payload() else {
        panic!("Live should retain both ordered payload slots");
    };
    assert_eq!(live_code.id().case(), live.id());
    assert_eq!(live_code.id().ordinal(), 0);
    assert_eq!(live_code.external_label(), Some("code"));
    assert_builtin(
        &lir,
        live_code.declared_type(),
        GenericLIRBuiltinType::Int32,
    );
    assert_eq!(live_flag.id().case(), live.id());
    assert_eq!(live_flag.id().ordinal(), 1);
    assert_eq!(live_flag.external_label(), None);
    assert_builtin(&lir, live_flag.declared_type(), GenericLIRBuiltinType::Bool);

    let make = generic_function_named(&lir, "make");
    let construction = make.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                GenericLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .expect("make should contain one enum construction");
    let GenericLIRInstructionKind::ConstructEnumCase { case, initializers } = construction.kind()
    else {
        unreachable!("the search selected enum construction")
    };
    assert_eq!(*case, live.id());
    assert_eq!(construction.result_type(), message.type_());
    assert_eq!(
        initializers
            .iter()
            .map(|initializer| initializer.slot())
            .collect::<Vec<_>>(),
        [live_code.id(), live_flag.id()],
    );
    assert_ne!(
        initializers[0].value(),
        initializers[1].value(),
        "each payload operand remains one distinct source-ordered SSA value",
    );
}

#[test]
fn generic_lir_preserves_valid_payload_types_ahead_of_native_readiness() {
    let lir = lower(
        "enum Deferred { case Value(Int) }\n\
         func main() -> Int32 { return 0 }\n",
    );
    let deferred = generic_enum_named(&lir, "Deferred");
    let [value] = deferred.cases() else {
        panic!("Deferred should retain its complete source case");
    };
    let [payload] = value.payload() else {
        panic!("Value should retain its logical Int payload");
    };
    assert_builtin(&lir, payload.declared_type(), GenericLIRBuiltinType::Int);

    let program = monomorphize_lir(&lir)
        .expect("a dormant unsupported payload type creates no native obligation");
    assert!(
        program.enum_definitions().is_empty(),
        "unused enum metadata remains outside the reachable native program",
    );
}

#[test]
fn reachable_unsupported_payload_metadata_fails_at_the_native_boundary() {
    let text = "enum Impossible {}\n\
                enum Deferred {\n\
                    case Dead(Int, Impossible)\n\
                    case Empty\n\
                }\n\
                func make() -> Deferred { return Deferred.Empty() }\n";
    let lir = lower(text);
    let error = monomorphize_lir(&lir)
        .expect_err("sealed LIR cannot yet represent the retained logical Int payload");
    let [diagnostic] = error.diagnostics() else {
        panic!("one unsupported payload type should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "monomorphic LIR cannot represent this logical runtime type",
    );
    assert_eq!(source_text(diagnostic.primary().span(), text), "Int");
}

#[test]
fn planning_and_monomorphization_preserve_complete_and_runtime_case_inventories() {
    let lir = lower(PAYLOAD_FIXTURE);
    let source_message = generic_enum_named(&lir, "Message");
    let plan = plan_monomorphic_specializations(&lir)
        .expect("non-generic enum payload types should close during planning");
    let planned_message = plan
        .enum_instances()
        .iter()
        .find(|instance| instance.key().source() == source_message.id())
        .expect("the constructed Message type should enter the plan");
    let [planned_dead, planned_live] = planned_message.cases() else {
        panic!("the plan should retain both source cases");
    };
    assert_eq!(planned_dead.source(), source_message.cases()[0].id());
    assert_eq!(planned_live.source(), source_message.cases()[1].id());
    assert_eq!(planned_dead.payload().len(), 1);
    assert_eq!(planned_live.payload().len(), 2);
    assert_eq!(
        planned_message.runtime_possible_cases(),
        [source_message.cases()[1].id()],
    );

    let specialized = dump_type_specialized_lir(&lir, &plan);
    assert!(specialized.contains("case #0 Dead(Impossible) [runtime: impossible]"));
    assert!(specialized.contains("case #1 Live(code: Int32, Bool) [runtime: possible]"));

    let program =
        monomorphize_lir(&lir).expect("closed enum payloads should reach monomorphic LIR");
    let message = monomorphic_enum_named(&program, "Message");
    let impossible = monomorphic_enum_named(&program, "Impossible");
    let [dead, live] = message.cases() else {
        panic!("sealed Message should retain both source cases");
    };
    assert!(message.requires_runtime_layout());
    assert!(!impossible.requires_runtime_layout());
    assert!(impossible.runtime_possible_cases().is_empty());
    assert_eq!(message.runtime_possible_cases(), [live.id()]);
    assert_eq!(live.id().ordinal(), 1);
    let [dead_reason] = dead.payload() else {
        panic!("sealed Dead should retain its impossible payload type");
    };
    assert_eq!(
        dead_reason.type_(),
        MonomorphicLIRType::Enum(impossible.id()),
    );
    assert_eq!(
        live.payload()
            .iter()
            .map(|slot| slot.type_())
            .collect::<Vec<_>>(),
        [MonomorphicLIRType::Int32, MonomorphicLIRType::Bool,],
    );

    let make = monomorphic_function_named(&program, "make");
    let construction = make.blocks()[0]
        .instructions()
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::ConstructEnumCase { .. }
            )
        })
        .expect("sealed make should retain one enum construction");
    let MonomorphicLIRInstructionKind::ConstructEnumCase { case, initializers } =
        construction.kind()
    else {
        unreachable!("the search selected enum construction")
    };
    assert_eq!(*case, live.id());
    assert_eq!(
        initializers
            .iter()
            .map(|initializer| initializer.slot())
            .collect::<Vec<_>>(),
        live.payload()
            .iter()
            .map(|slot| slot.id())
            .collect::<Vec<_>>(),
    );
}

#[test]
fn containment_follows_only_runtime_possible_payloads_through_tuples_and_structs() {
    let valid = lower(
        "enum Impossible {}\n\
         struct SafeNode { let edge: Tuple<Unit, SafeEdge> }\n\
         enum SafeEdge {\n\
             case Recursive(Tuple<SafeNode, Unit>, Impossible)\n\
             case End\n\
         }\n\
         func accept(value: SafeNode) -> Unit { return () }\n",
    );
    let plan = plan_monomorphic_specializations(&valid)
        .expect("an impossible recursive case contributes no runtime containment edge");
    let safe_edge = generic_enum_named(&valid, "SafeEdge");
    let safe_edge_instance = plan
        .enum_instances()
        .iter()
        .find(|instance| instance.key().source() == safe_edge.id())
        .expect("the reachable SafeEdge definition should be planned");
    assert_eq!(
        safe_edge_instance.runtime_possible_cases(),
        [safe_edge.cases()[1].id()],
    );

    let invalid_source = "struct Node { let edge: Tuple<Unit, Edge> }\n\
         enum Edge {\n\
             case Recursive(Tuple<Node, Unit>)\n\
             case End\n\
         }\n\
         func accept(value: Node) -> Unit { return () }\n";
    let invalid = lower(invalid_source);
    let error = plan_monomorphic_specializations(&invalid)
        .expect_err("a runtime-possible enum/tuple/struct cycle has infinite by-value layout");
    assert_eq!(
        error.diagnostics()[0].message(),
        "recursive by-value aggregate containment after specialization",
    );
    assert_eq!(
        source_text(error.diagnostics()[0].primary().span(), invalid_source),
        "Tuple<Node, Unit>",
    );
}

#[test]
fn impossible_payload_metadata_closes_transitive_nominal_types_without_storage_edges() {
    let lir = lower(
        "enum Impossible {}\n\
         struct Inner { let value: Int32 }\n\
         struct Outer { let inner: Inner }\n\
         enum Envelope {\n\
             case Dead(Outer, Impossible)\n\
             case Empty\n\
         }\n\
         func make() -> Envelope { return Envelope.Empty() }\n",
    );

    let program = monomorphize_lir(&lir)
        .expect("complete impossible payload metadata should have a finite definition graph");
    let envelope = monomorphic_enum_named(&program, "Envelope");
    let impossible = monomorphic_enum_named(&program, "Impossible");
    let outer = program
        .struct_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Outer")
        .expect("the direct impossible payload type needs one sealed identity");
    let inner = program
        .struct_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Inner")
        .expect("the direct payload type's field type needs one sealed identity");
    let [dead, empty] = envelope.cases() else {
        panic!("Envelope should retain its complete source cases");
    };

    assert_eq!(envelope.runtime_possible_cases(), [empty.id()]);
    assert_eq!(
        dead.payload()
            .iter()
            .map(|slot| slot.type_())
            .collect::<Vec<_>>(),
        [
            MonomorphicLIRType::Struct(outer.id()),
            MonomorphicLIRType::Enum(impossible.id()),
        ],
    );
    assert_eq!(
        outer.fields()[0].type_(),
        MonomorphicLIRType::Struct(inner.id()),
    );
}

#[test]
fn impossible_payload_metadata_may_retain_an_exact_recursive_nominal_graph() {
    let lir = lower(
        "enum Impossible {}\n\
         struct Loop<Value> { let next: Loop<Value> }\n\
         enum Envelope {\n\
             case Dead(Loop<Int32>, Impossible)\n\
             case Empty\n\
         }\n\
         func make() -> Envelope { return Envelope.Empty() }\n",
    );

    let program = monomorphize_lir(&lir)
        .expect("metadata behind an impossible case requires no runtime struct layout");
    let envelope = monomorphic_enum_named(&program, "Envelope");
    let loop_ = program
        .struct_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Loop")
        .expect("the complete payload type retains one exact nominal definition");
    let [dead, empty] = envelope.cases() else {
        panic!("Envelope should retain its complete source cases");
    };

    assert_eq!(envelope.runtime_possible_cases(), [empty.id()]);
    assert_eq!(
        dead.payload()[0].type_(),
        MonomorphicLIRType::Struct(loop_.id()),
    );
    assert!(envelope.requires_runtime_layout());
    assert!(
        !loop_.requires_runtime_layout(),
        "an exact recursive definition behind an impossible case remains metadata-only",
    );
    assert_eq!(
        loop_.fields()[0].type_(),
        MonomorphicLIRType::Struct(loop_.id()),
        "an exact recursive metadata graph remains finite without becoming storage",
    );
}

#[test]
fn impossible_payload_metadata_still_requires_a_finite_definition_graph() {
    let lir = lower(
        "enum Impossible {}\n\
         struct Expanding<Value> {\n\
             let next: Expanding<Tuple<Value, Unit>>\n\
         }\n\
         enum Envelope {\n\
             case Dead(Expanding<Int32>, Impossible)\n\
             case Empty\n\
         }\n\
         func make() -> Envelope { return Envelope.Empty() }\n",
    );

    let error = plan_monomorphic_specializations(&lir)
        .expect_err("complete payload metadata cannot name infinitely many nominal applications");
    let [diagnostic] = error.diagnostics() else {
        panic!("one expanding metadata lineage should produce one focused diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "aggregate specialization requires an infinite definition graph",
    );
}

#[test]
fn wildcard_payload_matches_switch_only_over_runtime_possible_cases() {
    let lir = lower(
        "enum Impossible {}\n\
         enum Message {\n\
             case Dead(Impossible)\n\
             case Live(Int32, Bool)\n\
         }\n\
         func classify(value: Message) -> Int32 {\n\
             return match value {\n\
                 case .Live(_, _): 1\n\
             }\n\
         }\n",
    );
    let message = generic_enum_named(&lir, "Message");
    let classify = generic_function_named(&lir, "classify");
    let generic_cases = classify
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(
                case_groups
                    .iter()
                    .flat_map(|group| group.cases().iter().copied())
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .expect("a wildcard payload match should lower to one logical switch");
    assert_eq!(generic_cases, [message.cases()[1].id()]);

    let program =
        monomorphize_lir(&lir).expect("a payload-discarding match should reach sealed LIR");
    let message = monomorphic_enum_named(&program, "Message");
    let classify = monomorphic_function_named(&program, "classify");
    let sealed_cases = classify
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } => Some(
                case_groups
                    .iter()
                    .flat_map(|group| group.cases().iter().copied())
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .expect("the logical switch should survive monomorphic sealing");
    assert_eq!(sealed_cases, [message.cases()[1].id()]);
}

#[test]
fn exact_match_edges_materialize_named_payload_bindings_and_skip_wildcards() {
    let lir = lower(PAYLOAD_BINDING_FIXTURE);
    let message = generic_enum_named(&lir, "Message");
    let [values, empty] = message.cases() else {
        panic!("Message should retain Values and Empty");
    };
    let [number_slot, _, unit_slot] = values.payload() else {
        panic!("Values should retain its complete ordered payload");
    };

    let read = generic_function_named(&lir, "read");
    let values_group = read
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => case_groups
                .iter()
                .find(|group| group.cases() == [values.id()]),
            _ => None,
        })
        .expect("read should dispatch Values through one exact edge");
    assert_eq!(
        values_group.destination().incoming(),
        [GenericLIRIncomingOperand::Payload(number_slot.id())],
        "the wildcard Bool and Unit slots create no incoming operand",
    );
    let values_arm = read
        .find_block(values_group.destination().target())
        .expect("the exact Values edge should target one arm block");
    let [number] = values_arm.parameters() else {
        panic!("the one named payload pattern should create one arm parameter");
    };
    assert_eq!(number.type_(), number_slot.declared_type());
    let GenericLIRTerminatorKind::Branch(result_edge) = values_arm.terminator().kind() else {
        panic!("the value-producing arm should branch to its expression join");
    };
    assert_eq!(
        result_edge.incoming(),
        [GenericLIRIncomingOperand::Value(number.value())],
        "the arm result should use the materialized payload SSA value",
    );

    let empty_group = read
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => case_groups
                .iter()
                .find(|group| group.cases() == [empty.id()]),
            _ => None,
        })
        .expect("read should dispatch Empty through one exact edge");
    assert!(empty_group.destination().incoming().is_empty());

    let read_unit = generic_function_named(&lir, "readUnit");
    let unit_group = read_unit
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => case_groups
                .iter()
                .find(|group| group.cases() == [values.id()]),
            _ => None,
        })
        .expect("readUnit should retain one exact Values edge");
    assert_eq!(
        unit_group.destination().incoming(),
        [GenericLIRIncomingOperand::Payload(unit_slot.id())],
        "Unit remains a logical payload binding despite requiring no physical bits",
    );
    let unit_arm = read_unit
        .find_block(unit_group.destination().target())
        .expect("the Unit payload edge should target one arm block");
    let [unit] = unit_arm.parameters() else {
        panic!("one named Unit slot should create one logical arm parameter");
    };
    assert_builtin(&lir, unit.type_(), GenericLIRBuiltinType::Unit);
}

#[test]
fn payload_values_coexist_with_outer_locals_and_cross_statement_joins() {
    let lir = lower(PAYLOAD_BINDING_FIXTURE);
    let message = generic_enum_named(&lir, "Message");
    let [values, _] = message.cases() else {
        panic!("Message should retain Values and Empty");
    };
    let update = generic_function_named(&lir, "update");
    let values_group = update
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            GenericLIRTerminatorKind::SwitchEnum { case_groups, .. } => case_groups
                .iter()
                .find(|group| group.cases() == [values.id()]),
            _ => None,
        })
        .expect("update should retain one exact Values edge");
    let values_arm = update
        .find_block(values_group.destination().target())
        .expect("the payload edge should target one statement arm");
    let [payload_value] = values_arm.parameters() else {
        panic!("the statement arm should materialize its one named slot");
    };
    let GenericLIRTerminatorKind::Branch(join_edge) = values_arm.terminator().kind() else {
        panic!("the continuing statement arm should branch to its outer-local join");
    };
    assert_eq!(
        join_edge.incoming(),
        [GenericLIRIncomingOperand::Value(payload_value.value())],
        "the arm-local payload value may become the next version of an outer local",
    );
}

#[test]
fn payload_incoming_operands_survive_planning_specialization_and_sealing() {
    let lir = lower(PAYLOAD_BINDING_FIXTURE);
    let plan = plan_monomorphic_specializations(&lir)
        .expect("closed payload bindings should enter the specialization plan");
    let generic_dump = dump_lir_program(&lir);
    let plan_dump = dump_monomorphization_plan(&lir, &plan);
    let specialized_dump = dump_type_specialized_lir(&lir, &plan);
    assert!(generic_dump.contains("payload Message.Values[0]"));
    assert!(plan_dump.contains("payload Message.Values[0]"));
    assert!(specialized_dump.contains("payload Message@enum<0>.Values[0]"));

    let program = monomorphize_lir(&lir)
        .expect("payload-carrying logical switch edges should reach sealed LIR");
    let message = monomorphic_enum_named(&program, "Message");
    let [values, _] = message.cases() else {
        panic!("sealed Message should retain Values and Empty");
    };
    let [number_slot, _, unit_slot] = values.payload() else {
        panic!("sealed Values should retain its complete payload");
    };
    let read = monomorphic_function_named(&program, "read");
    let read_group = read
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } => case_groups
                .iter()
                .find(|group| group.cases() == [values.id()]),
            _ => None,
        })
        .expect("sealed read should retain its exact Values edge");
    assert_eq!(
        read_group.destination().incoming(),
        [MonomorphicLIRIncomingOperand::Payload(number_slot.id())],
    );

    let read_unit = monomorphic_function_named(&program, "readUnit");
    let unit_group = read_unit
        .blocks()
        .iter()
        .find_map(|block| match block.terminator().kind() {
            MonomorphicLIRTerminatorKind::SwitchEnum { case_groups, .. } => case_groups
                .iter()
                .find(|group| group.cases() == [values.id()]),
            _ => None,
        })
        .expect("sealed readUnit should retain its exact Values edge");
    assert_eq!(
        unit_group.destination().incoming(),
        [MonomorphicLIRIncomingOperand::Payload(unit_slot.id())],
    );
    assert!(dump_monomorphic_lir(&program).contains("payload Message@enum<0>.Values[0]"));
}

const PAYLOAD_BINDING_FIXTURE: &str = "enum Message {\n\
    case Values(Int32, Bool, Unit)\n\
    case Empty\n\
}\n\
func read(message: Message, fallback: Int32) -> Int32 {\n\
    return match message {\n\
        case .Values(let value, _, _): value\n\
        case .Empty: fallback\n\
    }\n\
}\n\
func readUnit(message: Message) -> Unit {\n\
    return match message {\n\
        case .Values(_, _, let marker): marker\n\
        case .Empty: ()\n\
    }\n\
}\n\
func update(message: Message, seed: Int32) -> Int32 {\n\
    var result = seed\n\
    match message {\n\
        case .Values(let value, _, _): result = value\n\
        case .Empty: result = seed\n\
    }\n\
    return result\n\
}\n";

fn lower(text: &str) -> GenericLIRProgram {
    let module = StandardKernelModule::parse(file!(), text);
    let checked = check_module(module.kernel_input(), module.module())
        .expect("the enum-payload fixture should pass semantic checking");
    lower_checked_program(&checked).expect("enum payloads should publish generic LIR")
}

fn generic_enum_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| {
            let declaration = program
                .declaration(definition.declaration())
                .expect("an enum definition should retain its declaration");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("generic LIR should contain enum `{name}`"))
}

fn generic_function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program lace_ir::GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            let declaration = program
                .declaration(function.declaration())
                .expect("a function should retain its declaration");
            program
                .binding(declaration.binding())
                .and_then(|binding| binding.name().text())
                == Some(name)
        })
        .unwrap_or_else(|| panic!("generic LIR should contain function `{name}`"))
}

fn monomorphic_enum_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program MonomorphicLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| definition.display_name() == name)
        .unwrap_or_else(|| panic!("monomorphic LIR should contain enum `{name}`"))
}

fn monomorphic_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    name: &str,
) -> &'program lace_ir::MonomorphicLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| function.display_name() == name)
        .unwrap_or_else(|| panic!("monomorphic LIR should contain function `{name}`"))
}

fn assert_builtin(
    program: &GenericLIRProgram,
    type_: lace_ir::GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(type_.term())
        .expect("a payload slot type should belong to its LIR program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn source_text(span: lace_source::Span, text: &str) -> &str {
    &text[span.start().offset()..span.end().offset()]
}
