//! Public specialization contracts for exact applications of generic enums.
//!
//! Generic LIR publishes one rigid source template, while native planning must
//! turn each reachable closed application into a distinct nominal definition.
//! These tests observe that boundary through the public plan and monomorphic
//! program APIs. They deliberately compare source-owned case and payload
//! identities with application-specific types, because neither declaration
//! order nor the number of surviving cases may become a substitute for nominal
//! identity.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::{
    dump_monomorphization_plan, lower_checked_program, monomorphize_lir,
    plan_monomorphic_specializations, CanonicalSpecializationTermID,
    CanonicalSpecializationTermKind, CanonicalSpecializationValue, GenericLIRBuiltinType,
    GenericLIREnumDefinition, GenericLIRProgram, MonomorphicLIRType, MonomorphizationPlan,
};
use lace_sema::{check_module, CheckedProgram};

const RESULT_SOURCE: &str = "enum Result<Value, Error> {\n\
                                 case Success(Value)\n\
                                 case Failure(Error)\n\
                             }\n\
                             enum Impossible {}\n\
                             func success() -> Result<Int32, Bool> {\n\
                                 return Result<Int32, Bool>.Success(7)\n\
                             }\n\
                             func failure() -> Result<Int32, Bool> {\n\
                                 return Result<Int32, Bool>.Failure(false)\n\
                             }\n\
                             func classify(value: Result<Int32, Impossible>) -> Int32 {\n\
                                 return match value {\n\
                                 case .Success(let result): result\n\
                                 }\n\
                             }\n";

const RECURSIVE_SOURCE: &str = "enum Loop<Value> {\n\
                                   case Again(Loop<Value>)\n\
                               }\n\
                               func identity(value: Loop<Int32>) -> Loop<Int32> {\n\
                                   return value\n\
                               }\n";

const EMPTY_SOURCE: &str = "enum Empty<Value> {}\n\
                            func identity(value: Empty<Int32>) -> Empty<Int32> {\n\
                                return value\n\
                            }\n";

const INHABITED_RECURSIVE_SOURCE: &str = "enum Chain<Value> {\n\
                                             case End\n\
                                             case Next(Value, Chain<Value>)\n\
                                         }\n\
                                         func end() -> Chain<Int32> {\n\
                                             return Chain<Int32>.End()\n\
                                         }\n";

const REVERSED_SURVIVOR_SOURCE: &str = "enum Impossible {}\n\
                                       enum Later<Value> {\n\
                                           case Never(Impossible)\n\
                                           case Value(Value)\n\
                                       }\n\
                                       func make() -> Later<Int32> {\n\
                                           return Later<Int32>.Value(3)\n\
                                       }\n";

const EXPANDING_RECURSION_SOURCE: &str = "enum Expand<Value> {\n\
                                             case Next(Expand<(Value, Unit)>)\n\
                                         }\n\
                                         func identity(value: Expand<Int32>) -> Expand<Int32> {\n\
                                             return value\n\
                                         }\n";

#[test]
fn planning_deduplicates_equal_applications_and_substitutes_each_payload_slot() {
    let lir = lower(RESULT_SOURCE);
    let plan = plan_monomorphic_specializations(&lir)
        .expect("closed Result applications should produce a finite native plan");
    let result = enum_named(&lir, "Result");
    let instances = plan
        .enum_instances()
        .iter()
        .filter(|instance| instance.key().source() == result.id())
        .collect::<Vec<_>>();

    assert_eq!(
        instances.len(),
        2,
        "repeated Result<Int32, Bool> uses share one identity while the Impossible application remains distinct",
    );
    let complete = instances
        .iter()
        .copied()
        .find(|instance| instance.runtime_possible_cases().len() == 2)
        .expect("Result<Int32, Bool> should retain both cases");
    let pruned = instances
        .iter()
        .copied()
        .find(|instance| instance.runtime_possible_cases().len() == 1)
        .expect("Result<Int32, Impossible> should retain only Success");

    assert_eq!(
        complete
            .runtime_possible_cases()
            .iter()
            .map(|case| case.ordinal())
            .collect::<Vec<_>>(),
        [0, 1],
    );
    assert_eq!(
        pruned
            .runtime_possible_cases()
            .iter()
            .map(|case| case.ordinal())
            .collect::<Vec<_>>(),
        [0],
    );
    assert_eq!(
        builtin_name(&plan, complete.cases()[0].payload()[0].type_()),
        "Int32",
    );
    assert_eq!(
        builtin_name(&plan, complete.cases()[1].payload()[0].type_()),
        "Bool",
    );

    let monomorphic =
        monomorphize_lir(&lir).expect("exact Result applications should seal as monomorphic LIR");
    let results = monomorphic
        .enum_definitions()
        .iter()
        .filter(|definition| definition.display_name() == "Result")
        .collect::<Vec<_>>();
    assert_eq!(results.len(), 2);
    let complete = results
        .iter()
        .copied()
        .find(|definition| definition.runtime_possible_cases().len() == 2)
        .expect("the sealed Result<Int32, Bool> keeps both cases");
    let pruned = results
        .iter()
        .copied()
        .find(|definition| definition.runtime_possible_cases().len() == 1)
        .expect("the sealed Result<Int32, Impossible> keeps only Success");
    let impossible = monomorphic
        .enum_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Impossible")
        .expect("the impossible payload type keeps its nominal metadata");
    assert_eq!(
        complete.cases()[0].payload()[0].type_(),
        MonomorphicLIRType::Int32
    );
    assert_eq!(
        complete.cases()[1].payload()[0].type_(),
        MonomorphicLIRType::Bool
    );
    assert_eq!(
        pruned.cases()[0].payload()[0].type_(),
        MonomorphicLIRType::Int32
    );
    assert_eq!(
        pruned.cases()[1].payload()[0].type_(),
        MonomorphicLIRType::Enum(impossible.id()),
    );
}

#[test]
fn least_fixed_point_keeps_exact_recursive_enum_uninhabited() {
    let lir = lower(RECURSIVE_SOURCE);
    let plan = plan_monomorphic_specializations(&lir)
        .expect("an exact recursive equation has a finite metadata graph");
    let [loop_instance] = plan.enum_instances() else {
        panic!("the reachable Loop<Int32> application should have one planned identity");
    };

    assert!(
        loop_instance.runtime_possible_cases().is_empty(),
        "a recursive case without a finite base construction remains impossible",
    );
    assert_eq!(
        loop_instance.cases()[0].payload()[0].type_(),
        loop_instance.key().type_()
    );
    monomorphize_lir(&lir)
        .expect("an uninhabited recursive enum needs identity metadata but no recursive layout");
}

#[test]
fn empty_generic_application_publishes_one_zero_case_nominal_identity() {
    let lir = lower(EMPTY_SOURCE);
    let plan = plan_monomorphic_specializations(&lir)
        .expect("an empty generic enum has a finite closed definition");
    let [empty] = plan.enum_instances() else {
        panic!("the reachable Empty<Int32> application should plan once");
    };

    assert!(empty.cases().is_empty());
    assert!(empty.runtime_possible_cases().is_empty());
    let monomorphic =
        monomorphize_lir(&lir).expect("an empty applied enum should seal as monomorphic LIR");
    let [empty] = monomorphic.enum_definitions() else {
        panic!("the sealed program should retain one empty nominal definition");
    };
    assert!(empty.cases().is_empty());
}

#[test]
fn finite_base_proves_a_recursive_case_possible_before_layout_rejects_containment() {
    let lir = lower(INHABITED_RECURSIVE_SOURCE);
    let error = plan_monomorphic_specializations(&lir)
        .expect_err("an inhabited inline recursive payload requires infinite native storage");
    let message = format!("{error:?}");

    assert!(
        message.contains("recursive by-value aggregate containment"),
        "the planner should not misdiagnose an exact recursive definition as an expanding metadata graph: {message}",
    );
}

#[test]
fn surviving_case_keeps_its_source_ordinal_across_planning_and_sealing() {
    let lir = lower(REVERSED_SURVIVOR_SOURCE);
    let plan = plan_monomorphic_specializations(&lir)
        .expect("the one inhabited generic-enum case should produce a native plan");
    let later = enum_named(&lir, "Later");
    let instance = plan
        .enum_instances()
        .iter()
        .find(|instance| instance.key().source() == later.id())
        .expect("Later<Int32> should be reachable");

    assert_eq!(
        instance.runtime_possible_cases(),
        [later.cases()[1].id()],
        "pruning the leading case must not renumber the surviving source identity",
    );
    let monomorphic =
        monomorphize_lir(&lir).expect("the source-ordinal case should seal as monomorphic LIR");
    let later = monomorphic
        .enum_definitions()
        .iter()
        .find(|definition| definition.display_name() == "Later")
        .expect("the sealed program should retain Later<Int32>");
    assert_eq!(later.runtime_possible_cases()[0].ordinal(), 1);
    assert_eq!(later.cases()[1].name(), "Value");
}

#[test]
fn expanding_recursive_applications_fail_as_an_infinite_definition_graph() {
    let lir = lower(EXPANDING_RECURSION_SOURCE);
    let error = plan_monomorphic_specializations(&lir)
        .expect_err("application-changing recursion has no finite native type inventory");
    let message = format!("{error:?}");

    assert!(
        message.contains("infinite definition graph"),
        "the failure should distinguish metadata expansion from by-value layout recursion: {message}",
    );
}

#[test]
fn independently_planned_programs_do_not_share_enum_or_term_identities() {
    let first_lir = lower(RESULT_SOURCE);
    let second_lir = lower(RESULT_SOURCE);
    let first = plan_monomorphic_specializations(&first_lir)
        .expect("the first program should plan independently");
    let second = plan_monomorphic_specializations(&second_lir)
        .expect("the repeated program should plan independently");
    let first_enum = first.enum_instances()[0].id();
    let first_type = first.enum_instances()[0].key().type_();

    assert!(second.enum_instance(first_enum).is_none());
    assert!(second.term(first_type).is_none());
    assert_eq!(
        dump_monomorphization_plan(&first_lir, &first),
        dump_monomorphization_plan(&second_lir, &second),
        "owner isolation must not make deterministic presentation depend on process history",
    );
}

fn lower(text: &str) -> GenericLIRProgram {
    let checked = checked_program(text);
    lower_checked_program(&checked)
        .expect("the generic-enum specialization fixture should publish Generic LIR")
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic-enum specialization fixture should pass semantic checking")
}

fn enum_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIREnumDefinition {
    program
        .enum_definitions()
        .iter()
        .find(|definition| declaration_name(program, definition.declaration()) == name)
        .unwrap_or_else(|| panic!("expected enum `{name}`"))
}

fn declaration_name(
    program: &GenericLIRProgram,
    declaration: lace_ir::GenericLIRDeclarationID,
) -> &str {
    let declaration = program
        .declaration(declaration)
        .expect("a presented declaration should belong to its program");
    program
        .binding(declaration.binding())
        .expect("a presented declaration should resolve its binding")
        .name()
        .text()
        .expect("the fixture declaration should be named")
}

fn builtin_name(plan: &MonomorphizationPlan, term: CanonicalSpecializationTermID) -> &'static str {
    match plan
        .term(term)
        .expect("a planned payload type should belong to its plan")
        .kind()
    {
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Int32,
        )) => "Int32",
        CanonicalSpecializationTermKind::Concrete(CanonicalSpecializationValue::BuiltinType(
            GenericLIRBuiltinType::Bool,
        )) => "Bool",
        other => panic!("expected a fixture builtin type, found {other:?}"),
    }
}
