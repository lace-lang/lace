//! Public contracts for planning the finite monomorphic function graph.
//!
//! Generic LIR retains symbolic templates and exact substitution evidence. The
//! specialization planner closes those retained facts under concrete callers,
//! interns equal requests, and discovers only the instances reachable from
//! ordinary user functions. These tests inspect readiness and graph decisions
//! at that planning boundary; executable rewriting has its own black-box
//! contracts in `type_specialization_contract`.

use lace_ir::{
    dump_monomorphization_plan, plan_monomorphic_specializations, GenericLIRFunctionID,
    GenericLIRProgram, MonomorphizationPlan, PlannedCallable,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

#[test]
fn reachability_and_identical_requests_do_not_depend_on_declaration_order() {
    let first = lower(
        "func first(value: Int32) -> Int32 { return identity(value) }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func second(value: Int32) -> Int32 { return identity<Int32>(value) }\n",
    );
    let second = lower(
        "func second(value: Int32) -> Int32 { return identity<Int32>(value) }\n\
         func identity<T>(value: T) -> T { return value }\n\
         func first(value: Int32) -> Int32 { return identity(value) }\n",
    );
    let first_plan = plan(&first);
    let second_plan = plan(&second);
    let expected = NamedPlan {
        roots: vec!["first".into(), "second".into()],
        instances: vec!["first".into(), "identity".into(), "second".into()],
        calls: vec![
            ("first".into(), "identity".into()),
            ("second".into(), "identity".into()),
        ],
    };

    assert_eq!(
        named_plan(&first, &first_plan),
        expected,
        "forward-order plan:\n{}",
        dump_monomorphization_plan(&first, &first_plan)
    );
    assert_eq!(
        named_plan(&second, &second_plan),
        expected,
        "reverse-order plan:\n{}",
        dump_monomorphization_plan(&second, &second_plan)
    );
    assert_eq!(
        instances_named(&first, &first_plan, "identity"),
        1,
        "inferred and explicit requests for identity<Int32> must share one instance"
    );
    assert_eq!(
        instances_named(&second, &second_plan, "identity"),
        1,
        "deduplication must not depend on which request is encountered first"
    );
}

#[test]
fn an_unused_generic_template_is_not_a_root_or_an_instance() {
    let program = lower(
        "func unused<T>(value: T) -> T { return value }\n\
         func main() -> Int32 { return 0 }\n",
    );
    let plan = plan(&program);

    assert_eq!(
        named_plan(&program, &plan),
        NamedPlan {
            roots: vec!["main".into()],
            instances: vec!["main".into()],
            calls: Vec::new(),
        },
        "plan:\n{}",
        dump_monomorphization_plan(&program, &plan)
    );
}

#[test]
fn same_key_direct_recursion_reuses_the_reserved_instance() {
    let program = lower(
        "func loop<T>(value: T) -> T { return loop<T>(value) }\n\
         func main() -> Int32 { return loop<Int32>(0) }\n",
    );
    let plan = plan(&program);
    let loop_instance = plan
        .instances()
        .iter()
        .find(|instance| function_name(&program, instance.key().template()) == "loop")
        .expect("loop<Int32> should be reachable from main");
    let [recursive_call] = loop_instance.calls() else {
        panic!("the planned loop body should contain its one recursive call")
    };

    assert_eq!(instances_named(&program, &plan, "loop"), 1);
    assert_eq!(
        recursive_call.target(),
        PlannedCallable::Function(loop_instance.id()),
        "same-key recursion should target the instance reserved before body traversal"
    );
    assert_eq!(
        named_plan(&program, &plan).calls,
        vec![
            ("loop".into(), "loop".into()),
            ("main".into(), "loop".into()),
        ]
    );
}

#[test]
fn concrete_types_forward_through_multiple_generic_call_frames() {
    let program = lower(
        "func finish<T>(value: T) -> T { return value }\n\
         func middle<U>(value: U) -> U { return finish<U>(value) }\n\
         func begin<V>(value: V) -> V { return middle<V>(value) }\n\
         func main() -> Int32 { return begin<Int32>(0) }\n",
    );
    let plan = plan(&program);

    assert_eq!(
        named_plan(&program, &plan),
        NamedPlan {
            roots: vec!["main".into()],
            instances: vec![
                "begin".into(),
                "finish".into(),
                "main".into(),
                "middle".into(),
            ],
            calls: vec![
                ("begin".into(), "middle".into()),
                ("main".into(), "begin".into()),
                ("middle".into(), "finish".into()),
            ],
        },
        "plan:\n{}",
        dump_monomorphization_plan(&program, &plan)
    );
}

#[test]
fn normalized_value_arguments_share_one_canonical_specialization_key() {
    let program = lower_with_prelude(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func offset<M: Int32>() -> Int32 { return value<M + 1>() }\n\
         func from_sum() -> Int32 { return offset<3>() }\n\
         func from_literal() -> Int32 { return value<4>() }\n",
    );
    let plan = plan(&program);
    let value_instance = plan
        .instances()
        .iter()
        .find(|instance| function_name(&program, instance.key().template()) == "value")
        .expect("the two concrete callers should reach value<4>");

    assert_eq!(instances_named(&program, &plan, "value"), 1);
    for caller_name in ["from_literal", "offset"] {
        let caller = plan
            .instances()
            .iter()
            .find(|instance| function_name(&program, instance.key().template()) == caller_name)
            .unwrap_or_else(|| panic!("{caller_name} should be a concrete root"));
        let [call] = caller.calls() else {
            panic!("{caller_name} should contain one call to value")
        };
        assert_eq!(
            call.target(),
            PlannedCallable::Function(value_instance.id()),
            "{caller_name} should reuse the canonical value<4> instance"
        );
    }
}

#[test]
fn forwarded_abstract_evidence_closes_to_the_direct_callers_witness() {
    let program = lower(
        "interface Marker {}\n\
         implement Marker for Int32 {}\n\
         func inner<T: Marker>(value: T) -> T { return value }\n\
         func outer<U: Marker>(value: U) -> U { return inner(value) }\n\
         func through_outer(value: Int32) -> Int32 { return outer(value) }\n\
         func direct(value: Int32) -> Int32 { return inner(value) }\n",
    );
    let plan = plan(&program);
    let inner_instance = plan
        .instances()
        .iter()
        .find(|instance| function_name(&program, instance.key().template()) == "inner")
        .expect("inner<Int32> should be reachable through both evidence paths");

    assert_eq!(instances_named(&program, &plan, "inner"), 1);
    for caller_name in ["direct", "outer"] {
        let caller = plan
            .instances()
            .iter()
            .find(|instance| function_name(&program, instance.key().template()) == caller_name)
            .unwrap_or_else(|| panic!("{caller_name} should be planned"));
        let [call] = caller.calls() else {
            panic!("{caller_name} should contain one call to inner")
        };
        assert_eq!(
            call.target(),
            PlannedCallable::Function(inner_instance.id()),
            "abstract evidence forwarded by outer must close to the direct concrete witness"
        );
    }
}

#[test]
fn changing_key_recursion_reports_one_diagnostic_at_the_recursive_call() {
    const RECURSIVE_CALL: &str = "expand<N + 1>()";
    let source = "func expand<N: Int32>() -> Int32 { return expand<N + 1>() }\n\
                  func main() -> Int32 { return expand<0>() }\n";
    let call_start = source
        .find(RECURSIVE_CALL)
        .expect("the recursive call should occur in the test source");
    let program = lower_with_prelude(source);
    let error = plan_monomorphic_specializations(&program)
        .expect_err("a changing-key recursive lineage is not finitely plannable");
    let [diagnostic] = error.diagnostics() else {
        panic!("changing-key recursion should emit one focused readiness diagnostic")
    };

    assert_eq!(
        diagnostic.message(),
        "recursive generic call expands to a different specialization"
    );
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        call_start,
        "the recursive request, rather than its declaration or root, should own the diagnostic"
    );
    assert_eq!(diagnostic.primary().span().len(), RECURSIVE_CALL.len());
}

#[test]
fn changing_key_recursion_is_independent_of_a_shared_instances_first_caller() {
    const RECURSIVE_CALL: &str = "again<M + 1>()";
    let sources = [
        "func shared<M: Int32>() -> Int32 { return again<M + 1>() }\n\
         func again<N: Int32>() -> Int32 { return shared<N>() }\n\
         func through_shared() -> Int32 { return shared<0>() }\n\
         func through_again() -> Int32 { return again<0>() }\n",
        "func shared<M: Int32>() -> Int32 { return again<M + 1>() }\n\
         func again<N: Int32>() -> Int32 { return shared<N>() }\n\
         func through_again() -> Int32 { return again<0>() }\n\
         func through_shared() -> Int32 { return shared<0>() }\n",
    ];

    for source in sources {
        let expected_start = source
            .find(RECURSIVE_CALL)
            .expect("the changing-key call should occur in each source order");
        let program = lower_with_prelude(source);
        let error = plan_monomorphic_specializations(&program)
            .expect_err("both root orders expose the same changing-key call path");
        let [diagnostic] = error.diagnostics() else {
            panic!("the shared recursive graph should produce one diagnostic")
        };
        assert_eq!(
            diagnostic.primary().span().start().offset(),
            expected_start,
            "the changing-key edge should own the diagnostic in either root order"
        );
        assert_eq!(diagnostic.primary().span().len(), RECURSIVE_CALL.len());
    }
}

#[test]
fn unsupported_runtime_materialization_is_a_focused_readiness_diagnostic() {
    const MATERIALIZED_TERM: &str = "N";
    let source = "func value<N: Type>() -> Type { return N }\n\
                  func caller() -> Type { return value<Int32>() }\n";
    let expected_start = source
        .find("return N")
        .expect("the materialized term should occur in the fixture")
        + "return ".len();
    let program = lower(source);
    let error = plan_monomorphic_specializations(&program)
        .expect_err("the current native runtime cannot materialize a type as a value");
    let [diagnostic] = error.diagnostics() else {
        panic!("unsupported materialization should emit one readiness diagnostic")
    };

    assert_eq!(
        diagnostic.message(),
        "native specialization cannot materialize this compile-time value"
    );
    assert_eq!(diagnostic.primary().span().start().offset(), expected_start);
    assert_eq!(diagnostic.primary().span().len(), MATERIALIZED_TERM.len());
}

#[derive(Debug, Eq, PartialEq)]
struct NamedPlan {
    roots: Vec<String>,
    instances: Vec<String>,
    calls: Vec<(String, String)>,
}

fn named_plan(program: &GenericLIRProgram, plan: &MonomorphizationPlan) -> NamedPlan {
    let mut roots = plan
        .roots()
        .iter()
        .map(|root| {
            let instance = plan
                .instance(*root)
                .expect("a plan root should resolve its reserved instance");
            function_name(program, instance.key().template()).to_owned()
        })
        .collect::<Vec<_>>();
    let mut instances = plan
        .instances()
        .iter()
        .map(|instance| function_name(program, instance.key().template()).to_owned())
        .collect::<Vec<_>>();
    let mut calls = plan
        .instances()
        .iter()
        .flat_map(|instance| {
            let caller = function_name(program, instance.key().template()).to_owned();
            instance.calls().iter().map(move |call| {
                let target = match call.target() {
                    PlannedCallable::Function(target) => {
                        let target = plan
                            .instance(target)
                            .expect("a planned function call should resolve its target instance");
                        function_name(program, target.key().template()).to_owned()
                    }
                    PlannedCallable::ForeignFunction(target) => {
                        let target = plan
                            .foreign_function(target)
                            .expect("a planned foreign call should resolve its target");
                        format!("foreign {}", target.display_name())
                    }
                    PlannedCallable::CompilerOperation(target) => {
                        let target = plan
                            .compiler_operation(target)
                            .expect("a planned compiler operation should resolve its target");
                        let source = program
                            .compiler_operation_declaration(target.source())
                            .expect("a planned compiler operation retains its source");
                        format!("compiler operation {}", source.kind().qualified_name())
                    }
                    PlannedCallable::KernelIntrinsic(intrinsic) => format!("{intrinsic:?}"),
                };
                (caller.clone(), target)
            })
        })
        .collect::<Vec<_>>();

    roots.sort();
    instances.sort();
    calls.sort();
    NamedPlan {
        roots,
        instances,
        calls,
    }
}

fn instances_named(
    program: &GenericLIRProgram,
    plan: &MonomorphizationPlan,
    expected_name: &str,
) -> usize {
    plan.instances()
        .iter()
        .filter(|instance| function_name(program, instance.key().template()) == expected_name)
        .count()
}

fn function_name(program: &GenericLIRProgram, template: GenericLIRFunctionID) -> &str {
    let function = program
        .function(template)
        .expect("a specialization key should name a program-owned function template");
    let declaration = program
        .declaration(function.declaration())
        .expect("a function template should resolve its declaration");
    program
        .binding(declaration.binding())
        .expect("a function declaration should resolve its logical binding")
        .name()
        .text()
        .expect("source functions in this contract should be named")
}

fn plan(program: &GenericLIRProgram) -> MonomorphizationPlan {
    plan_monomorphic_specializations(program).unwrap_or_else(|error| {
        panic!(
            "the contract source should have a finite specialization plan: {:?}",
            error.diagnostics()
        )
    })
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the specialization-planning contract source should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free planning fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("specialization-planning-contract.lace", text)
}

/// Checks source-level operator use through the compiler driver's embedded prelude.
///
/// Specialization planning consumes already-checked declaration identity. Only
/// fixtures containing ordinary `+` syntax need this setup; kernel-only planner
/// contracts continue to use `lower` so their reachable inventories stay local.
fn lower_with_prelude(text: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_id = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_id = sources.add_source("specialization-planning-contract.lace", text);
    let prelude = parse_source(&sources, prelude_id);
    let user = parse_source(&sources, user_id);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and specialization-planning contract source should check");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free prelude fixture should lower to generic LIR")
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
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
