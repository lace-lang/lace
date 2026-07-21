//! Public contracts for materializing planned type specializations.
//!
//! Planning identifies the exact generic instances that native lowering needs.
//! Type specialization then clones each planned template once, replaces its
//! symbolic runtime types, remaps its local values, and rewrites calls to the
//! linkage identity of the planned target. The partial representation remains
//! internal until the fully monomorphic boundary is sealed, so these contracts
//! inspect its deterministic public dump.

use std::collections::HashSet;

use lace_ir::{dump_type_specialized_lir, plan_monomorphic_specializations, GenericLIRProgram};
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
fn nominal_planning_follows_transitive_fields_without_copying_unused_definitions() {
    let program = lower(
        "struct Unused { let ignored: Bool }\n\
         struct Outer { let inner: Inner }\n\
         struct Inner { let value: Int32 }\n\
         func preserve(value: Outer) -> Outer { return value }\n",
    );
    let [unused, outer, inner] = program.struct_definitions() else {
        panic!("the fixture should publish three generic-LIR definitions")
    };
    let plan = plan_monomorphic_specializations(&program)
        .expect("the nominal field graph should have a finite concrete closure");

    assert!(plan
        .struct_instances()
        .iter()
        .all(|instance| instance.key().source() != unused.id()));
    let outer_instance = plan
        .struct_instances()
        .iter()
        .find(|instance| instance.key().source() == outer.id())
        .expect("the function signature should reserve Outer");
    let inner_instance = plan
        .struct_instances()
        .iter()
        .find(|instance| instance.key().source() == inner.id())
        .expect("Outer's field closure should transitively reserve Inner");
    let [closed_inner] = outer_instance.fields() else {
        panic!("Outer should retain its one exact closed field")
    };
    assert_eq!(closed_inner.source(), outer.fields()[0].id());
    assert_eq!(closed_inner.type_(), inner_instance.key().type_());
}

#[test]
fn nominal_definitions_and_aggregate_operations_specialize_as_one_exact_graph() {
    let source = "struct Unused { let ignored: Bool }\n\
                  struct Outer { var inner: Inner\n let marker: Unit }\n\
                  struct Inner { var value: Int32 }\n\
                  func make(value: Int32) -> Outer {\n\
                      return Outer(inner: Inner(value: value), marker: ())\n\
                  }\n\
                  func replace(input: Outer, replacement: Int32) -> Int32 {\n\
                      var current = input\n\
                      current.inner.value = replacement\n\
                      return current.inner.value\n\
                  }\n";
    let first = specialized_dump(source);
    let second = specialized_dump(source);

    assert_eq!(
        first, second,
        "nominal reservation and forward field references must be deterministic"
    );
    assert!(
        !first.contains("struct Unused"),
        "unused generic-LIR definitions must not enter the native reachability graph"
    );
    assert!(first.contains(
        "struct Outer [type: Outer]\n  var inner: Inner\n  let marker: Unit\n\
         struct Inner [type: Inner]\n  var value: Int32\n"
    ));

    let functions = parse_functions(&first);
    let make = only_function_named(&functions, "make");
    assert_body_line(make, "%1 = construct Inner(value: %0) : Inner");
    assert_body_line(make, "%2 = unit : Unit");
    assert_body_line(make, "%3 = construct Outer(inner: %1, marker: %2) : Outer");

    let replace = only_function_named(&functions, "replace");
    for operation in [
        "%2 = project Outer.inner from %0 : Inner",
        "%3 = update Inner.value in %2 with %1 : Inner",
        "%4 = update Outer.inner in %0 with %3 : Outer",
        "%5 = project Outer.inner from %4 : Inner",
        "%6 = project Inner.value from %5 : Int32",
    ] {
        assert_body_line(replace, operation);
    }
}

#[test]
fn a_direct_type_application_specializes_signatures_values_and_call_results() {
    let dump = specialized_dump(
        "func identity<T>(value: T) -> T { return value }\n\
         func caller(value: Int32) -> Int32 { return identity<Int32>(value) }\n",
    );
    let functions = parse_functions(&dump);
    let identity = only_function_named(&functions, "identity");
    let caller = only_function_named(&functions, "caller");

    assert_eq!(identity.signature, "(%0: Int32) -> Int32");
    assert_body_line(identity, "return %0");
    assert_eq!(caller.signature, "(%0: Int32) -> Int32");
    assert_single_returned_call(caller, &identity.linkage, "%0", "Int32");
}

#[test]
fn a_generic_local_remains_an_ssa_alias_after_type_specialization() {
    let dump = specialized_dump(
        "func identity<T>(value: T) -> T {\n\
             let local = value\n\
             return local\n\
         }\n\
         func main() -> Int32 { return identity<Int32>(17) }\n",
    );
    let functions = parse_functions(&dump);
    let identity = only_function_named(&functions, "identity");
    let main = only_function_named(&functions, "main");

    assert_eq!(identity.signature, "(%0: Int32) -> Int32");
    assert_body_line(identity, "return %0");
    assert_single_returned_call(main, &identity.linkage, "%0", "Int32");
}

#[test]
fn unit_values_calls_and_aliases_survive_type_specialization() {
    let source = "alias Done = Unit\n\
                  func identity<T>(value: T) -> T { return value }\n\
                  func explicit() -> Done { return () }\n\
                  func bare() -> Unit { return }\n\
                  func implicit() -> Done {}\n\
                  func calls(value: Done) -> Unit {\n\
                      explicit()\n\
                      bare()\n\
                      implicit()\n\
                      return identity<Unit>(value)\n\
                  }\n";
    let first = specialized_dump(source);
    let second = specialized_dump(source);
    let functions = parse_functions(&first);
    let explicit = only_function_named(&functions, "explicit");
    let bare = only_function_named(&functions, "bare");
    let implicit = only_function_named(&functions, "implicit");
    let identity = only_function_named(&functions, "identity");
    let calls = only_function_named(&functions, "calls");

    assert_eq!(first, second, "Unit specialization must be deterministic");
    for completion in [explicit, bare, implicit] {
        assert_eq!(completion.signature, "() -> Unit");
        assert_body_line(completion, "%0 = unit : Unit");
        assert_body_line(completion, "return %0");
    }
    assert_eq!(identity.signature, "(%0: Unit) -> Unit");
    assert_body_line(identity, "return %0");
    assert_eq!(calls.signature, "(%0: Unit) -> Unit");
    assert_body_line(calls, &format!("%1 = call {}() : Unit", explicit.linkage));
    assert_body_line(calls, &format!("%2 = call {}() : Unit", bare.linkage));
    assert_body_line(calls, &format!("%3 = call {}() : Unit", implicit.linkage));
    assert_body_line(calls, &format!("%4 = call {}(%0) : Unit", identity.linkage));
    assert_body_line(calls, "return %4");
}

#[test]
fn a_concrete_type_forwards_through_a_generic_calling_a_generic() {
    let dump = specialized_dump(
        "func identity<T>(value: T) -> T { return value }\n\
         func relay<U>(value: U) -> U { return identity<U>(value) }\n\
         func caller(value: Int32) -> Int32 { return relay<Int32>(value) }\n",
    );
    let functions = parse_functions(&dump);
    let identity = only_function_named(&functions, "identity");
    let relay = only_function_named(&functions, "relay");
    let caller = only_function_named(&functions, "caller");

    assert_eq!(identity.signature, "(%0: Int32) -> Int32");
    assert_eq!(relay.signature, "(%0: Int32) -> Int32");
    assert_single_returned_call(relay, &identity.linkage, "%0", "Int32");
    assert_single_returned_call(caller, &relay.linkage, "%0", "Int32");
    assert!(
        !dump.contains(": T") && !dump.contains(": U"),
        "specialized runtime type positions must not retain source binders:\n{dump}"
    );
}

#[test]
fn inferred_and_explicit_equal_requests_materialize_one_shared_instance() {
    let dump = specialized_dump(
        "func identity<T>(value: T) -> T { return value }\n\
         func inferred(value: Int32) -> Int32 { return identity(value) }\n\
         func explicit(value: Int32) -> Int32 { return identity<Int32>(value) }\n",
    );
    let functions = parse_functions(&dump);
    let identity = only_function_named(&functions, "identity");
    let inferred = only_function_named(&functions, "inferred");
    let explicit = only_function_named(&functions, "explicit");

    assert_eq!(identity.signature, "(%0: Int32) -> Int32");
    assert_single_returned_call(inferred, &identity.linkage, "%0", "Int32");
    assert_single_returned_call(explicit, &identity.linkage, "%0", "Int32");
}

#[test]
fn int32_and_int_requests_materialize_distinct_typed_instances() {
    let dump = specialized_dump(
        "func identity<T>(value: T) -> T { return value }\n\
         func use_i32(value: Int32) -> Int32 { return identity(value) }\n\
         func use_int(value: Int) -> Int { return identity(value) }\n",
    );
    let functions = parse_functions(&dump);
    let identities = functions_named(&functions, "identity");
    assert_eq!(
        identities.len(),
        2,
        "Int32 and Int require separate identity instances:\n{dump}"
    );
    let identity_i32 = only_function_with_signature(&identities, "(%0: Int32) -> Int32");
    let identity_int = only_function_with_signature(&identities, "(%0: Int) -> Int");

    assert_ne!(
        identity_i32.linkage, identity_int.linkage,
        "distinct canonical keys require distinct linkage identities"
    );
    assert_single_returned_call(
        only_function_named(&functions, "use_i32"),
        &identity_i32.linkage,
        "%0",
        "Int32",
    );
    assert_single_returned_call(
        only_function_named(&functions, "use_int"),
        &identity_int.linkage,
        "%0",
        "Int",
    );
}

#[test]
fn same_key_recursion_targets_the_one_materialized_instance() {
    let dump = specialized_dump(
        "func loop<T>(value: T) -> T { return loop<T>(value) }\n\
         func caller(value: Int32) -> Int32 { return loop<Int32>(value) }\n",
    );
    let functions = parse_functions(&dump);
    let loop_ = only_function_named(&functions, "loop");
    let caller = only_function_named(&functions, "caller");

    assert_eq!(loop_.signature, "(%0: Int32) -> Int32");
    assert_single_returned_call(loop_, &loop_.linkage, "%0", "Int32");
    assert_single_returned_call(caller, &loop_.linkage, "%0", "Int32");
}

#[test]
fn display_and_linkage_are_deterministic_across_independent_lowerings() {
    let source = "func identity<T>(value: T) -> T { return value }\n\
                  func use_i32(value: Int32) -> Int32 { return identity(value) }\n\
                  func use_int(value: Int) -> Int { return identity(value) }\n\
                  func main() -> Int32 { return identity<Int32>(0) }\n";
    let first = specialized_dump(source);
    let second = specialized_dump(source);

    assert_eq!(
        first, second,
        "display and linkage must not contain program or plan-owner identity"
    );
    let functions = parse_functions(&first);
    let linkage_names = functions
        .iter()
        .map(|function| function.linkage.as_str())
        .collect::<HashSet<_>>();
    assert_eq!(
        linkage_names.len(),
        functions.len(),
        "every materialized instance needs one distinct linkage symbol:\n{first}"
    );

    let main = only_function_named(&functions, "main");
    assert_eq!(main.linkage, "main");
    assert_eq!(main.signature, "() -> Int32");
    let identity_i32 = only_function_with_signature(
        &functions_named(&functions, "identity"),
        "(%0: Int32) -> Int32",
    );
    assert_single_returned_call(main, &identity_i32.linkage, "%0", "Int32");
}

#[test]
fn unrelated_declaration_order_does_not_rename_a_specialization() {
    let helper = "func helper<T>(value: T) -> T { return value }\n";
    let identity = "func identity<T>(value: T) -> T { return value }\n";
    let caller = "func caller(value: Int32) -> Int32 { return identity(value) }\n";
    let helper_first = specialized_dump(&format!("{helper}{identity}{caller}"));
    let helper_last = specialized_dump(&format!("{identity}{caller}{helper}"));

    let helper_first_functions = parse_functions(&helper_first);
    let helper_last_functions = parse_functions(&helper_last);
    let helper_first_identity = only_function_named(&helper_first_functions, "identity");
    let helper_last_identity = only_function_named(&helper_last_functions, "identity");

    assert_eq!(
        helper_first_identity.linkage, helper_last_identity.linkage,
        "linkage must describe the specialization, not source-arena positions"
    );
}

#[test]
fn distinct_value_arguments_materialize_distinct_integer_constants() {
    let dump = specialized_dump(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func three() -> Int32 { return value<3>() }\n\
         func four() -> Int32 { return value<4>() }\n",
    );
    let functions = parse_functions(&dump);
    let values = functions_named(&functions, "value");
    assert_eq!(
        values.len(),
        2,
        "distinct values require distinct instances"
    );
    let three_value = only_function_containing(&values, "%0 = integer 3 : Int32");
    let four_value = only_function_containing(&values, "%0 = integer 4 : Int32");

    assert_ne!(three_value.linkage, four_value.linkage);
    assert_single_returned_call(
        only_function_named(&functions, "three"),
        &three_value.linkage,
        "",
        "Int32",
    );
    assert_single_returned_call(
        only_function_named(&functions, "four"),
        &four_value.linkage,
        "",
        "Int32",
    );
    assert!(
        !dump.contains("pending-materialize"),
        "successful value specialization must contain only runtime instructions:\n{dump}"
    );
}

#[test]
fn canonical_folding_shares_one_instance_and_materializes_the_folded_value() {
    let dump = specialized_dump_with_prelude(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func offset<M: Int32>() -> Int32 { return value<M + 1>() }\n\
         func from_sum() -> Int32 { return offset<3>() }\n\
         func from_literal() -> Int32 { return value<4>() }\n",
    );
    let functions = parse_functions(&dump);
    let values = functions_named(&functions, "value");
    let [value] = values.as_slice() else {
        panic!("definitionally equal arguments should share one value instance: {values:#?}")
    };

    assert_body_line(value, "%0 = integer 4 : Int32");
    assert_single_returned_call(
        only_function_named(&functions, "from_literal"),
        &value.linkage,
        "",
        "Int32",
    );
    assert_single_returned_call(
        only_function_named(&functions, "offset"),
        &value.linkage,
        "",
        "Int32",
    );
}

#[test]
fn concrete_and_forwarded_evidence_retain_one_exact_requirement_map() {
    let dump = specialized_dump(
        "interface Unary { func apply(value: This) -> This }\n\
         implement Unary for Int32 {\n\
             func apply(value: Int32) -> Int32 { return value }\n\
         }\n\
         func inner<T: Unary>(value: T) -> T { return value }\n\
         func outer<U: Unary>(value: U) -> U { return inner(value) }\n\
         func through_outer(value: Int32) -> Int32 { return outer(value) }\n\
         func direct(value: Int32) -> Int32 { return inner(value) }\n",
    );
    let functions = parse_functions(&dump);
    let inner = only_function_named(&functions, "inner");
    let outer = only_function_named(&functions, "outer");
    let inner_evidence = only_evidence_line(inner);
    let outer_evidence = only_evidence_line(outer);

    assert_eq!(
        inner_evidence, outer_evidence,
        "direct and abstractly forwarded evidence must close to one witness"
    );
    assert!(inner_evidence.contains("Unary<Int32>"));
    assert!(inner_evidence.contains("apply"));
    assert!(
        inner_evidence.contains(" -> apply"),
        "the retained witness must name the already-selected requirement target: {inner_evidence}"
    );
}

#[test]
fn a_selected_conversion_becomes_exact_function_and_kernel_calls() {
    let dump = specialized_dump_with_prelude(
        "func caller(value: Int32) -> Int32 { let _ = value as Int; return 0 }\n",
    );
    let functions = parse_functions(&dump);
    let caller = only_function_named(&functions, "caller");
    let conversion = only_function_named(&functions, "convert_implicitly");

    assert_body_line(
        caller,
        &format!("%1 = call {}(%0) : Int", conversion.linkage),
    );
    assert_body_line(conversion, "%1 = call kernel::widen_int32_to_int(%0) : Int");
    assert_body_line(caller, "%2 = integer 0 : Int32");
    assert_body_line(caller, "return %2");
}

#[derive(Debug, Eq, PartialEq)]
struct DumpFunction {
    name: String,
    linkage: String,
    signature: String,
    body: Vec<String>,
}

fn parse_functions(dump: &str) -> Vec<DumpFunction> {
    let mut functions = Vec::new();
    let mut current = None;
    let mut in_struct_definition = false;

    for line in dump.lines() {
        if let Some(header) = line.strip_prefix("function ") {
            in_struct_definition = false;
            if let Some(function) = current.take() {
                functions.push(function);
            }
            let (name, linkage_and_signature) = header
                .split_once(" [linkage: ")
                .unwrap_or_else(|| panic!("function heading should identify its linkage: {line}"));
            let (linkage, signature) = linkage_and_signature
                .split_once(']')
                .unwrap_or_else(|| panic!("function heading should close its linkage: {line}"));
            current = Some(DumpFunction {
                name: name.to_owned(),
                linkage: linkage.to_owned(),
                signature: signature.trim().trim_end_matches(" {").to_owned(),
                body: Vec::new(),
            });
        } else if line.starts_with("struct ") {
            assert!(
                current.is_none(),
                "nominal definitions precede every specialized function"
            );
            in_struct_definition = true;
        } else if in_struct_definition && (line.starts_with("  let ") || line.starts_with("  var "))
        {
            continue;
        } else if let Some(function) = current.as_mut() {
            let line = line.trim();
            if !line.is_empty() && line != "}" {
                function.body.push(line.to_owned());
            }
        } else if !line.trim().is_empty() {
            panic!("type-specialized dump should begin with a function heading: {line}");
        }
    }
    if let Some(function) = current {
        functions.push(function);
    }
    assert!(
        !functions.is_empty(),
        "the specialized dump should contain functions"
    );
    functions
}

fn functions_named<'functions>(
    functions: &'functions [DumpFunction],
    expected_name: &str,
) -> Vec<&'functions DumpFunction> {
    functions
        .iter()
        .filter(|function| function.name == expected_name)
        .collect()
}

fn only_function_named<'functions>(
    functions: &'functions [DumpFunction],
    expected_name: &str,
) -> &'functions DumpFunction {
    let matching = functions_named(functions, expected_name);
    let [function] = matching.as_slice() else {
        panic!("expected one `{expected_name}` function, found {matching:#?}")
    };
    function
}

fn only_function_with_signature<'functions>(
    functions: &[&'functions DumpFunction],
    expected_signature: &str,
) -> &'functions DumpFunction {
    let matching = functions
        .iter()
        .copied()
        .filter(|function| function.signature == expected_signature)
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one function with signature `{expected_signature}`, found {matching:#?}")
    };
    function
}

fn only_function_containing<'functions>(
    functions: &[&'functions DumpFunction],
    expected_line: &str,
) -> &'functions DumpFunction {
    let matching = functions
        .iter()
        .copied()
        .filter(|function| function.body.iter().any(|line| line == expected_line))
        .collect::<Vec<_>>();
    let [function] = matching.as_slice() else {
        panic!("expected one function containing `{expected_line}`, found {matching:#?}")
    };
    function
}

fn assert_body_line(function: &DumpFunction, expected: &str) {
    assert!(
        function.body.iter().any(|line| line == expected),
        "`{}` should contain `{expected}`, found {:#?}",
        function.name,
        function.body
    );
}

fn only_evidence_line(function: &DumpFunction) -> &str {
    let evidence = function
        .body
        .iter()
        .filter(|line| line.starts_with("evidence "))
        .collect::<Vec<_>>();
    let [line] = evidence.as_slice() else {
        panic!(
            "`{}` should retain exactly one evidence line, found {evidence:#?}",
            function.name
        )
    };
    line
}

fn assert_single_returned_call(
    function: &DumpFunction,
    expected_target: &str,
    expected_arguments: &str,
    expected_result_type: &str,
) {
    let calls = function
        .body
        .iter()
        .filter(|line| line.contains(" = call "))
        .collect::<Vec<_>>();
    let [call] = calls.as_slice() else {
        panic!(
            "`{}` should contain one call, found {calls:#?}",
            function.name
        )
    };
    let (result, invocation) = call
        .split_once(" = call ")
        .expect("the selected body line should be a call");
    assert_eq!(
        invocation,
        format!("{expected_target}({expected_arguments}) : {expected_result_type}")
    );
    assert_body_line(function, &format!("return {result}"));
}

fn specialized_dump(text: &str) -> String {
    let program = lower(text);
    let plan = plan_monomorphic_specializations(&program)
        .expect("the type-specialization contract source should have a finite concrete plan");
    let dump = dump_type_specialized_lir(&program, &plan);
    assert_eq!(
        parse_functions(&dump).len(),
        plan.instances().len(),
        "every planned instance should be materialized exactly once:\n{dump}"
    );
    dump
}

fn specialized_dump_with_prelude(text: &str) -> String {
    let program = lower_with_prelude(text);
    let plan = plan_monomorphic_specializations(&program)
        .expect("the prelude-backed type-specialization contract should have a finite plan");
    dump_type_specialized_lir(&program, &plan)
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the type-specialization contract source should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free specialization fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("type-specialization-contract.lace", text)
}

fn lower_with_prelude(text: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_id = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_id = sources.add_source("type-specialization-prelude-contract.lace", text);
    let prelude = parse_source(&sources, prelude_id);
    let user = parse_source(&sources, user_id);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and type-specialization fixture should check");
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
