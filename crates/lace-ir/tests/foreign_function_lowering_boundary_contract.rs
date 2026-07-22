//! Generic-LIR staging contracts for checked foreign calls.
//!
//! Every admitted foreign declaration crosses into generic LIR as inert
//! metadata, regardless of reachability. Dormant declarations may therefore
//! change generic presentation, bindings, and declaration arenas, but must not
//! change executable reachability, specialization, monomorphic output, LLVM,
//! or native dependencies. A call occurrence, including one whose entire
//! logical signature is Unit, needs the deferred later implementation call representation and
//! therefore stops at generic-LIR preflight. A call owns the representation
//! failure of its direct carrier operands, but a nested foreign call is a
//! distinct missing call capability and remains independently visible.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_monomorphic_lir, dump_monomorphization_plan, lower_checked_program, monomorphize_lir,
    plan_monomorphic_specializations,
};
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
    ParsedScrapSyntaxInput, SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";

#[test]
fn unused_foreign_metadata_does_not_change_executable_reachability() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let ordinary = check("func main() -> Int32 { return 0 }\n", false);
    let with_foreign = check(
        "foreign(\"C\", symbol: \"lace_tick\") unsafe func tick();\n\
         func main() -> Int32 { return 0 }\n",
        false,
    );

    let ordinary_lir =
        lower_checked_program(&ordinary).expect("ordinary main should lower to generic LIR");
    let foreign_lir = lower_checked_program(&with_foreign)
        .expect("an unused foreign declaration is not executable code");

    assert_eq!(
        ordinary_lir.functions().len(),
        foreign_lir.functions().len()
    );
    let ordinary_plan = plan_monomorphic_specializations(&ordinary_lir)
        .expect("ordinary main should have a finite specialization plan");
    let foreign_plan = plan_monomorphic_specializations(&foreign_lir)
        .expect("unused foreign metadata must not enter specialization planning");
    assert_eq!(
        dump_monomorphization_plan(&ordinary_lir, &ordinary_plan),
        dump_monomorphization_plan(&foreign_lir, &foreign_plan),
        "unused foreign metadata must not change planned reachability or instances",
    );

    let ordinary_monomorphic =
        monomorphize_lir(&ordinary_lir).expect("ordinary main should monomorphize");
    let foreign_monomorphic = monomorphize_lir(&foreign_lir)
        .expect("unused foreign metadata needs no monomorphic representation");
    assert_eq!(
        dump_monomorphic_lir(&ordinary_monomorphic),
        dump_monomorphic_lir(&foreign_monomorphic),
        "unused foreign metadata must not change sealed runtime code",
    );
}

#[test]
fn a_unit_only_runtime_call_occurrence_stops_at_the_issue_79_boundary() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check(
        "foreign(\"C\", symbol: \"lace_tick\") unsafe func tick();\n\
         func main() -> Int32 {\n\
             unsafe tick()\n\
             return 0\n\
         }\n",
        false,
    );
    let error = lower_checked_program(&checked)
        .expect_err("even a payload-free foreign call needs later implementation call lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("one foreign call occurrence should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot lower foreign function calls yet",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this call to foreign function `tick` (symbol `lace_tick`) requires foreign-call lowering",
    );
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("later implementation")));
}

#[test]
fn foreign_call_diagnostics_escape_symbol_controls_without_losing_unicode() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check(
        r#"foreign("C", symbol: "line\nquote\"backtick`separator\u{2028}paragraph\u{2029}slash\\é") unsafe func invoke();
func main() -> Int32 {
    unsafe invoke()
    return 0
}
"#,
        false,
    );
    let error = lower_checked_program(&checked)
        .expect_err("the control-bearing symbol still denotes a deferred foreign call");
    let [diagnostic] = error.diagnostics() else {
        panic!("one foreign call should produce one reader-safe diagnostic");
    };

    assert!(diagnostic
        .primary()
        .message()
        .contains(
            r#"foreign function `invoke` (symbol `line\nquote\"backtick\u{60}separator\u{2028}paragraph\u{2029}slash\\é`)"#,
        ));
    assert!(
        !diagnostic.primary().message().contains("line\nquote"),
        "the decoded line feed must not split the diagnostic label"
    );
    assert!(!diagnostic.primary().message().contains('\u{2028}'));
    assert!(!diagnostic.primary().message().contains('\u{2029}'));
}

#[test]
fn a_foreign_call_owns_carrier_operands_during_lir_preflight() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check(
        "import C\n\
         foreign(\"C\", symbol: \"lace_consume\") unsafe func consume(in value: C.Int);\n\
         func main() -> Int32 {\n\
             unsafe consume(in: 0)\n\
             return 0\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("later implementation foreign-call staging should precede carrier-child lowering");
    let [diagnostic] = error.diagnostics() else {
        panic!("the foreign call should suppress a duplicate C.Int literal diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot lower foreign function calls yet",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this call to foreign function `consume` (symbol `lace_consume`) requires foreign-call lowering",
    );
}

#[test]
fn every_foreign_call_occurrence_is_reported_without_publishing_partial_lir() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check(
        "foreign(\"C\", symbol: \"first_symbol\") unsafe func first();\n\
         foreign(\"C\", symbol: \"second_symbol\") unsafe func second();\n\
         func main() -> Int32 {\n\
             unsafe first()\n\
             unsafe second()\n\
             return 0\n\
         }\n",
        false,
    );
    let error = lower_checked_program(&checked)
        .expect_err("preflight should reject the complete foreign-call occurrence set");

    assert_eq!(error.diagnostics().len(), 2);
    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        [
            "generic LIR cannot lower foreign function calls yet",
            "generic LIR cannot lower foreign function calls yet",
        ],
    );
    assert!(error.diagnostics()[0]
        .primary()
        .message()
        .contains("`first` (symbol `first_symbol`)"));
    assert!(error.diagnostics()[1]
        .primary()
        .message()
        .contains("`second` (symbol `second_symbol`)"));
}

#[test]
fn a_nested_foreign_argument_retains_its_own_call_capability_diagnostic() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check(
        "foreign(\"C\", symbol: \"inner_symbol\") unsafe func inner();\n\
         foreign(\"C\", symbol: \"outer_symbol\") unsafe func outer(value: Unit);\n\
         func main() -> Int32 {\n\
             unsafe outer(unsafe inner())\n\
             return 0\n\
         }\n",
        false,
    );
    let error = lower_checked_program(&checked)
        .expect_err("nested foreign calls require two independent later implementation capabilities");

    assert_eq!(error.diagnostics().len(), 2);
    assert!(error.diagnostics()[0]
        .primary()
        .message()
        .contains("`outer` (symbol `outer_symbol`)"));
    assert!(error.diagnostics()[1]
        .primary()
        .message()
        .contains("`inner` (symbol `inner_symbol`)"));
}

#[test]
fn representable_target_carrier_storage_leaves_only_the_foreign_call_diagnostic() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check(
        "import C\n\
         foreign(\"C\", symbol: \"produce_symbol\") unsafe func produce() -> C.Int;\n\
         func main() -> Int32 {\n\
             let value: C.Int = unsafe produce()\n\
             return 0\n\
         }\n",
        true,
    );
    let error = lower_checked_program(&checked)
        .expect_err("foreign-call lowering remains a distinct later implementation capability");

    let [diagnostic] = error.diagnostics() else {
        panic!("representable carrier storage should leave one foreign-call diagnostic");
    };
    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot lower foreign function calls yet",
    );
    assert!(diagnostic
        .primary()
        .message()
        .contains("`produce` (symbol `produce_symbol`)"));
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn check(source: &str, activate_c: bool) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = activate_c.then(|| {
        parse_plain_module(&mut sources, "foreign-lowering-c.lace", C_SOURCE)
            .expect("the complete C target component should parse")
    });
    let primary = parse_plain_module(&mut sources, "foreign-lowering-primary.lace", source)
        .expect("the foreign lowering fixture should parse");
    let c_chunks = c
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(0, module.module())]);
    let primary_chunks = [ModuleSyntaxInput::new(1, primary.module())];
    let environment_modules = c_chunks
        .as_ref()
        .map(|chunks| {
            vec![EnvironmentModuleSyntaxInput::new(
                EnvironmentModuleRole::C,
                LogicalModuleSyntaxInput::new("C", chunks),
            )]
        })
        .unwrap_or_default();
    let known_modules = [KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C")];
    let available_modules = activate_c
        .then_some(EnvironmentModuleRole::C)
        .into_iter()
        .collect::<Vec<_>>();

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the foreign lowering fixture should pass semantic checking")
}
