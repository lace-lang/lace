//! Foreign-boundary contracts for structural tuple types.
//!
//! A tuple has an ordinary Lace runtime representation but no promised C
//! aggregate ABI. Foreign signature checking must therefore reject the same
//! canonical tuple type in both parameter and result positions, independent of
//! whether source uses parenthesized or authenticated named type syntax.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::{check_module, SemanticError};
use lace_source::Span;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

#[test]
fn tuple_parameters_and_results_do_not_acquire_a_foreign_aggregate_abi() {
    if !host_supports_c_foreign_calls() {
        return;
    }

    for (source, offending_type) in [
        (
            "foreign(\"C\", symbol: \"consume\") unsafe func consume(\
                 value: (Int32, Unit)\
             );\n",
            "(Int32, Unit)",
        ),
        (
            "foreign(\"C\", symbol: \"produce\") unsafe func produce() \
                 -> Tuple<Int32, Unit>;\n",
            "Tuple<Int32, Unit>",
        ),
    ] {
        let error = check_error(source);
        let diagnostic = only_diagnostic(&error);

        assert_eq!(
            diagnostic.message(),
            "type `Tuple<Int32, Unit>` is not admissible in a foreign function signature",
        );
        assert_eq!(
            diagnostic.primary().message(),
            "use exact Unit or an authenticated C/POSIX object carrier",
        );
        assert_span_matches(diagnostic.primary().span(), source, offending_type);
    }
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn check_error(source: &str) -> SemanticError {
    let module = StandardKernelModule::parse("tuple-foreign-abi-contract.lace", source);
    check_module(module.kernel_input(), module.module())
        .expect_err("a tuple in a foreign signature should be rejected")
}

fn only_diagnostic(error: &SemanticError) -> &lace_diagnostics::Diagnostic {
    let [diagnostic] = error.diagnostics() else {
        panic!("one inadmissible tuple position should produce one focused diagnostic");
    };
    diagnostic
}

fn assert_span_matches(span: Span, source: &str, spelling: &str) {
    let start = source
        .find(spelling)
        .unwrap_or_else(|| panic!("the fixture should contain `{spelling}`"));
    assert_eq!(span.start().offset(), start);
    assert_eq!(span.len(), spelling.len());
}
