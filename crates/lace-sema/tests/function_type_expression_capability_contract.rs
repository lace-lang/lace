//! Semantic guardrail for function-type syntax outside a type position.
//!
//! Direct, overloaded, and generic calls all implement external-label matching.
//! Runtime evaluation of a function-type expression remains a separate
//! capability: checking rejects that operation explicitly rather than
//! publishing erased meaning.
//!

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_sema::check_module;

#[test]
fn function_type_expressions_stop_at_the_runtime_value_boundary() {
    let module = parse_module("func main() { Func (in: Int32) -> Unit; }\n");
    let error = check_module(module.kernel_input(), module.module())
        .expect_err("a function-type expression cannot produce a runtime value");
    let [diagnostic] = error.diagnostics() else {
        panic!("the runtime-position boundary should emit one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "function-type expressions are only accepted in type positions"
    );
}

/// Parses one ordinary module chunk for capability-boundary checking.
///
fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse(file!(), text)
}
