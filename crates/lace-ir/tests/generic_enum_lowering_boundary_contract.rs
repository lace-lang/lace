//! Generic enum templates stop at the Generic-LIR publication boundary.
//!
//! Semantic checking owns their generic telescope, canonical applications, and
//! source-stable case inventory. Generic LIR does not yet have an enum-template
//! or applied-enum representation, so lowering must reject the complete checked
//! program before it can accidentally erase the selected substitutions.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::lower_checked_program;
use lace_sema::{check_module, CheckedProgram};

#[test]
fn a_checked_generic_enum_is_rejected_atomically_before_generic_lir() {
    let source = "enum Result<Value, Error> {\n\
                      case Success(Value)\n\
                      case Failure(Error)\n\
                  }\n\
                  func success() -> Result<Int32, Bool> {\n\
                      return Result<Int32, Bool>.Success(7)\n\
                  }\n";
    let checked = checked_program(source);
    let error = lower_checked_program(&checked)
        .expect_err("generic enum meaning cannot enter Generic LIR yet");
    let [diagnostic] = error.diagnostics() else {
        panic!(
            "one generic enum template should produce one capability diagnostic: {:#?}",
            error.diagnostics(),
        );
    };

    assert_eq!(
        diagnostic.message(),
        "generic LIR cannot represent a generic enum template",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this enum and its applied values remain valid checked semantic meaning",
    );
}

fn checked_program(text: &str) -> CheckedProgram {
    let module = StandardKernelModule::parse(file!(), text);
    check_module(module.kernel_input(), module.module())
        .expect("the generic enum lowering-boundary fixture should pass semantic checking")
}
