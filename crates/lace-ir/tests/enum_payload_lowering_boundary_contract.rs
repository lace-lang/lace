//! Black-box boundary between payload-capable HIR and payload-free generic LIR.
//!
//! Semantic checking deliberately accepts and preserves enum payload values
//! before generic LIR has a representation for them. Lowering must reject the
//! complete payload-bearing declaration inventory atomically—including dormant
//! declarations—rather than silently dropping slots from definitions or
//! construction instructions.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::StandardKernelModule;
use lace_ir::lower_checked_program;
use lace_sema::check_module;

#[test]
fn lowering_rejects_dormant_and_constructed_payload_enums_once_per_owner() {
    let text = "enum Dormant { case Value(Int32) }\n\
                enum Used { case Value(value: Int32) }\n\
                func make() -> Used { return Used.Value(value: 1) }\n";
    let module = StandardKernelModule::parse(file!(), text);
    let checked = check_module(module.kernel_input(), module.module())
        .expect("payload declarations and construction should reach checked HIR");
    let error = lower_checked_program(&checked)
        .expect_err("generic LIR must not erase either payload-bearing enum");
    let [dormant, used] = error.diagnostics() else {
        panic!("each payload-bearing enum should receive one readiness diagnostic");
    };

    assert_eq!(
        dormant.message(),
        "generic LIR does not support payload-bearing enum `Dormant` yet"
    );
    assert_eq!(
        used.message(),
        "generic LIR does not support payload-bearing enum `Used` yet"
    );
    assert_eq!(source_text(dormant.primary().span(), text), "Dormant");
    assert_eq!(source_text(used.primary().span(), text), "Used");
    for diagnostic in error.diagnostics() {
        assert_eq!(
            diagnostic.primary().message(),
            "this enum contains payload values the current generic-LIR representation cannot preserve"
        );
        assert!(diagnostic.notes().iter().any(|note| {
            note.message()
                .contains("semantic checking and HIR preserve this declaration")
                && note.message().contains("capability limitation")
        }));
        assert!(
            !diagnostic.message().contains("case") && diagnostic.secondary_labels().is_empty(),
            "the global boundary diagnoses the owning enum without exposing case payload details",
        );
    }
}

fn source_text(span: lace_source::Span, text: &str) -> &str {
    &text[span.start().offset()..span.end().offset()]
}
