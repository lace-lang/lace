//! Driver projection contracts for reachable native symbol evidence.
//!
//! Monomorphic LIR owns reachability, compatibility checking, and exact-symbol
//! canonicalization. The driver must publish that sealed decision without
//! re-deriving it from source declarations or backend text. These tests use
//! two distinct logical declarations for one compatible C ABI contract to
//! prove both first-reachability ordering and exact-symbol deduplication at the
//! public build boundary.

use std::fs;

use lace_driver::{compile_source_files, EmitKind, EnvironmentProfile};
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const REACHABLE_FOREIGN_SOURCE: &str = r#"import C

foreign("C", symbol: "lace_shared_helper") unsafe func first(
    before: Unit,
    value: C.Int,
    after: Unit
) -> C.Int;

foreign("C", symbol: "lace_shared_helper") unsafe func second(
    value: C.Int
) -> C.Int;

foreign("C", symbol: "lace_later_helper") unsafe func later() -> Unit;

func main() -> Int32
{
    let _ = unsafe first((), 7, ())
    let _ = unsafe second(8)
    unsafe later()
    return 0
}
"#;

#[test]
fn successful_native_compile_reports_each_reachable_exact_symbol_once() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("reachable-symbol driver sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, REACHABLE_FOREIGN_SOURCE).expect("write reachable foreign-call source");

    let compiled = compile_source_files(
        [&source_path],
        Target::Host,
        EnvironmentProfile::HostedNativeTest,
        EmitKind::Object,
    )
    .expect("unresolved symbols are valid in object output");

    assert_eq!(
        compiled
            .reachable_foreign_symbols()
            .iter()
            .map(|symbol| symbol.bytes())
            .collect::<Vec<_>>(),
        [
            b"lace_shared_helper".as_slice(),
            b"lace_later_helper".as_slice()
        ],
    );
    let [monomorphic] = compiled
        .monomorphic_programs()
        .expect("object emission seals one monomorphic program")
    else {
        panic!("one source input should seal one monomorphic program");
    };
    assert_eq!(monomorphic.reachable_foreign_symbol_contracts().len(), 2);
    assert_eq!(monomorphic.foreign_functions().len(), 3);
    assert_eq!(monomorphic.reachable_external_callables().len(), 3);
}

#[test]
fn generic_lir_success_does_not_publish_an_unsealed_symbol_inventory() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let sandbox = tempfile::tempdir().expect("unsealed-symbol driver sandbox");
    let source_path = sandbox.path().join("main.lace");
    fs::write(&source_path, REACHABLE_FOREIGN_SOURCE).expect("write generic foreign-call source");

    let compiled = compile_source_files(
        [&source_path],
        Target::Host,
        EnvironmentProfile::HostedNativeTest,
        EmitKind::LIR,
    )
    .expect("generic LIR emission should retain foreign calls structurally");

    assert!(compiled.lowered_programs().is_some());
    assert!(compiled.monomorphic_programs().is_none());
    assert!(compiled.reachable_foreign_symbols().is_empty());
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}
