//! Black-box compiler-driver argument contract for typed native link inputs.
//!
//! Representation tests in `lace-link` prove individual values, but the public
//! guarantee ultimately concerns the exact argument vector observed by a real
//! process. This test uses a deterministic fake driver with a capture path
//! derived from its own executable name, avoiding global environment mutation
//! and preserving interleaved cross-kind order through `Command` invocation.
//! Every path-bearing input is created in the sandbox first, so the process
//! boundary is exercised only after the public preflight contract succeeds.

#![cfg(unix)]

use lace_link::{
    link_executable, CompilerDriverFlavor, CompilerDriverSelection, LinkExecutableRequest,
    NativeLinkInput,
};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;

#[test]
fn fake_driver_observes_exact_input_boundaries_order_and_output_placement() {
    let sandbox = tempfile::tempdir().expect("fake-driver sandbox");
    let driver_path = sandbox.path().join("fake-cc");
    let mut argument_log = driver_path.as_os_str().to_os_string();
    argument_log.push(".arguments");
    let argument_log = PathBuf::from(argument_log);
    let script = r#"#!/bin/sh
set -eu
argument_log="${0}.arguments"
: > "$argument_log"
for argument do
  printf '%s\n' "$argument" >> "$argument_log"
done
"#;
    fs::write(&driver_path, script).expect("write fake compiler driver");
    let mut permissions = fs::metadata(&driver_path)
        .expect("fake driver metadata")
        .permissions();
    permissions.set_mode(0o755);
    fs::set_permissions(&driver_path, permissions).expect("make fake driver executable");

    fs::write(sandbox.path().join("-main.o"), []).expect("write leading-dash object");
    fs::write(sandbox.path().join("-support.a"), []).expect("write leading-dash archive");
    fs::create_dir(sandbox.path().join("-libs")).expect("create leading-dash search path");
    fs::write(sandbox.path().join("tail.o"), []).expect("write trailing object");

    let compiler_driver =
        CompilerDriverSelection::new(&driver_path, CompilerDriverFlavor::GNUCompatible);
    let request = LinkExecutableRequest::new(compiler_driver, "-program-output")
        .with_native_input(NativeLinkInput::object_file("-main.o", sandbox.path()))
        .with_native_input(NativeLinkInput::static_library_file(
            "-support.a",
            sandbox.path(),
        ))
        .with_native_input(NativeLinkInput::dynamic_library_name("-runtime"))
        .with_native_input(NativeLinkInput::library_search_path(
            "-libs",
            sandbox.path(),
        ))
        .with_native_input(NativeLinkInput::object_file("tail.o", sandbox.path()));

    link_executable(&request).expect("fake driver should accept request");

    let arguments = fs::read_to_string(&argument_log).expect("read fake-driver arguments");
    let expected = vec![
        sandbox.path().join("-main.o").display().to_string(),
        sandbox.path().join("-support.a").display().to_string(),
        "-l".to_owned(),
        "-runtime".to_owned(),
        "-L".to_owned(),
        sandbox.path().join("-libs").display().to_string(),
        sandbox.path().join("tail.o").display().to_string(),
        "-o".to_owned(),
        "-program-output".to_owned(),
    ];
    assert_eq!(arguments.lines().collect::<Vec<_>>(), expected);
}
