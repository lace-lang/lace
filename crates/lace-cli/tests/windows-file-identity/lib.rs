//! Windows file identity tests for hosts without the Windows LLVM libraries.
//!
//! Compile the CLI's file identity module directly so the harness exercises
//! the production Win32 calls and shares the module's unit tests.

#![cfg(all(windows, test))]

#[path = "../../src/cli/file_identity.rs"]
mod file_identity;

use std::{env, path::PathBuf};

use file_identity::FileIdentity;

/// Checks legacy file identity using a live WSL share with known file relationships.
#[test]
#[ignore = "requires the WSL fixture described in README.md"]
fn compares_live_wsl_legacy_file_identities() {
    let read_identity = |variable: &str| {
        let path = env::var_os(variable)
            .map(PathBuf::from)
            .unwrap_or_else(|| panic!("set {variable} to the fixture UNC path"));
        FileIdentity::read(&path)
            .unwrap_or_else(|error| {
                panic!("identity lookup for {variable} at {path:?} failed ({error})")
            })
            .unwrap_or_else(|| panic!("{variable} at {path:?} must identify a file"))
    };

    let source = read_identity("LACE_WSL_IDENTITY_SOURCE");
    let same = read_identity("LACE_WSL_IDENTITY_SOURCE");
    let hard_link = read_identity("LACE_WSL_IDENTITY_HARD_LINK");
    let distinct = read_identity("LACE_WSL_IDENTITY_DISTINCT");

    assert_eq!(source.is_same_file(&same), Ok(true));
    // A shared index under different names does not identify a WSL mount.
    let reason = source
        .is_same_file(&hard_link)
        .expect_err("the matching index under two names is ambiguous");
    assert!(reason.contains("matching WSL file indexes"), "{reason}");
    assert_eq!(source.is_same_file(&distinct), Ok(false));
}
