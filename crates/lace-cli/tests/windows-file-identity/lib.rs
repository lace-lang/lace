//! Windows file identity tests for hosts without the Windows LLVM libraries.
//!
//! Compile the CLI's file identity module directly so the harness exercises
//! the production Win32 calls and shares the module's unit tests.
//! The live tests look up files on the native Windows volume and, with an
//! opt-in fixture, on a WSL share that supplies legacy file indexes.

#![cfg(all(windows, test))]

#[path = "../../src/cli/file_identity.rs"]
mod file_identity;

use std::path::{Component, Path, PathBuf, Prefix};
use std::{env, fs, io, process};

use file_identity::FileIdentity;

/// Exercises metadata handles for native Windows files and the null device.
#[test]
fn compares_live_windows_files_and_skips_null_device() {
    let fixture = LocalFixture::create();
    let [source, hard_link, distinct] =
        LocalFixture::FILES.map(|name| fixture.directory.join(name));
    fs::write(&source, b"Lace source").expect("write fixture source");
    fs::hard_link(&source, &hard_link).expect("create fixture hard link");
    fs::write(&distinct, b"Lace source").expect("write distinct fixture with the same bytes");

    let source_identity = existing_identity(&source);
    assert_eq!(
        source_identity.is_same_file(&existing_identity(&source)),
        Ok(true),
        "a repeated path identifies the source"
    );
    assert_eq!(
        source_identity.is_same_file(&existing_identity(&hard_link)),
        Ok(true),
        "the hard link identifies the source"
    );
    assert_eq!(
        source_identity.is_same_file(&existing_identity(&distinct)),
        Ok(false),
        "the separate file does not identify the source"
    );
    assert!(FileIdentity::read(Path::new("NUL"))
        .expect("look up the null device")
        .is_none());
}

/// Checks legacy file identity using a live WSL share with known file relationships.
#[test]
#[ignore = "requires the WSL fixture described in README.md"]
fn compares_live_wsl_legacy_file_identities() {
    let fixture_path = |variable: &str| {
        env::var_os(variable)
            .map(PathBuf::from)
            .unwrap_or_else(|| panic!("set {variable} to the fixture UNC path"))
    };
    let source_path = fixture_path("LACE_WSL_IDENTITY_SOURCE");
    let share_root = source_path.ancestors().last().expect("fixture share root");
    let Some(Component::Prefix(prefix)) = share_root.components().next() else {
        panic!("fixture must have a UNC share root: {source_path:?}");
    };
    assert!(
        matches!(prefix.kind(), Prefix::UNC(..) | Prefix::VerbatimUNC(..)),
        "fixture must have a UNC share root: {source_path:?}"
    );
    let is_pipe_namespace = file_identity::share_root_is_pipe_namespace(share_root)
        .unwrap_or_else(|error| panic!("inspect WSL share root {share_root:?}: {error}"));
    assert!(
        !is_pipe_namespace,
        "WSL fixture root {share_root:?} must be a disk share"
    );

    let source = existing_identity(&source_path);
    let same = existing_identity(&source_path);
    let hard_link = existing_identity(&fixture_path("LACE_WSL_IDENTITY_HARD_LINK"));
    let distinct = existing_identity(&fixture_path("LACE_WSL_IDENTITY_DISTINCT"));

    assert_eq!(source.is_same_file(&same), Ok(true));
    // A shared index under different names does not identify a WSL mount.
    let reason = source
        .is_same_file(&hard_link)
        .expect_err("the matching index under two names is ambiguous");
    assert!(reason.contains("matching WSL file indexes"), "{reason}");
    assert_eq!(source.is_same_file(&distinct), Ok(false));
}

fn existing_identity(path: &Path) -> FileIdentity {
    FileIdentity::read(path)
        .unwrap_or_else(|error| panic!("identity lookup for {path:?} failed ({error})"))
        .unwrap_or_else(|| panic!("{path:?} must identify a file"))
}

/// Owns a temporary directory for the three native file identity cases.
struct LocalFixture {
    directory: PathBuf,
}

impl LocalFixture {
    const FILES: [&str; 3] = ["source.lace", "hard-link.lace", "distinct.lace"];

    fn create() -> Self {
        let temp_dir = env::temp_dir();
        for suffix in 0..64 {
            let directory = temp_dir.join(format!("lace-file-identity-{}-{suffix}", process::id()));
            match fs::create_dir(&directory) {
                Ok(()) => return Self { directory },
                // A previous process may have left a directory with this name.
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create fixture directory {directory:?}: {error}"),
            }
        }
        panic!("could not reserve a file identity fixture under {temp_dir:?}");
    }
}

impl Drop for LocalFixture {
    fn drop(&mut self) {
        for name in Self::FILES {
            let _ = fs::remove_file(self.directory.join(name));
        }
        let _ = fs::remove_dir(&self.directory);
    }
}
