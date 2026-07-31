//! Discovery and aggregate reporting for compiler fixture tests.
//!
//! The fixture harness lives in a separate module because process ownership,
//! timeout handling, and directive parsing form a substantial contract of their
//! own. This file intentionally stays focused on finding every fixture and
//! presenting all failures and target-bounded non-applicability in one result.

#[path = "compiler_fixtures/harness.rs"]
mod harness;

use std::{
    fs,
    path::{Path, PathBuf},
};

#[test]
fn compiler_fixtures() {
    let workspace_root = workspace_root();
    let fixtures_root = workspace_root.join("tests/fixtures/compiler");
    let filter = std::env::var("LACE_FIXTURE_FILTER").ok();
    let fixtures = discover_fixture_files(&fixtures_root, filter.as_deref());

    assert!(
        !fixtures.is_empty(),
        "no compiler fixtures discovered under {}",
        fixtures_root.display()
    );

    let mut failures = Vec::new();
    let mut non_applicable = Vec::new();
    for fixture in &fixtures {
        match harness::run_fixture(&workspace_root, fixture) {
            Ok(harness::FixtureOutcome::Passed) => {}
            Ok(outcome @ harness::FixtureOutcome::NotApplicable(_)) => {
                non_applicable.push(format!(
                    "{} ({})",
                    fixture.display(),
                    outcome
                        .non_applicability_name()
                        .expect("matched non-applicable outcome")
                ));
            }
            Err(failure) => failures.push(format!("{}:\n{failure}", fixture.display())),
        }
    }

    if !non_applicable.is_empty() {
        eprintln!(
            "compiler fixtures not applicable to the selected host target:\n{}",
            non_applicable.join("\n")
        );
    }

    assert!(
        failures.is_empty(),
        "compiler fixture failures:\n\n{}",
        failures.join("\n\n")
    );
}

fn discover_fixture_files(fixtures_root: &Path, filter: Option<&str>) -> Vec<PathBuf> {
    let mut fixtures = Vec::new();
    discover_fixture_files_in(fixtures_root, filter, &mut fixtures);
    fixtures.sort();
    fixtures
}

fn discover_fixture_files_in(
    fixtures_root: &Path,
    filter: Option<&str>,
    fixtures: &mut Vec<PathBuf>,
) {
    let Ok(entries) = fs::read_dir(fixtures_root) else {
        return;
    };

    for entry in entries {
        let entry = entry.expect("fixture directory entries should be readable");
        let path = entry.path();

        if path.is_dir() {
            discover_fixture_files_in(&path, filter, fixtures);
            continue;
        }

        if !is_lace_fixture(&path) {
            continue;
        }

        if filter.is_some_and(|filter| !path.to_string_lossy().contains(filter)) {
            continue;
        }

        fixtures.push(path);
    }
}

fn is_lace_fixture(path: &Path) -> bool {
    let file_name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("");
    file_name.ends_with(".lace") || file_name.ends_with(".lace.md")
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discovery_keeps_native_sidecars_out_of_the_fixture_sequence() {
        let sandbox = tempfile::tempdir().expect("fixture-discovery sandbox");
        let fixture = sandbox.path().join("explicit-link.lace");
        let sidecar = sandbox.path().join("explicit-link.c");
        fs::write(&fixture, "// RUN: true\n").expect("write Lace fixture");
        fs::write(&sidecar, "int marker(void) { return 0; }\n").expect("write C sidecar");

        let discovered = discover_fixture_files(sandbox.path(), None);

        assert_eq!(discovered, [fixture]);
        assert!(sidecar.is_file(), "the ignored sidecar should still exist");
    }
}
