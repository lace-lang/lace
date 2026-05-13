use litcheck_filecheck::{
    litcheck::diagnostics::{FileName, SourceLanguage},
    Config, Test,
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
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

    let failures = fixtures
        .iter()
        .filter_map(|fixture| {
            run_fixture(&workspace_root, fixture)
                .err()
                .map(|failure| format!("{}:\n{failure}", fixture.display()))
        })
        .collect::<Vec<_>>();

    assert!(
        failures.is_empty(),
        "compiler fixture failures:\n\n{}",
        failures.join("\n\n")
    );
}

fn run_fixture(workspace_root: &Path, fixture_path: &Path) -> Result<(), String> {
    let fixture_source = fs::read_to_string(fixture_path)
        .map_err(|error| format!("failed to read fixture: {error}"))?;
    let run_commands = run_commands(&fixture_source);

    if run_commands.is_empty() {
        return Err("fixture has no RUN directives".to_string());
    }

    for run_command in run_commands {
        let producer_command = producer_command(&run_command)?;
        let producer_output = run_producer(workspace_root, fixture_path, producer_command)?;
        verify_output(fixture_path, &fixture_source, &producer_output)?;
    }

    Ok(())
}

fn run_commands(fixture_source: &str) -> Vec<String> {
    fixture_source
        .lines()
        .filter_map(|line| {
            let (_, command) = line.split_once("RUN:")?;
            Some(command.trim().to_string())
        })
        .collect()
}

#[derive(Debug, Clone, Copy)]
struct ProducerCommand<'a> {
    command: &'a str,
    expected_status: ExpectedStatus,
}

#[derive(Debug, Clone, Copy)]
enum ExpectedStatus {
    Success,
    Failure,
}

fn producer_command(run_command: &str) -> Result<ProducerCommand<'_>, String> {
    let Some((producer, checker)) = run_command.rsplit_once('|') else {
        return Err(format!(
            "RUN directive must pipe to %{{filecheck}}: {run_command}"
        ));
    };

    let checker = checker.trim();
    if checker != "%{filecheck} %s" && checker != "FileCheck %s" {
        return Err(format!(
            "unsupported fixture checker `{checker}`; expected `%{{filecheck}} %s`"
        ));
    }

    let producer = producer.trim();
    if producer.is_empty() {
        return Err(format!("RUN directive has no command: {run_command}"));
    }

    let Some(command) = producer.strip_prefix("not ") else {
        return Ok(ProducerCommand {
            command: producer,
            expected_status: ExpectedStatus::Success,
        });
    };

    let command = command.trim();
    if command.is_empty() {
        return Err(format!("`not` RUN directive has no command: {run_command}"));
    }

    Ok(ProducerCommand {
        command,
        expected_status: ExpectedStatus::Failure,
    })
}

fn run_producer(
    workspace_root: &Path,
    fixture_path: &Path,
    producer_command: ProducerCommand<'_>,
) -> Result<String, String> {
    let command = apply_substitutions(producer_command.command, fixture_path);
    let output = Command::new("sh")
        .arg("-c")
        .arg(&command)
        .current_dir(workspace_root)
        .output()
        .map_err(|error| format!("failed to run `{command}`: {error}"))?;

    match (producer_command.expected_status, output.status.success()) {
        (ExpectedStatus::Success, true) | (ExpectedStatus::Failure, false) => {}
        (ExpectedStatus::Success, false) => {
            return Err(format!(
                "command failed: {command}\nstatus: {}\nstdout:\n{}\nstderr:\n{}",
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        (ExpectedStatus::Failure, true) => {
            return Err(format!(
                "command succeeded but was expected to fail: {command}\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
    }

    String::from_utf8(output.stdout)
        .map_err(|error| format!("command produced non-UTF-8 stdout: {error}"))
}

fn apply_substitutions(command: &str, fixture_path: &Path) -> String {
    command
        .replace("%{lace}", &shell_quote(env!("CARGO_BIN_EXE_lace")))
        .replace("%s", &shell_quote(fixture_path.to_string_lossy().as_ref()))
}

fn verify_output(
    fixture_path: &Path,
    fixture_source: &str,
    producer_output: &str,
) -> Result<(), String> {
    let config = Config::default();
    let match_file = config.source_manager().load(
        SourceLanguage::Unknown,
        FileName::from(fixture_path.to_string_lossy().into_owned()),
        fixture_source.to_string(),
    );
    let input_file = config.source_manager().load(
        SourceLanguage::Unknown,
        FileName::from(format!("{}.stdout", fixture_path.display())),
        producer_output.to_string(),
    );
    let mut test = Test::new(match_file, &config);

    test.verify(input_file)
        .map(|_| ())
        .map_err(|error| format!("{error:?}"))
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

fn shell_quote(value: &str) -> String {
    format!("'{}'", value.replace('\'', "'\"'\"'"))
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
