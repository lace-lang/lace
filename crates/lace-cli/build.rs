use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-env-changed=LACE_VERSION");
    watch_git_state();

    let version = env::var("LACE_VERSION").unwrap_or_else(|_| git_version());
    println!("cargo:rustc-env=LACE_VERSION={version}");
}

fn git_version() -> String {
    let exact_tag = git(&[
        "describe",
        "--tags",
        "--exact-match",
        "--match",
        "v[0-9]*",
        "HEAD",
    ]);
    let base_tag = exact_tag.clone().or_else(|| {
        git(&[
            "describe",
            "--tags",
            "--abbrev=0",
            "--match",
            "v[0-9]*",
            "HEAD",
        ])
    });
    let short_hash = git(&["rev-parse", "--short=8", "HEAD"]);
    let dirty = git_is_dirty();
    let hash_status = match (short_hash, dirty) {
        (Some(hash), true) => format!("{hash}.dirty"),
        (Some(hash), false) => hash,
        (None, true) => "dirty".to_owned(),
        (None, false) => "unknown".to_owned(),
    };

    match (exact_tag, base_tag, dirty) {
        (Some(tag), _, false) => tag,
        (Some(tag), _, true) => format!("{tag}+{hash_status}"),
        (None, Some(tag), _) => format!("{tag}+{hash_status}"),
        (None, None, _) => hash_status,
    }
}

fn git(args: &[&str]) -> Option<String> {
    let output = Command::new("git").args(args).output().ok()?;

    if !output.status.success() {
        return None;
    }

    let text = String::from_utf8(output.stdout).ok()?;
    let trimmed = text.trim();

    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.to_owned())
    }
}

fn git_is_dirty() -> bool {
    Command::new("git")
        .args(["status", "--porcelain", "--untracked-files=normal"])
        .output()
        .ok()
        .filter(|output| output.status.success())
        .is_some_and(|output| !output.stdout.is_empty())
}

fn watch_git_state() {
    let Some(git_dir) = git(&["rev-parse", "--git-dir"]) else {
        return;
    };
    let Some(common_dir) = git(&["rev-parse", "--git-common-dir"]) else {
        return;
    };

    for path in [
        PathBuf::from(&git_dir).join("HEAD"),
        PathBuf::from(&git_dir).join("index"),
        PathBuf::from(&common_dir).join("packed-refs"),
        PathBuf::from(common_dir).join("refs"),
    ] {
        println!("cargo:rerun-if-changed={}", path.display());
    }
}
