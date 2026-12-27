use crate::core::{CompilerConfig, CompilerDiagnostic};
use anyhow::{Context, Result};
use cargo_metadata::{Metadata, MetadataCommand, TargetKind};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub fn metadata(manifest_path: &Path) -> Result<Metadata> {
    Ok(MetadataCommand::new().manifest_path(manifest_path).exec()?)
}

/// Captures exact `rustc` version, host/target triple, build profile, forwarded
/// Cargo flags, and `Cargo.lock` blake3 hash for verification provenance.
pub fn capture_compiler_config(metadata: &Metadata, cargo_args: &[String], lean_version: Option<String>) -> CompilerConfig {
    let vv = Command::new("rustc")
        .arg("-Vv")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
        .unwrap_or_default();
    let rustc_version = vv.lines().next().unwrap_or("rustc (unknown)").trim().to_owned();
    let host_triple = vv
        .lines()
        .find_map(|l| l.strip_prefix("host: "))
        .unwrap_or("unknown")
        .trim()
        .to_owned();
    let target_triple = cargo_args
        .windows(2)
        .find_map(|w| if w[0] == "--target" { Some(w[1].clone()) } else { None })
        .or_else(|| cargo_args.iter().find_map(|a| a.strip_prefix("--target=").map(str::to_owned)))
        .unwrap_or(host_triple);
    let profile = if cargo_args.iter().any(|a| a == "--release") {
        "release".to_owned()
    } else {
        "dev".to_owned()
    };
    let lock_path = metadata.workspace_root.as_std_path().join("Cargo.lock");
    let cargo_lock_hash = fs::read(&lock_path).ok().map(|bytes| blake3::hash(&bytes).to_hex().to_string());
    CompilerConfig {
        rustc_version,
        lean_version,
        target_triple,
        profile,
        cargo_args: cargo_args.to_vec(),
        cargo_lock_hash,
        mir_hash: None,
    }
}

pub fn rust_files(metadata: &Metadata) -> Vec<PathBuf> {
    rust_files_with_options(metadata, &[], false)
}

pub fn rust_files_with_options(metadata: &Metadata, cargo_args: &[String], include_tests: bool) -> Vec<PathBuf> {
    let mut files = BTreeSet::new();
    let requested = requested_packages(cargo_args);
    for package in selected_packages(metadata, &requested) {
        for target in &package.targets {
            let is_prod = target.kind.iter().any(|kind| matches!(kind, TargetKind::Lib | TargetKind::Bin));
            let is_test = target.kind.iter().any(|kind| matches!(kind, TargetKind::Test | TargetKind::Example | TargetKind::Bench));
            if !is_prod && (!include_tests || !is_test) {
                continue;
            }
            let src_path = target.src_path.clone().into_std_path_buf();
            if src_path.is_file() {
                files.insert(src_path.clone());
            }
            if let Some(dir) = src_path.parent() {
                collect_rs_files(dir, include_tests, &mut files);
            }
        }
    }
    if requested.is_empty() {
        collect_omitted_workspace_crates(metadata.workspace_root.as_std_path(), include_tests, &mut files);
    }
    files.into_iter().collect()
}

fn requested_packages(cargo_args: &[String]) -> Vec<&str> {
    let mut requested = Vec::new();
    let mut take_pkg = false;
    for arg in cargo_args {
        if take_pkg {
            requested.push(arg.as_str());
            take_pkg = false;
            continue;
        }
        if arg == "-p" || arg == "--package" {
            take_pkg = true;
        } else if let Some(pkg) = arg.strip_prefix("--package=") {
            requested.push(pkg);
        }
    }
    requested
}

fn is_omitted_uniffi_name(name: &str) -> bool {
    matches!(
        name,
        "uniffi-rs" | "uniffi_rs" | "uniffi" | "uniffi-bindgen" | "uniffi_bindgen"
    )
}

fn selected_packages<'a>(metadata: &'a Metadata, requested: &[&str]) -> Vec<&'a cargo_metadata::Package> {
    let members: Vec<&cargo_metadata::Package> = metadata
        .packages
        .iter()
        .filter(|p| metadata.workspace_members.iter().any(|m| m == &p.id))
        .filter(|p| !is_omitted_uniffi_name(&p.name))
        .collect();
    if !requested.is_empty() {
        return members
            .into_iter()
            .filter(|p| requested.iter().any(|name| p.name == *name))
            .collect();
    }
    // Automatically scan all workspace members detected from Cargo.toml even when
    // `--workspace` is not passed (unless `-p`/`--package` narrows the scope).
    members
}

/// Scans `workspace_root` for `Cargo.toml` packages that may have been omitted from
/// `[workspace].members` (or `exclude`d in `Cargo.toml`) so real crates are never skipped.
fn collect_omitted_workspace_crates(dir: &Path, include_tests: bool, out: &mut BTreeSet<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().is_some_and(|n| {
                matches!(
                    n.to_str(),
                    Some("target" | ".git" | ".lake" | "node_modules" | "lean_workspace" | "uniffi-rs" | "uniffi_rs" | "uniffi" | "uniffi-bindgen" | "uniffi_bindgen")
                )
            }) {
                continue;
            }
            collect_omitted_workspace_crates(&path, include_tests, out);
        } else if path.file_name().is_some_and(|n| n == "Cargo.toml")
            && let Some(crate_dir) = path.parent()
            && fs::read_to_string(&path).is_ok_and(|toml| toml.contains("[package]"))
        {
            let src_dir = crate_dir.join("src");
            if src_dir.is_dir() {
                collect_rs_files(&src_dir, include_tests, out);
            }
            if include_tests {
                for extra in ["tests", "examples", "benches"] {
                    let sub = crate_dir.join(extra);
                    if sub.is_dir() {
                        collect_rs_files(&sub, true, out);
                    }
                }
            }
        }
    }
}

fn collect_rs_files(dir: &Path, include_tests: bool, out: &mut BTreeSet<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if !include_tests && path.file_name().is_some_and(|n| matches!(n.to_str(), Some("tests" | "examples" | "benches"))) {
                continue;
            }
            collect_rs_files(&path, include_tests, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            let is_uniffi_file = path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with(".uniffi.rs") || n == "uniffi.rs");
            if !is_uniffi_file {
                out.insert(path);
            }
        }
    }
}

/// Runs Cargo's compiler pipeline and consumes its machine-readable diagnostics.
pub fn cargo_check(manifest_path: &Path, cargo_args: &[String]) -> Result<(bool, Vec<CompilerDiagnostic>)> {
    let mut command = Command::new("cargo");
    command.arg("check").arg("--manifest-path").arg(manifest_path).arg("--message-format=json");
    command.args(cargo_args);
    command.stdout(Stdio::piped()).stderr(Stdio::inherit());
    let mut child = command.spawn().context("failed to start cargo check")?;
    let stdout = child.stdout.take().context("cargo check did not provide stdout")?;
    let mut diagnostics = Vec::new();
    for line in BufReader::new(stdout).lines() {
        let line = line?;
        let Ok(value) = serde_json::from_str::<Value>(&line) else { continue };
        if value.get("reason").and_then(Value::as_str) != Some("compiler-message") {
            continue;
        }
        let message = value.get("message").cloned().unwrap_or_default();
        diagnostics.push(CompilerDiagnostic {
            level: message.get("level").and_then(Value::as_str).unwrap_or("unknown").to_owned(),
            message: message.get("message").and_then(Value::as_str).unwrap_or("compiler diagnostic").to_owned(),
            rendered: message.get("rendered").and_then(Value::as_str).unwrap_or("").to_owned(),
        });
    }
    let status = child.wait()?;
    Ok((status.success(), diagnostics))
}

pub fn emit_mir_with_args(metadata: &Metadata, cargo_args: &[String]) -> Result<usize> {
    let forwarded = forward_rustc_feature_args(cargo_args);
    for package in selected_packages(metadata, &requested_packages(cargo_args)) {
        for target in &package.targets {
            let mode = if target.kind.iter().any(|kind| matches!(kind, TargetKind::Lib)) {
                Some("--lib")
            } else if target.kind.iter().any(|kind| matches!(kind, TargetKind::Bin)) {
                Some("--bin")
            } else {
                None
            };
            let Some(mode) = mode else { continue };
            let mut command = Command::new("cargo");
            command.arg("rustc").arg("--manifest-path").arg(package.manifest_path.as_std_path()).arg(mode);
            if mode == "--bin" {
                command.arg(&target.name);
            }
            command.args(&forwarded);
            command.arg("--").arg("--emit=mir");
            let status = command.status().with_context(|| format!("failed to start rustc MIR emission for {}", target.name))?;
            if !status.success() {
                anyhow::bail!("rustc MIR emission failed for {}", target.name);
            }
        }
    }
    Ok(mir_files(metadata).len())
}

pub fn mir_files(metadata: &Metadata) -> Vec<PathBuf> {
    let target_directory = metadata.target_directory.clone().into_std_path_buf().join("debug").join("deps");
    fs::read_dir(target_directory)
        .ok()
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "mir"))
        .collect()
}

pub(crate) fn forward_rustc_feature_args(cargo_args: &[String]) -> Vec<String> {
    let mut forwarded = Vec::new();
    let mut take_next = false;
    for arg in cargo_args {
        if take_next {
            forwarded.push(arg.clone());
            take_next = false;
            continue;
        }
        if matches!(arg.as_str(), "--features" | "-F" | "--target") {
            forwarded.push(arg.clone());
            take_next = true;
        } else if arg.starts_with("--features=")
            || arg.starts_with("--target=")
            || matches!(arg.as_str(), "--all-features" | "--no-default-features" | "--release")
        {
            forwarded.push(arg.clone());
        }
    }
    forwarded
}

#[cfg(test)]
mod tests {
    use super::forward_rustc_feature_args;

    #[test]
    fn filters_cargo_args_for_rustc() {
        let args = vec![
            "--all-targets".to_owned(),
            "--features".to_owned(),
            "foo,bar".to_owned(),
            "--all-features".to_owned(),
        ];
        assert_eq!(
            forward_rustc_feature_args(&args),
            vec!["--features", "foo,bar", "--all-features"]
        );
    }

    #[test]
    fn discovers_omitted_workspace_crates_unless_filtered_by_package() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        std::fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nresolver = \"2\"\nmembers = [\"crates/member_a\"]\n",
        )
        .unwrap();
        for (sub, name) in [("crates/member_a", "member_a"), ("crates/omitted_b", "omitted_b")] {
            let crate_dir = root.join(sub);
            std::fs::create_dir_all(crate_dir.join("src")).unwrap();
            std::fs::write(
                crate_dir.join("Cargo.toml"),
                format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
            )
            .unwrap();
            std::fs::write(crate_dir.join("src/lib.rs"), "pub fn f() -> u32 { 1 }\n").unwrap();
        }

        let meta = super::metadata(&root.join("Cargo.toml")).expect("metadata");
        let all = super::rust_files_with_options(&meta, &[], false);
        assert!(all.iter().any(|p| p.ends_with("member_a\\src\\lib.rs") || p.ends_with("member_a/src/lib.rs")));
        assert!(all.iter().any(|p| p.ends_with("omitted_b\\src\\lib.rs") || p.ends_with("omitted_b/src/lib.rs")));

        let only_a = super::rust_files_with_options(&meta, &["-p".to_owned(), "member_a".to_owned()], false);
        assert_eq!(only_a.len(), 1);
        assert!(only_a[0].ends_with("member_a\\src\\lib.rs") || only_a[0].ends_with("member_a/src/lib.rs"));
    }

    #[test]
    fn omits_uniffi_rs_crates_and_generated_files() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        std::fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nresolver = \"2\"\nmembers = [\"crates/app\", \"crates/uniffi-rs\"]\n",
        )
        .unwrap();
        for (sub, name) in [("crates/app", "app"), ("crates/uniffi-rs", "uniffi-rs")] {
            let crate_dir = root.join(sub);
            std::fs::create_dir_all(crate_dir.join("src")).unwrap();
            std::fs::write(
                crate_dir.join("Cargo.toml"),
                format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
            )
            .unwrap();
            std::fs::write(crate_dir.join("src/lib.rs"), "pub fn f() -> u32 { 1 }\n").unwrap();
        }
        std::fs::write(root.join("crates/app/src/bindings.uniffi.rs"), "pub unsafe fn raw() {}\n").unwrap();

        let meta = super::metadata(&root.join("Cargo.toml")).expect("metadata");
        let files = super::rust_files_with_options(&meta, &[], false);
        assert!(files.iter().any(|p| p.ends_with("app\\src\\lib.rs") || p.ends_with("app/src/lib.rs")));
        assert!(!files.iter().any(|p| p.to_string_lossy().contains("uniffi")));
    }
}
