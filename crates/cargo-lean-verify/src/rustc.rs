use crate::core::CompilerDiagnostic;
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

pub fn rust_files(metadata: &Metadata) -> Vec<PathBuf> {
    rust_files_with_options(metadata, &[], false)
}

pub fn rust_files_with_options(metadata: &Metadata, cargo_args: &[String], include_tests: bool) -> Vec<PathBuf> {
    let mut files = BTreeSet::new();
    for package in selected_packages(metadata, cargo_args) {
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
    files.into_iter().collect()
}

fn selected_packages<'a>(metadata: &'a Metadata, cargo_args: &[String]) -> Vec<&'a cargo_metadata::Package> {
    let mut requested = Vec::new();
    let mut workspace_flag = false;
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
        } else if arg == "--workspace" || arg == "--all" {
            workspace_flag = true;
        }
    }
    let members: Vec<&cargo_metadata::Package> = metadata
        .packages
        .iter()
        .filter(|p| metadata.workspace_members.iter().any(|m| m == &p.id))
        .collect();
    if !requested.is_empty() {
        return members
            .into_iter()
            .filter(|p| requested.iter().any(|name| p.name == *name))
            .collect();
    }
    if !workspace_flag && let Some(root) = metadata.root_package() {
        return vec![root];
    }
    members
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
            out.insert(path);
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
    for package in selected_packages(metadata, cargo_args) {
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

fn forward_rustc_feature_args(cargo_args: &[String]) -> Vec<String> {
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
}
