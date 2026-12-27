//! Builds and runs planned tests in a temporary copy of the workspace.
use super::generate::{Plan, PlannedTest, insert, line_range};
use crate::core::{TempTestResult, TempTestStatus};
use crate::rustc;
use anyhow::{Context, Result};
use cargo_metadata::{Metadata, Package, TargetKind};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Read, Seek};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct Options {
    /// Leave the generated workspace on disk.
    pub keep: bool,
    /// Limit for each test process.
    pub timeout: Duration,
}

#[derive(Debug)]
pub struct Outcome {
    pub results: Vec<TempTestResult>,
    /// Where the generated workspace was left, if it was kept.
    pub kept_at: Option<PathBuf>,
}

pub fn run(metadata: &Metadata, cargo_args: &[String], plan: Plan, options: &Options) -> Result<Outcome> {
    let Plan { tests, skipped } = plan;
    let mut results = Vec::new();
    let mut kept_at = None;
    let mut by_package: BTreeMap<String, (&Package, Vec<PlannedTest>)> = BTreeMap::new();
    for test in tests {
        match owning_package(metadata, &test.file) {
            Some(package) => by_package.entry(package.id.repr.clone()).or_insert((package, Vec::new())).1.push(test),
            None => results.push(test.result(TempTestStatus::Skipped, "file is not in a workspace member's library or binary")),
        }
    }
    if !by_package.is_empty() {
        let copy = WorkspaceCopy::create(metadata)?;
        for (package, tests) in by_package.into_values() {
            results.extend(run_package(&copy, package, cargo_args, tests, options)?);
        }
        if options.keep {
            kept_at = Some(copy.dir.keep());
        }
    }
    results.extend(skipped);
    results.sort_by_key(|r| r.status);
    Ok(Outcome { results, kept_at })
}

/// The member whose library or binary sources contain `file`.
fn owning_package<'a>(metadata: &'a Metadata, file: &Path) -> Option<&'a Package> {
    metadata
        .packages
        .iter()
        .filter(|p| metadata.workspace_members.contains(&p.id))
        .filter(|p| {
            p.targets.iter().any(|t| {
                t.kind.iter().any(|k| matches!(k, TargetKind::Lib | TargetKind::Bin))
                    && t.src_path.as_std_path().parent().is_some_and(|dir| file.starts_with(dir))
            })
        })
        .max_by_key(|p| p.manifest_path.as_str().len())
}

struct WorkspaceCopy {
    dir: tempfile::TempDir,
    /// Directory in the user's tree that `dir` mirrors.
    base: PathBuf,
    root: PathBuf,
    /// Reused between runs so dependencies are only compiled once.
    target_dir: PathBuf,
}

impl WorkspaceCopy {
    fn create(metadata: &Metadata) -> Result<Self> {
        let workspace = metadata.workspace_root.as_std_path();
        // Path dependencies outside the workspace are copied too, keeping relative paths valid.
        let mut roots = vec![workspace.to_path_buf()];
        roots.extend(
            metadata
                .packages
                .iter()
                .filter(|p| p.source.is_none())
                .filter_map(|p| p.manifest_path.as_std_path().parent())
                .filter(|dir| !dir.starts_with(workspace))
                .map(Path::to_path_buf),
        );
        let mut base = workspace.to_path_buf();
        while !roots.iter().all(|r| r.starts_with(&base)) {
            if !base.pop() {
                anyhow::bail!("path dependencies are on a different drive than the workspace");
            }
        }
        let dir = tempfile::Builder::new().prefix("lean-verify-").tempdir().context("cannot create a temporary directory")?;
        let target = metadata.target_directory.as_std_path();
        for root in &roots {
            let to = dir.path().join(root.strip_prefix(&base)?);
            copy_tree(root, &to, target).with_context(|| format!("cannot copy {}", root.display()))?;
        }
        Ok(Self {
            root: dir.path().join(workspace.strip_prefix(&base)?),
            dir,
            base,
            target_dir: target.join("lean-verify-temp-tests"),
        })
    }

    fn mirrored(&self, path: &Path) -> Result<PathBuf> {
        Ok(self.dir.path().join(path.strip_prefix(&self.base)?))
    }
}

fn copy_tree(from: &Path, to: &Path, target_dir: &Path) -> std::io::Result<()> {
    fs::create_dir_all(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        if path == target_dir || matches!(name.to_str(), Some(".git" | ".lake" | "node_modules")) {
            continue;
        }
        let kind = entry.file_type()?;
        if kind.is_dir() {
            copy_tree(&path, &to.join(&name), target_dir)?;
        } else if path.is_file() {
            // Reading and writing, unlike `fs::copy`, does not carry over read-only flags.
            fs::write(to.join(&name), fs::read(&path)?)?;
        }
    }
    Ok(())
}

fn run_package(
    copy: &WorkspaceCopy,
    package: &Package,
    cargo_args: &[String],
    mut tests: Vec<PlannedTest>,
    options: &Options,
) -> Result<Vec<TempTestResult>> {
    let mut results = Vec::new();
    // A test that does not compile would take the others down with it, so drop
    // the offenders and rebuild until the package compiles.
    let executables = loop {
        if tests.is_empty() {
            return Ok(results);
        }
        let texts = write_tests(copy, &tests)?;
        let build = build(copy, package, cargo_args)?;
        if build.success {
            break build.executables;
        }
        let mut rejected: BTreeMap<String, String> = BTreeMap::new();
        for error in &build.errors {
            for (file, line) in &error.locations {
                let file = copy.root.join(file);
                for test in &tests {
                    if copy.mirrored(&test.file)? == file
                        && line_range(&texts[&test.file], &test.module).is_some_and(|(a, b)| (a..=b).contains(line))
                    {
                        rejected.entry(test.module.clone()).or_insert_with(|| error.message.clone());
                    }
                }
            }
        }
        if rejected.is_empty() {
            let reason = build.errors.first().map_or("cargo test --no-run failed", |e| e.message.as_str());
            results.extend(tests.iter().map(|t| t.result(TempTestStatus::Skipped, format!("the package's test build failed: {reason}"))));
            restore(copy, &tests)?;
            return Ok(results);
        }
        let (bad, good): (Vec<_>, Vec<_>) = tests.into_iter().partition(|t| rejected.contains_key(&t.module));
        restore(copy, &bad)?;
        results.extend(bad.iter().map(|t| {
            t.result(TempTestStatus::Skipped, format!("generated inputs do not compile: {}", rejected[&t.module]))
        }));
        tests = good;
    };

    let cwd = copy.mirrored(package.manifest_path.as_std_path())?;
    let cwd = cwd.parent().unwrap_or(&copy.root);
    let mut available = Vec::new();
    for executable in &executables {
        let listing = execute(Command::new(executable).args(["--list", "--format", "terse"]).current_dir(cwd), options.timeout)?;
        for line in listing.stdout.lines() {
            if let Some(name) = line.strip_suffix(": test") {
                available.push((executable, name.to_owned()));
            }
        }
    }
    for test in &tests {
        let suffix = format!("{}::__lv_probe", test.module);
        let found = available.iter().find(|(_, name)| *name == suffix || name.ends_with(&format!("::{suffix}")));
        let Some((executable, name)) = found else {
            results.push(test.result(TempTestStatus::Skipped, "not compiled for this target or feature set"));
            continue;
        };
        // One process per test, so an abort or a hang cannot affect the others.
        let mut command = Command::new(executable);
        command.args([name.as_str(), "--exact", "--nocapture", "--test-threads=1"]).current_dir(cwd);
        let finished = execute(&mut command, options.timeout)?;
        results.push(classify(test, &finished, options.timeout));
    }
    Ok(results)
}

fn write_tests(copy: &WorkspaceCopy, tests: &[PlannedTest]) -> Result<BTreeMap<PathBuf, String>> {
    let files: BTreeSet<&PathBuf> = tests.iter().map(|t| &t.file).collect();
    let mut texts = BTreeMap::new();
    for file in files {
        let own: Vec<&PlannedTest> = tests.iter().filter(|t| &t.file == file).collect();
        let text = insert(&fs::read_to_string(file)?, &own);
        fs::write(copy.mirrored(file)?, &text)?;
        texts.insert(file.clone(), text);
    }
    Ok(texts)
}

fn restore(copy: &WorkspaceCopy, tests: &[PlannedTest]) -> Result<()> {
    for test in tests {
        fs::write(copy.mirrored(&test.file)?, fs::read(&test.file)?)?;
    }
    Ok(())
}

struct BuildError {
    message: String,
    locations: Vec<(PathBuf, usize)>,
}

struct Build {
    success: bool,
    executables: Vec<PathBuf>,
    errors: Vec<BuildError>,
}

fn build(copy: &WorkspaceCopy, package: &Package, cargo_args: &[String]) -> Result<Build> {
    let mut command = Command::new("cargo");
    command.args(["test", "--no-run", "--message-format=json", "--quiet", "--bins"]);
    if package.targets.iter().any(|t| t.kind.iter().any(|k| matches!(k, TargetKind::Lib))) {
        command.arg("--lib");
    }
    command.arg("--manifest-path").arg(copy.mirrored(package.manifest_path.as_std_path())?);
    command.arg("--target-dir").arg(&copy.target_dir);
    // The standard library's undefined-behaviour checks need debug assertions.
    command.args(rustc::forward_rustc_feature_args(cargo_args).iter().filter(|a| *a != "--release"));
    for profile in ["DEV", "TEST"] {
        command.env(format!("CARGO_PROFILE_{profile}_DEBUG_ASSERTIONS"), "true");
        command.env(format!("CARGO_PROFILE_{profile}_OVERFLOW_CHECKS"), "true");
    }
    let output = command.current_dir(&copy.root).stdin(Stdio::null()).output().context("failed to start cargo test")?;
    let mut build = Build { success: output.status.success(), executables: Vec::new(), errors: Vec::new() };
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let Ok(value) = serde_json::from_str::<Value>(line) else { continue };
        match value["reason"].as_str() {
            Some("compiler-artifact") if value["profile"]["test"] == true => {
                build.executables.extend(value["executable"].as_str().map(PathBuf::from));
            }
            Some("compiler-message") if value["message"]["level"] == "error" => {
                let message = &value["message"];
                let spans = message["spans"].as_array().into_iter().flatten();
                build.errors.push(BuildError {
                    message: message["message"].as_str().unwrap_or("compiler error").to_owned(),
                    locations: spans
                        .filter_map(|s| Some((PathBuf::from(s["file_name"].as_str()?), s["line_start"].as_u64()? as usize)))
                        .collect(),
                });
            }
            _ => {}
        }
    }
    if !build.success && build.errors.is_empty() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let message = stderr.lines().find(|l| l.starts_with("error")).unwrap_or("cargo test --no-run failed").to_owned();
        build.errors.push(BuildError { message, locations: Vec::new() });
    }
    Ok(build)
}

struct Finished {
    /// `None` when the process was stopped at the time limit.
    status: Option<ExitStatus>,
    stdout: String,
    stderr: String,
}

fn execute(command: &mut Command, timeout: Duration) -> Result<Finished> {
    // Files instead of pipes: a chatty test cannot block on a full pipe.
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    command.stdin(Stdio::null()).stdout(stdout.try_clone()?).stderr(stderr.try_clone()?).env("RUST_BACKTRACE", "0");
    let mut child = command.spawn().context("failed to start a temporary test")?;
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break Some(status);
        }
        if started.elapsed() >= timeout {
            child.kill()?;
            child.wait()?;
            break None;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let read = |file: &mut fs::File| -> Result<String> {
        let mut bytes = Vec::new();
        file.rewind()?;
        file.read_to_end(&mut bytes)?;
        Ok(String::from_utf8_lossy(&bytes).into_owned())
    };
    Ok(Finished { status, stdout: read(&mut stdout)?, stderr: read(&mut stderr)? })
}

fn classify(test: &PlannedTest, finished: &Finished, timeout: Duration) -> TempTestResult {
    let mut current = None;
    let mut panics: Vec<(String, String)> = Vec::new();
    let mut excluded = 0usize;
    let mut completed = 0usize;
    let mut done = false;
    let mut message = String::new();
    let mut in_panic = false;
    for line in finished.stderr.lines() {
        if let Some(input) = line.strip_prefix("@@lv-start ") {
            current = Some(input.to_owned());
            message.clear();
        } else if line == "@@lv-ok" {
            completed += 1;
        } else if line == "@@lv-excluded" {
            excluded += 1;
        } else if line == "@@lv-panic" {
            completed += 1;
            panics.push((current.clone().unwrap_or_default(), message.clone()));
        } else if line == "@@lv-done" {
            done = true;
        } else if line.starts_with("thread '") && line.contains(" panicked at ") {
            in_panic = true;
        } else if in_panic || (message.is_empty() && !line.trim().is_empty()) {
            // The line after the panic header is the panic message; without a
            // panic, the first line is what the runtime said before aborting.
            message = line.trim().to_owned();
            in_panic = false;
        }
    }
    let with_input = |status, detail: String, input: Option<String>| {
        let mut result = test.result(status, detail);
        result.cases = completed;
        result.input = input;
        result
    };
    let Some(status) = finished.status else {
        let detail = format!("stopped after {}s without finishing", timeout.as_secs());
        return with_input(TempTestStatus::Inconclusive, detail, current);
    };
    if !done {
        if message.contains("memory allocation of") {
            return with_input(TempTestStatus::Inconclusive, message, current);
        }
        let detail = if message.is_empty() { format!("process ended with {status}") } else { format!("{message} ({status})") };
        return with_input(TempTestStatus::Crashed, detail, current);
    }
    if completed == 0 {
        return with_input(TempTestStatus::Inconclusive, format!("all {excluded} inputs were excluded by `@requires`"), None);
    }
    if let Some((input, message)) = panics.first() {
        let detail = format!("panicked for {} of {completed} inputs: {message}", panics.len());
        return with_input(TempTestStatus::Panicked, detail, Some(input.clone()));
    }
    let detail = if excluded > 0 { format!("{excluded} more excluded by `@requires`") } else { String::new() };
    with_input(TempTestStatus::Passed, detail, None)
}
