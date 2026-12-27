use anyhow::Result;
use clap::Parser;
use lean_verify::core::{AnalysisIssue, Suggestion, TempTestStatus, ThreatModelSummary, VerificationObligation, VerificationReport};
use lean_verify::{cache, contract, diagnostics, lean, mir, perf, rustc, temp_tests, vcg};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;
use std::time::Duration;

#[derive(Parser, Debug)]
#[command(name = "cargo-lean-verify", about = "Verify Rust contracts using MIR-derived obligations, SMT, and Lean")]
struct Args {
    #[arg(long, default_value = "Cargo.toml")]
    manifest_path: PathBuf,
    #[arg(long, default_value = "lean")]
    lean: String,
    /// Emit rustc textual MIR artifacts (opt-in; avoids duplicating `cargo check`).
    #[arg(long, default_value_t = false)]
    emit_mir: bool,
    /// Print the full verification report as JSON for agents and CI.
    #[arg(long, default_value_t = false)]
    json: bool,
    /// Append the verification summary and claims/boundaries record as JSONL to `<path>`.
    #[arg(long)]
    jsonl: Option<PathBuf>,
    /// Include `tests/`, `examples/`, and `benches/` targets in analysis.
    #[arg(long, default_value_t = false)]
    include_tests: bool,
    /// Print all low-signal heuristic issues instead of only blocking and high-signal findings.
    #[arg(long, default_value_t = false)]
    verbose: bool,
    /// Print only failed checks and blocking errors (omits passing and unproven sections).
    #[arg(long, default_value_t = false)]
    failed_only: bool,
    /// Fail the run if unannotated `unsafe`, `asm!`, `transmute`, or `extern` blocks are found.
    #[arg(long, default_value_t = false)]
    deny_unsafe: bool,
    /// Treat all warnings (including unconfirmed checks and unsafe) as errors, like `clippy -D warnings`.
    #[arg(long = "deny-warnings", short = 'D', default_value_t = false)]
    deny_warnings: bool,
    /// Generate and run temporary tests for the reported unchecked boundaries.
    #[arg(long, default_value_t = false)]
    temp_tests: bool,
    /// Like `--temp-tests`, but leave the generated workspace on disk and print its path.
    #[arg(long, default_value_t = false)]
    keep_temp_tests: bool,
    /// Extra arguments forwarded to `cargo check`, for example `--all-targets` or `--features foo`.
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    cargo_args: Vec<String>,
}

fn parse_args() -> Args {
    let mut raw: Vec<String> = std::env::args().collect();
    // When invoked as `cargo lean-verify ...`, Cargo passes "lean-verify" as argv[1].
    if raw.get(1).is_some_and(|arg| arg == "lean-verify") {
        raw.remove(1);
    }
    let mut args = Args::parse_from(raw);
    // Everything after the first forwarded argument lands in `cargo_args`, so
    // `cargo lean-verify --workspace --temp-tests` would hand the flag to Cargo.
    args.cargo_args.retain(|arg| match arg.as_str() {
        "--temp-tests" => {
            args.temp_tests = true;
            false
        }
        "--keep-temp-tests" => {
            args.keep_temp_tests = true;
            false
        }
        _ => true,
    });
    args.temp_tests |= args.keep_temp_tests;
    args
}

fn main() -> Result<()> {
    let args = parse_args();
    let metadata = rustc::metadata(&args.manifest_path)?;
    let (compiled, compiler_diagnostics) = rustc::cargo_check(&args.manifest_path, &args.cargo_args)?;
    if !compiler_diagnostics.is_empty() {
        diagnostics::print_compiler_diagnostics(&compiler_diagnostics);
    }
    if !compiled {
        anyhow::bail!("cargo check failed; verification was not started");
    }
    let mut compiler_config = rustc::capture_compiler_config(
        &metadata,
        &args.cargo_args,
        lean::kernel_version(&args.lean),
    );
    if args.emit_mir {
        let mir_artifacts = rustc::emit_mir_with_args(&metadata, &args.cargo_args)?;
        let mut total_mir_asserts = 0usize;
        let mut total_mir_bbs = 0usize;
        let mut total_mir_drops = 0usize;
        let mut mir_hasher = blake3::Hasher::new();
        for mir_path in rustc::mir_files(&metadata) {
            if let Ok(text) = std::fs::read_to_string(&mir_path) {
                mir_hasher.update(text.as_bytes());
                let summary = mir::rustc_mir::parse_rustc_mir(&text);
                total_mir_asserts += summary.assert_sites.len();
                total_mir_bbs += summary.basic_blocks;
                total_mir_drops += summary.drop_terminators;
            }
        }
        compiler_config.mir_hash = Some(mir_hasher.finalize().to_hex().to_string());
        println!("lean-verify: emitted {mir_artifacts} compiler MIR artifact(s) ({total_mir_bbs} basic block(s), {total_mir_asserts} panic guard(s), {total_mir_drops} drop terminator(s))");
    }
    let root = metadata.workspace_root.clone().into_std_path_buf();
    let lean_audit = lean::audit_lean_suites(&root);
    if lean_audit.files > 0 {
        println!("lean-verify: audited {} Lean file(s) with {} theorem(s)", lean_audit.files, lean_audit.theorems);
    }
    let cache = cache::Cache::new(cache::default_cache_path(&root))?;
    let mut obligations = Vec::new();
    let mut issues = Vec::new();
    for hole in &lean_audit.holes {
        issues.push(AnalysisIssue {
            id: hole.clone(),
            message: "Lean proof suite contains an unproven hole (`sorry`, `admit`, or `axiom`)".to_owned(),
            line: 0,
            function: None,
            source: hole.clone(),
            unsupported: false,
            blocking: true,
            category: "lean_proof_hole".to_owned(),
            semantics: Some("All theorems in the Lean verification suite must be proved without `sorry`, `admit`, or unverified `axiom`".to_owned()),
            remediation: Some("Replace `sorry`/`admit` with a complete proof".to_owned()),
        });
    }
    let mut abstractly_proven = 0;
    let mut abstractly_proven_by_category = BTreeMap::new();
    let mut assumptions = Vec::new();
    let mut loop_work = Vec::new();
    let analyze_opts = mir::AnalyzeOptions {
        include_tests: args.include_tests,
        deny_unsafe: args.deny_unsafe,
    };
    let files = rustc::rust_files_with_options(&metadata, &args.cargo_args, args.include_tests);
    for file in &files {
        let analysis = mir::analyze_with_options(file, analyze_opts);
        if let Ok(source) = std::fs::read_to_string(file) {
            loop_work.extend(perf::candidates(&source).into_iter().map(|c| (file.clone(), c)));
        }
        obligations.extend(analysis.obligations.into_iter().map(contract::normalize));
        issues.extend(analysis.issues);
        assumptions.extend(analysis.assumptions);
        abstractly_proven += analysis.abstractly_proven;
        for (category, count) in analysis.abstractly_proven_by_category { *abstractly_proven_by_category.entry(category).or_default() += count; }
    }
    let (performance, issues): (Vec<_>, Vec<_>) = issues.into_iter().partition(AnalysisIssue::is_performance);
    let suggestions = suggestions(performance, loop_work, &args.lean);
    let groups = vcg::group_compatible(obligations);
    let total = groups.iter().map(Vec::len).sum();
    let unchecked_boundaries: Vec<String> = issues
        .iter()
        .filter(|i| i.is_unchecked_boundary())
        .map(|i| format!("{} [{}]: {}", i.id, i.category, i.message))
        .collect();
    let mut proven_claims: Vec<String> = abstractly_proven_by_category
        .iter()
        .map(|(cat, count)| format!("abstract_interp:{cat}={count}"))
        .collect();
    if lean_audit.theorems > 0 && lean_audit.holes.is_empty() {
        proven_claims.push(format!("lean_suite:{} theorems (0 holes)", lean_audit.theorems));
    }
    let threat_model = ThreatModelSummary {
        tcb: vec![
            "rustc + LLVM codegen".to_owned(),
            "Lean 4 kernel".to_owned(),
            "OS / hardware & extern \"C\" FFI".to_owned(),
        ],
        in_scope: vec![
            "unsafe Rust UB traps".to_owned(),
            "arithmetic/bounds/cast/concurrency invariants".to_owned(),
            "security/crypto/TLS/port/wallet/WebRTC guards".to_owned(),
            "Lean proof holes".to_owned(),
        ],
        out_of_scope: vec![
            "hardware side channels (Spectre/timing)".to_owned(),
            "LLVM backend miscompilations".to_owned(),
            "unverified external dependencies".to_owned(),
        ],
    };
    let mut report = VerificationReport {
        obligations: total,
        checked: 0,
        cached: 0,
        abstractly_proven,
        abstractly_proven_by_category,
        unproven: 0,
        unproven_by_category: BTreeMap::new(),
        unproven_examples: Vec::new(),
        failures: Vec::new(),
        issues,
        compiler_config,
        proven_claims,
        assumptions,
        unchecked_boundaries,
        threat_model,
        temp_tests: Vec::new(),
        suggestions,
    };
    let mut lean_pending = Vec::new();
    for group in groups {
        let representative = &group[0];
        if cache.contains(representative)? {
            report.cached += group.len();
            continue;
        }
        if lean::smt::try_prove(representative) == Some(true) {
            cache.insert(representative)?;
            report.checked += group.len();
            continue;
        }
        if representative.description.starts_with("automatic condition ") && representative.proposition.ends_with("(False)") || representative.proposition == "False" {
            report.unproven += group.len();
            let category = obligation_category(representative);
            *report.unproven_by_category.entry(category).or_default() += group.len();
            if report.unproven_examples.len() < 20 {
                report.unproven_examples.push(format!("{} | {} | goal: `{}`", representative.id, representative.description, representative.proposition));
            }
            continue;
        }
        lean_pending.push((representative.clone(), group.len()));
    }
    let mut blocking_unproven = 0usize;
    let mut lean_missing = false;
    if !lean_pending.is_empty() && !lean::is_available(&args.lean) {
        lean_missing = true;
        if !args.json {
            diagnostics::print_lean_install_hint(&args.lean);
        }
        for (obligation, count) in lean_pending {
            report.unproven += count;
            if !obligation.description.starts_with("automatic condition ") {
                blocking_unproven += count;
            }
            let category = obligation_category(&obligation);
            *report.unproven_by_category.entry(category).or_default() += count;
            if report.unproven_examples.len() < 20 {
                report.unproven_examples.push(format!("{} | {} | goal: `{}`", obligation.id, obligation.description, obligation.proposition));
            }
        }
    } else {
        let pending_obligations = lean_pending.iter().map(|(obligation, _)| obligation.clone()).collect::<Vec<_>>();
        match lean::prove_batch_in_workspace(&pending_obligations, &args.lean, Some(&root)) {
            Ok(()) => {
                for (obligation, count) in lean_pending {
                    cache.insert(&obligation)?;
                    report.checked += count;
                }
            }
            Err(_) => {
                for (obligation, count) in lean_pending {
                    let is_automatic = obligation.description.starts_with("automatic condition ");
                    let res = if is_automatic && pending_obligations.len() > 20 {
                        Err(anyhow::anyhow!("skipped individual Lean fallback for large automatic batch"))
                    } else {
                        lean::prove_in_workspace(&obligation, &args.lean, Some(&root))
                    };
                    match res {
                        Ok(()) => {
                            cache.insert(&obligation)?;
                            report.checked += count;
                        }
                        Err(error) => {
                            report.unproven += count;
                            let is_automatic = obligation.description.starts_with("automatic condition ");
                            if !is_automatic {
                                blocking_unproven += count;
                                report.failures.push(error.to_string());
                            }
                            let category = obligation_category(&obligation);
                            *report.unproven_by_category.entry(category).or_default() += count;
                            if report.unproven_examples.len() < 20 {
                                report.unproven_examples.push(format!("{} | {} | goal: `{}`", obligation.id, obligation.description, obligation.proposition));
                            }
                        }
                    }
                }
            }
        }
    }
    if report.checked > 0 {
        report.proven_claims.push(format!("lean_kernel:{} obligation(s)", report.checked));
    }
    if report.cached > 0 {
        report.proven_claims.push(format!("lean_cached:{} obligation(s)", report.cached));
    }
    if args.temp_tests {
        let boundaries: Vec<&AnalysisIssue> = report.issues.iter().filter(|i| i.is_unchecked_boundary()).collect();
        let plan = temp_tests::plan(&files, &boundaries);
        eprintln!("lean-verify: running {} temporary test(s) for {} unchecked boundary/boundaries", plan.tests.len(), boundaries.len());
        let options = temp_tests::Options { keep: args.keep_temp_tests, timeout: Duration::from_secs(10) };
        let outcome = temp_tests::run(&metadata, &args.cargo_args, plan, &options)?;
        report.temp_tests = outcome.results;
        if let Some(path) = outcome.kept_at {
            eprintln!("lean-verify: temporary tests kept in {}", path.display());
        }
    }
    if let Some(jsonl_path) = &args.jsonl {
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(jsonl_path)?;
        serde_json::to_writer(&mut file, &report)?;
        writeln!(file)?;
    }
    if args.json {
        if args.failed_only {
            let mut filtered = report.clone();
            filtered.issues.retain(|issue| issue.blocking);
            println!("{}", serde_json::to_string_pretty(&filtered)?);
        } else {
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
    } else if args.failed_only {
        diagnostics::print_report_failed_only(&report);
    } else {
        diagnostics::print_report_with_options(&report, args.verbose);
    }
    if args.temp_tests && !args.json {
        print!("{}", diagnostics::format_temp_tests(&report.temp_tests, args.failed_only));
    }
    if lean_missing && blocking_unproven > 0 {
        anyhow::bail!("Lean is not installed or is not available on PATH");
    }
    let has_blocking = report.issues.iter().any(|issue| issue.blocking);
    let has_any_issue = !report.issues.is_empty();
    let crashes = report.temp_tests.iter().filter(|t| t.status == TempTestStatus::Crashed).count();
    if crashes > 0 {
        anyhow::bail!("{crashes} temporary test(s) crashed on an unchecked boundary");
    }
    if report.failures.is_empty() && blocking_unproven == 0 && !has_blocking && (!args.deny_warnings || !has_any_issue) {
        Ok(())
    } else {
        anyhow::bail!("verification incomplete")
    }
}

/// Lets Lean confirm what it can; confirmed suggestions replace the matching heuristic hint.
fn suggestions(heuristics: Vec<AnalysisIssue>, loop_work: Vec<(PathBuf, perf::Candidate)>, lean: &str) -> Vec<Suggestion> {
    let (files, candidates): (Vec<PathBuf>, Vec<perf::Candidate>) = loop_work.into_iter().unzip();
    let confirmed = perf::confirm(&candidates, lean).unwrap_or_default();
    let confirmed: Vec<(&PathBuf, &perf::Candidate)> = confirmed.into_iter().map(|i| (&files[i], &candidates[i])).collect();
    let replaced = |issue: &AnalysisIssue| {
        confirmed.iter().any(|(file, c)| {
            issue.category == c.category
                && (c.statement_line..=c.line).any(|line| issue.id == format!("{}:{line}", file.display()))
        })
    };
    let rest = heuristics.iter().filter(|issue| !replaced(issue)).map(|issue| Suggestion {
        id: issue.id.clone(),
        category: issue.category.clone(),
        function: issue.function.clone(),
        message: issue.message.clone(),
        remediation: issue.remediation.clone().unwrap_or_default(),
        source: issue.source.clone(),
        confirmed: false,
    });
    confirmed
        .iter()
        .map(|(file, c)| Suggestion {
            id: format!("{}:{}", file.display(), c.line),
            category: c.category.to_owned(),
            function: c.function.clone(),
            message: "gives the same result on every iteration of the loop".to_owned(),
            remediation: "compute it once before the loop".to_owned(),
            source: c.expression.clone(),
            confirmed: true,
        })
        .chain(rest)
        .collect()
}

fn obligation_category(obligation: &VerificationObligation) -> String {
    obligation.description.split('`').nth(1).map(str::to_owned).unwrap_or_else(|| format!("{:?}", obligation.kind).to_lowercase())
}

