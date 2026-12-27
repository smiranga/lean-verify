use crate::core::{AnalysisIssue, CompilerDiagnostic, Suggestion, TempTestResult, TempTestStatus, VerificationReport};

pub fn print_compiler_diagnostics(diagnostics: &[CompilerDiagnostic]) {
    println!("\nCompiler diagnostics\n");
    for diagnostic in diagnostics {
        if diagnostic.level == "error" || diagnostic.level == "warning" {
            if diagnostic.rendered.is_empty() {
                println!("{}: {}", diagnostic.level, diagnostic.message);
            } else {
                print!("{}", diagnostic.rendered);
            }
        }
    }
}

pub fn print_lean_install_hint(command: &str) {
    eprintln!("\nLean is required to verify unresolved obligations, but `{command}` was not found.");
    eprintln!("Install Lean 4 from https://lean-lang.org/install/ and ensure `lean` is on PATH.");
    eprintln!("Alternatively, pass a custom executable with `--lean <path-to-lean>`.\n");
}

pub fn format_issue(issue: &AnalysisIssue) -> String {
    let level = if issue.blocking { "error" } else { "warning" };
    let location = if issue.id.ends_with(&format!(":{}", issue.line)) || issue.line == 0 {
        issue.id.clone()
    } else {
        format!("{}:{}", issue.id, issue.line)
    };
    let category = if issue.category.is_empty() { "general" } else { issue.category.as_str() };
    let fn_label = issue.function.as_deref().unwrap_or("module");
    let mut out = format!(
        "{level}[{category}]: {}\n  --> {location}\n   |\n   | {} ({fn_label})\n   |\n",
        issue.message,
        issue.source
    );
    if let Some(semantics) = &issue.semantics {
        out.push_str(&format!("   = note: {semantics}\n"));
    }
    if let Some(remediation) = &issue.remediation {
        out.push_str(&format!("   = help: {remediation}\n"));
    }
    out.push('\n');
    out
}

pub fn print_report(report: &VerificationReport) {
    print_report_with_options(report, false);
}

fn is_confirmed_issue(issue: &AnalysisIssue) -> bool {
    issue.blocking
        || issue.is_unchecked_boundary()
        || matches!(
            issue.category.as_str(),
            "refcell_borrow_conflict" | "deadlock_risk" | "lock_contention"
        )
}

pub fn format_summary(report: &VerificationReport, suppressed: usize, verbose: bool) -> String {
    use std::fmt::Write;

    let mut out = String::new();
    let verified = report.checked + report.cached + report.abstractly_proven;
    let failed = report.failures.len() + report.issues.iter().filter(|issue| issue.blocking).count();
    let unproven = report.unproven + report.obligations.saturating_sub(verified + failed + report.unproven);
    let tcb_count = report
        .issues
        .iter()
        .filter(|i| i.is_unchecked_boundary())
        .count();

    let _ = writeln!(out, "Verification summary:\n");

    // Pass (✓)
    let _ = writeln!(out, "  \u{2713} Pass: {verified} verified");
    let _ = writeln!(out, "    {} by abstract interpretation", report.abstractly_proven);
    for (category, count) in &report.abstractly_proven_by_category {
        let _ = writeln!(out, "      {category}: {count}");
    }
    if !report.proven_claims.is_empty() || verbose {
        let _ = writeln!(out, "    {} proven claim(s)", report.proven_claims.len());
    }

    // Failed (✗)
    let _ = writeln!(out, "  \u{2717} Failed: {failed} failed");
    if verbose {
        let confirmed: Vec<&AnalysisIssue> = report.issues.iter().filter(|i| is_confirmed_issue(i)).collect();
        if !confirmed.is_empty() {
            let _ = writeln!(out, "    Confirmed issues ({}):", confirmed.len());
            for issue in confirmed {
                let level = if issue.blocking { "error" } else { "warning" };
                let _ = writeln!(
                    out,
                    "      {level}[{}]: {} ({}:{})",
                    issue.category, issue.message, issue.id, issue.line
                );
            }
        }
    }

    // Unproven (?)
    let _ = writeln!(out, "  ? Unproven: {unproven} unproven");
    if verbose {
        for (category, count) in &report.unproven_by_category {
            let _ = writeln!(out, "    {category}: {count}");
        }
        if !report.unproven_examples.is_empty() {
            let _ = writeln!(out, "    Unproven details ({}):", report.unproven_examples.len());
            for example in &report.unproven_examples {
                let _ = writeln!(out, "      {example}");
            }
        }
    } else if suppressed > 0 {
        let _ = writeln!(
            out,
            "    {suppressed} unconfirmed heuristic checks omitted (pass `--verbose` or `--json` to inspect)"
        );
    }
    if tcb_count > 0 || verbose {
        let _ = writeln!(
            out,
            "    TCB boundary: {tcb_count} item(s) (unsafe/FFI/raw-pointer/proof-hole)"
        );
    }
    if !report.assumptions.is_empty() || !report.unchecked_boundaries.is_empty() || verbose {
        let _ = writeln!(
            out,
            "    {} assumption(s) | {} unchecked boundary/boundaries",
            report.assumptions.len(),
            report.unchecked_boundaries.len()
        );
        if verbose {
            for a in report.assumptions.iter().take(10) {
                let _ = writeln!(out, "      assumption: {a}");
            }
            for b in report.unchecked_boundaries.iter().take(10) {
                let _ = writeln!(out, "      unchecked:  {b}");
            }
        }
    }

    if !report.compiler_config.rustc_version.is_empty() {
        let lean_ver = report.compiler_config.lean_version.as_deref().unwrap_or("not invoked");
        let _ = writeln!(
            out,
            "  Toolchain: {} | {} | target={} | profile={}",
            report.compiler_config.rustc_version,
            lean_ver,
            report.compiler_config.target_triple,
            report.compiler_config.profile
        );
    }

    out
}

pub fn format_failed_summary(report: &VerificationReport) -> String {
    use std::fmt::Write;

    let mut out = String::new();
    let failed = report.failures.len() + report.issues.iter().filter(|issue| issue.blocking).count();
    let _ = writeln!(out, "Verification summary:\n");
    let _ = writeln!(out, "  \u{2717} Failed: {failed} failed");
    out
}

pub fn print_report_failed_only(report: &VerificationReport) {
    for issue in report.issues.iter().filter(|issue| issue.blocking) {
        eprint!("{}", format_issue(issue));
    }
    for failure in &report.failures {
        eprintln!("error: {failure}");
    }
    print!("{}", format_failed_summary(report));
}

pub fn print_report_with_options(report: &VerificationReport, verbose: bool) {
    println!("\nLean Verify\n");
    println!("  Checking function contracts...");
    println!("  Checking arithmetic, memory, and domain properties...");
    println!("  Checking concurrency and borrow invariants...");
    println!("  Checking theorem proofs...\n");
    let mut suppressed = 0usize;
    for issue in &report.issues {
        if verbose || is_confirmed_issue(issue) {
            eprint!("{}", format_issue(issue));
        } else {
            suppressed += 1;
        }
    }
    if suppressed > 0 && verbose {
        eprintln!("\n  ({suppressed} unconfirmed heuristic checks hidden)\n");
    }
    for failure in &report.failures {
        eprintln!("error: {failure}");
    }
    print!("{}", format_summary(report, suppressed, verbose));
    print!("{}", format_suggestions(&report.suggestions, report.compiler_config.lean_version.is_some(), verbose));
}

/// Lists suggestions Lean confirmed, and the unconfirmed ones when `verbose`.
pub fn format_suggestions(suggestions: &[Suggestion], lean_available: bool, verbose: bool) -> String {
    use std::fmt::Write;

    let mut out = String::new();
    if suggestions.is_empty() {
        return out;
    }
    let confirmed = suggestions.iter().filter(|s| s.confirmed).count();
    let unconfirmed = suggestions.len() - confirmed;
    let _ = writeln!(out, "\nPerformance suggestions: {confirmed} confirmed by Lean | {unconfirmed} unconfirmed\n");
    for s in suggestions.iter().filter(|s| s.confirmed || verbose) {
        let place = s.function.as_deref().map(|f| format!(" ({f})")).unwrap_or_default();
        if s.confirmed {
            let _ = writeln!(out, "  \u{2713} `{}` {}; {}\n      at {}{place} [{}]", s.source, s.message, s.remediation, s.id, s.category);
        } else {
            let _ = writeln!(out, "  ? {}; {}\n      at {}{place} [{}]", s.message, s.remediation, s.id, s.category);
        }
    }
    if !lean_available {
        out.push_str("  Lean was not found, so no suggestion could be confirmed.\n");
    }
    if unconfirmed > 0 && !verbose {
        out.push_str("  Unconfirmed suggestions are pattern matches; pass `--verbose` to list them.\n");
    }
    out
}

/// Formats `--temp-tests` results; with `failed_only`, just the crashes.
pub fn format_temp_tests(results: &[TempTestResult], failed_only: bool) -> String {
    use std::fmt::Write;

    let count = |status| results.iter().filter(|r| r.status == status).count();
    let mut out = String::new();
    let _ = writeln!(
        out,
        "\nTemporary tests: {} crashed | {} panicked | {} inconclusive | {} passed | {} skipped\n",
        count(TempTestStatus::Crashed),
        count(TempTestStatus::Panicked),
        count(TempTestStatus::Inconclusive),
        count(TempTestStatus::Passed),
        count(TempTestStatus::Skipped)
    );
    for result in results.iter().filter(|r| !failed_only || r.status == TempTestStatus::Crashed) {
        let (mark, word) = match result.status {
            TempTestStatus::Crashed => ("\u{2717}", "crashed"),
            TempTestStatus::Panicked => ("!", "panicked"),
            TempTestStatus::Inconclusive => ("?", "inconclusive"),
            TempTestStatus::Passed => ("\u{2713}", "passed"),
            TempTestStatus::Skipped => ("-", "skipped"),
        };
        let _ = write!(out, "  {mark} {word}");
        if let Some(function) = &result.function {
            let _ = write!(out, " {function}");
        }
        if result.status == TempTestStatus::Passed {
            let _ = write!(out, " ({} inputs)", result.cases);
        }
        if !result.detail.is_empty() {
            let _ = write!(out, ": {}", result.detail);
        }
        out.push('\n');
        if let Some(input) = &result.input {
            let _ = writeln!(out, "      input: {input}");
        }
        for boundary in &result.boundaries {
            let _ = writeln!(out, "      at {boundary}");
        }
    }
    if !failed_only && count(TempTestStatus::Passed) > 0 {
        out.push_str("\n  A passing temporary test is evidence, not proof; its boundary stays unchecked.\n");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{format_failed_summary, format_issue, format_summary};
    use crate::core::{AnalysisIssue, CompilerConfig, ThreatModelSummary, VerificationReport};
    use std::collections::BTreeMap;

    #[test]
    fn formats_issue_with_single_line_number_and_semantics() {
        let formatted = format_issue(&AnalysisIssue {
            id: "src/lib.rs:42".to_owned(),
            message: "division requires nonzero".to_owned(),
            line: 42,
            function: Some("scale".to_owned()),
            source: "x / d".to_owned(),
            unsupported: false,
            blocking: false,
            category: "nonzero_denominator".to_owned(),
            semantics: Some("Requires proof of `d != 0`".to_owned()),
            remediation: Some("Guard with `if d != 0`".to_owned()),
        });
        assert!(formatted.contains("warning[nonzero_denominator]: division requires nonzero\n"));
        assert!(formatted.contains("--> src/lib.rs:42\n"));
        assert!(!formatted.contains("42:42"));
        assert!(formatted.contains("= note: Requires proof of `d != 0`"));
        assert!(formatted.contains("= help: Guard with `if d != 0`"));
    }

    #[test]
    fn formats_grouped_summary_pass_failed_unproven() {
        let mut abstractly_proven_by_category = BTreeMap::new();
        abstractly_proven_by_category.insert("bounds_safe".to_owned(), 3);
        let report = VerificationReport {
            obligations: 10,
            checked: 1,
            cached: 1,
            abstractly_proven: 3,
            abstractly_proven_by_category,
            unproven: 2,
            unproven_by_category: BTreeMap::from([("overflow".to_owned(), 2)]),
            unproven_examples: vec!["src/lib.rs:10 overflow".to_owned()],
            failures: vec!["proof failed".to_owned()],
            issues: vec![AnalysisIssue {
                id: "src/lib.rs:20".to_owned(),
                message: "unsafe block".to_owned(),
                line: 20,
                function: Some("f".to_owned()),
                source: "unsafe {}".to_owned(),
                unsupported: true,
                blocking: true,
                category: "unsupported_semantics".to_owned(),
                semantics: None,
                remediation: None,
            }],
            compiler_config: CompilerConfig::default(),
            proven_claims: vec!["claim1".to_owned()],
            assumptions: vec!["assume1".to_owned()],
            unchecked_boundaries: vec!["ffi1".to_owned()],
            threat_model: ThreatModelSummary::default(),
            temp_tests: Vec::new(),
            suggestions: Vec::new(),
        };

        let summary = format_summary(&report, 4, false);
        assert!(summary.contains("✓ Pass: 5 verified"));
        assert!(summary.contains("3 by abstract interpretation"));
        assert!(summary.contains("bounds_safe: 3"));
        assert!(summary.contains("1 proven claim(s)"));
        assert!(summary.contains("✗ Failed: 2 failed"));
        assert!(summary.contains("? Unproven: 3 unproven"));
        assert!(summary.contains("4 unconfirmed heuristic checks omitted"));
        assert!(summary.contains("TCB boundary: 1 item(s)"));
        assert!(summary.contains("1 assumption(s) | 1 unchecked boundary/boundaries"));

        let verbose_summary = format_summary(&report, 4, true);
        assert!(verbose_summary.contains("Confirmed issues (1):"));
        assert!(verbose_summary.contains("overflow: 2"));
        assert!(verbose_summary.contains("assumption: assume1"));
        assert!(verbose_summary.contains("unchecked:  ffi1"));

        let failed_only = format_failed_summary(&report);
        assert!(failed_only.contains("✗ Failed: 2 failed"));
        assert!(!failed_only.contains("✓ Pass"));
        assert!(!failed_only.contains("? Unproven"));
    }
}
