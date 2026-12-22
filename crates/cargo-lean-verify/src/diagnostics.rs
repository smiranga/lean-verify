use crate::core::{AnalysisIssue, CompilerDiagnostic, VerificationReport};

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
        || matches!(
            issue.category.as_str(),
            "lean_proof_hole" | "unsupported_semantics" | "refcell_borrow_conflict" | "deadlock_risk" | "lock_contention"
        )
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
    let verified = report.checked + report.cached + report.abstractly_proven;
    let failed = report.failures.len() + report.issues.iter().filter(|issue| issue.blocking).count();
    let unproven = report.unproven + report.obligations.saturating_sub(verified + failed + report.unproven);
    println!("Verification summary:\n");
    println!("  {verified} verified");
    println!("    {} by abstract interpretation", report.abstractly_proven);
    for (category, count) in &report.abstractly_proven_by_category {
        println!("      {category}: {count}");
    }
    if verbose {
        println!("  {unproven} unproven");
        for (category, count) in &report.unproven_by_category {
            println!("    {category}: {count}");
        }
        if !report.unproven_examples.is_empty() {
            println!("\n  Unproven details ({}):", report.unproven_examples.len());
            for example in &report.unproven_examples {
                println!("    {example}");
            }
        }
        let confirmed: Vec<&AnalysisIssue> = report.issues.iter().filter(|i| is_confirmed_issue(i)).collect();
        if !confirmed.is_empty() {
            println!("\n  Confirmed issues ({}):", confirmed.len());
            for issue in confirmed {
                let level = if issue.blocking { "error" } else { "warning" };
                println!("    {level}[{}]: {} ({}:{})", issue.category, issue.message, issue.id, issue.line);
            }
        }
    } else if suppressed > 0 {
        println!("  {suppressed} unconfirmed heuristic checks omitted (pass `--verbose` or `--json` to inspect)");
    }
    let tcb_count = report
        .issues
        .iter()
        .filter(|i| i.unsupported || i.category == "lean_proof_hole")
        .count();
    if tcb_count > 0 || verbose {
        println!("  TCB boundary: {tcb_count} item(s) (unsafe/FFI/raw-pointer/proof-hole)");
    }
    if !report.compiler_config.rustc_version.is_empty() {
        let lean_ver = report.compiler_config.lean_version.as_deref().unwrap_or("not invoked");
        println!(
            "  Toolchain: {} | {} | target={} | profile={}",
            report.compiler_config.rustc_version,
            lean_ver,
            report.compiler_config.target_triple,
            report.compiler_config.profile
        );
    }
    if !report.proven_claims.is_empty() || !report.assumptions.is_empty() || !report.unchecked_boundaries.is_empty() {
        println!(
            "  Claims & boundaries: {} proven | {} assumption(s) | {} unchecked boundary/boundaries",
            report.proven_claims.len(),
            report.assumptions.len(),
            report.unchecked_boundaries.len()
        );
        if verbose {
            for a in report.assumptions.iter().take(10) {
                println!("    assumption: {a}");
            }
            for b in report.unchecked_boundaries.iter().take(10) {
                println!("    unchecked:  {b}");
            }
        }
    }
    println!("  {failed} failed");
}

#[cfg(test)]
mod tests {
    use super::format_issue;
    use crate::core::AnalysisIssue;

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
}
