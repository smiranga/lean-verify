use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationObligation {
    pub id: String,
    pub kind: ObligationKind,
    pub description: String,
    pub proposition: String,
    pub dependencies: Vec<String>,
    pub lean_preamble: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum ObligationKind {
    Arithmetic,
    Logical,
    Requires,
    Ensures,
    Invariant,
    FunctionCorrectness,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnalysisIssue {
    pub id: String,
    pub message: String,
    pub line: usize,
    pub function: Option<String>,
    pub source: String,
    pub unsupported: bool,
    pub blocking: bool,
    #[serde(default)]
    pub category: String,
    #[serde(default)]
    pub semantics: Option<String>,
    #[serde(default)]
    pub remediation: Option<String>,
}

impl AnalysisIssue {
    /// Whether the issue is performance advice rather than a verification finding.
    pub fn is_performance(&self) -> bool {
        matches!(
            self.category.as_str(),
            "allocation_in_loop"
                | "nested_loop_complexity"
                | "repeated_linear_search"
                | "repeated_parsing_in_loop"
                | "repeated_sort_in_loop"
                | "repeated_file_io_in_loop"
                | "process_spawn_in_loop"
                | "sequential_await_in_loop"
                | "task_spawn_in_loop"
                | "runtime_creation_in_async"
                | "blocking_io_in_async"
                | "lock_held_across_expensive_op"
                | "unnecessary_collection_conversion"
        )
    }

    /// Whether the issue marks code the verifier cannot check.
    pub fn is_unchecked_boundary(&self) -> bool {
        self.unsupported
            || matches!(
                self.category.as_str(),
                "lean_proof_hole" | "uninit_ub_risk" | "unchecked_ub_risk" | "dropped_ptr_reuse" | "mmio_volatile_bounds_risk"
            )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompilerDiagnostic {
    pub level: String,
    pub message: String,
    pub rendered: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CompilerConfig {
    pub rustc_version: String,
    pub lean_version: Option<String>,
    pub target_triple: String,
    pub profile: String,
    pub cargo_args: Vec<String>,
    pub cargo_lock_hash: Option<String>,
    pub mir_hash: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ThreatModelSummary {
    pub tcb: Vec<String>,
    pub in_scope: Vec<String>,
    pub out_of_scope: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationReport {
    pub obligations: usize,
    pub checked: usize,
    pub cached: usize,
    pub abstractly_proven: usize,
    pub abstractly_proven_by_category: BTreeMap<String, usize>,
    pub unproven: usize,
    pub unproven_by_category: BTreeMap<String, usize>,
    pub unproven_examples: Vec<String>,
    pub failures: Vec<String>,
    pub issues: Vec<AnalysisIssue>,
    #[serde(default)]
    pub compiler_config: CompilerConfig,
    #[serde(default)]
    pub proven_claims: Vec<String>,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub unchecked_boundaries: Vec<String>,
    #[serde(default)]
    pub threat_model: ThreatModelSummary,
    /// Results of `--temp-tests`; empty when the flag was not passed.
    #[serde(default)]
    pub temp_tests: Vec<TempTestResult>,
    /// Performance advice; never affects whether verification passes.
    #[serde(default)]
    pub suggestions: Vec<Suggestion>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Suggestion {
    /// `file:line`
    pub id: String,
    pub category: String,
    pub function: Option<String>,
    pub message: String,
    pub remediation: String,
    pub source: String,
    /// Lean proved that the work gives the same result on every iteration.
    pub confirmed: bool,
}

/// Outcome of a temporary test, ordered from most to least urgent.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TempTestStatus {
    /// The test process aborted, e.g. on a failed unsafe precondition or a segfault.
    Crashed,
    Panicked,
    Inconclusive,
    Passed,
    Skipped,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TempTestResult {
    pub function: Option<String>,
    /// The unchecked boundaries this result is about.
    pub boundaries: Vec<String>,
    pub status: TempTestStatus,
    /// Calls that returned or panicked.
    pub cases: usize,
    pub detail: String,
    /// The input that crashed, hung, or first panicked.
    pub input: Option<String>,
}
