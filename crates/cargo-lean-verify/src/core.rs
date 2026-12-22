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
}
