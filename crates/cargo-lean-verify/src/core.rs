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
}
