//! Supported MIR subset and Rust-to-Lean lowering.
//!
//! `rustc-driver` can replace `from_source` with real MIR extraction later;
//! keeping the IR and lowering independent means the Lean engine does not care
//! where the MIR came from.
use std::fmt::Write;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirExpr {
    Int(i128),
    Variable(String),
    Binary { op: char, left: Box<MirExpr>, right: Box<MirExpr> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStatement {
    Assign { name: String, value: MirExpr },
    Return(MirExpr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFunction {
    pub name: String,
    pub parameters: Vec<String>,
    pub body: Vec<MirStatement>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MirProgram {
    pub functions: Vec<MirFunction>,
}

impl MirProgram {
    /// Fallback extractor for stable Rust. The rustc-driver adapter can feed
    /// this same structure from actual MIR basic blocks and terminators.
    pub fn from_source(source: &str) -> Self {
        let mut program = Self::default();
        let mut current: Option<MirFunction> = None;
        let mut brace_depth: usize = 0;
        for line in source.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") { continue; }
            if current.is_none()
                && let Some((name, parameters)) = parse_fn_header(trimmed)
            {
                let opens = trimmed.matches('{').count();
                let closes = trimmed.matches('}').count();
                brace_depth = opens.saturating_sub(closes);
                if brace_depth > 0 {
                    current = Some(MirFunction { name, parameters, body: Vec::new() });
                }
                continue;
            }
            let Some(function) = current.as_mut() else { continue };
            let opens = trimmed.matches('{').count();
            let closes = trimmed.matches('}').count();
            brace_depth = brace_depth.saturating_add(opens).saturating_sub(closes);
            if let Some(expression) = trimmed.strip_prefix("return ") {
                if let Some(expression) = parse_expr(expression.trim_end_matches(';')) {
                    function.body.push(MirStatement::Return(expression));
                }
            } else if let Some((name, expression)) = trimmed.strip_prefix("let ").and_then(|line| line.split_once('='))
                && let Some(expression) = parse_expr(expression.trim_end_matches(';'))
            {
                let binding = name.trim().trim_start_matches("mut ").split(':').next().unwrap_or(name).trim().to_owned();
                function.body.push(MirStatement::Assign { name: binding, value: expression });
            }
            if brace_depth == 0
                && let Some(done) = current.take()
            {
                program.functions.push(done);
            }
        }
        program
    }

    /// Lowers the supported MIR subset into a Lean namespace.
    pub fn to_lean(&self) -> String {
        let mut output = String::from("import Mathlib\nnamespace LeanVerify.Generated\n\n");
        for function in &self.functions {
            let params = function.parameters.iter().map(|name| format!("({name} : Int)")).collect::<Vec<_>>().join(" ");
            if let Some(MirStatement::Return(expression)) = function.body.iter().rev().find(|statement| matches!(statement, MirStatement::Return(_))) {
                let mut lets = String::new();
                for statement in &function.body {
                    if let MirStatement::Assign { name, value } = statement {
                        let _ = write!(lets, "let {name} := {}; ", value.to_lean());
                    }
                }
                let _ = writeln!(output, "def {} {} : Int := {}{}", function.name, params, lets, expression.to_lean());
            }
        }
        output.push_str("\nend LeanVerify.Generated\n");
        output
    }
}

fn parse_fn_header(trimmed: &str) -> Option<(String, Vec<String>)> {
    let after_fn = trimmed.strip_prefix("fn ")
        .or_else(|| trimmed.split(" fn ").nth(1))?;
    let name = after_fn.split(['(', '<', ' ']).next()?.trim();
    if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let parameters = after_fn.split_once('(').and_then(|(_, tail)| tail.split_once(')')).map(|(params, _)| {
        params.split(',')
            .filter_map(|param| param.trim().split(':').next())
            .map(|p| p.trim().trim_start_matches("mut ").trim())
            .filter(|name| !name.is_empty() && !name.contains("self"))
            .map(str::to_owned)
            .collect()
    }).unwrap_or_default();
    Some((name.to_owned(), parameters))
}

impl MirExpr {
    fn to_lean(&self) -> String {
        match self {
            Self::Int(value) => value.to_string(),
            Self::Variable(name) => name.to_owned(),
            Self::Binary { op, left, right } => format!("({} {} {})", left.to_lean(), op, right.to_lean()),
        }
    }
}

fn parse_expr(expression: &str) -> Option<MirExpr> {
    let expression = expression.trim().trim_matches(|c| c == '(' || c == ')');
    if let Ok(value) = expression.parse() { return Some(MirExpr::Int(value)); }
    for operator in ['+', '-', '*'] {
        if let Some((left, right)) = expression.split_once(operator) {
            return Some(MirExpr::Binary { op: operator, left: Box::new(parse_expr(left)?), right: Box::new(parse_expr(right)?) });
        }
    }
    if expression.chars().all(|character| character.is_ascii_alphanumeric() || character == '_') { Some(MirExpr::Variable(expression.to_owned())) } else { None }
}

/// Pure-Rust algebraic equivalence checker using structural normalization
/// (identity elimination and commutativity for `+` and `*`).
pub fn are_algebraically_equivalent(lhs: &str, rhs: &str) -> bool {
    match (parse_expr(lhs), parse_expr(rhs)) {
        (Some(l), Some(r)) => normalize_expr(l) == normalize_expr(r),
        _ => false,
    }
}

fn normalize_expr(expr: MirExpr) -> MirExpr {
    match expr {
        MirExpr::Int(_) | MirExpr::Variable(_) => expr,
        MirExpr::Binary { op, left, right } => {
            let l = normalize_expr(*left);
            let r = normalize_expr(*right);
            match op {
                '+' => match (&l, &r) {
                    (MirExpr::Int(0), _) => r,
                    (_, MirExpr::Int(0)) => l,
                    (MirExpr::Int(a), MirExpr::Int(b)) => MirExpr::Int(a + b),
                    _ => canonical_comm('+', l, r),
                },
                '*' => match (&l, &r) {
                    (MirExpr::Int(0), _) | (_, MirExpr::Int(0)) => MirExpr::Int(0),
                    (MirExpr::Int(1), _) => r,
                    (_, MirExpr::Int(1)) => l,
                    (MirExpr::Int(a), MirExpr::Int(b)) => MirExpr::Int(a * b),
                    _ => canonical_comm('*', l, r),
                },
                '-' => match (&l, &r) {
                    (_, MirExpr::Int(0)) => l,
                    (MirExpr::Int(a), MirExpr::Int(b)) => MirExpr::Int(a - b),
                    _ if l == r => MirExpr::Int(0),
                    _ => MirExpr::Binary { op, left: Box::new(l), right: Box::new(r) },
                },
                _ => MirExpr::Binary { op, left: Box::new(l), right: Box::new(r) },
            }
        }
    }
}

fn canonical_comm(op: char, l: MirExpr, r: MirExpr) -> MirExpr {
    if l.to_lean() <= r.to_lean() {
        MirExpr::Binary { op, left: Box::new(l), right: Box::new(r) }
    } else {
        MirExpr::Binary { op, left: Box::new(r), right: Box::new(l) }
    }
}

#[cfg(test)]
mod tests {
    use super::MirProgram;

    #[test]
    fn lowers_arithmetic_function_to_lean() {
        let program = MirProgram::from_source("fn add(x: i64) -> i64 {\n return x + 1;\n}");
        assert!(program.to_lean().contains("def add (x : Int) : Int := (x + 1)"));
    }

    #[test]
    fn lowers_pub_fn_with_let_bindings() {
        let program = MirProgram::from_source("pub fn calc(x: i64) -> i64 {\n let y = x + 2;\n return y * 3;\n}");
        let lean = program.to_lean();
        assert!(lean.contains("def calc (x : Int) : Int := let y := (x + 2); (y * 3)"));
    }
}
