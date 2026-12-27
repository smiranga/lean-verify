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
    Compare { op: String, left: Box<MirExpr>, right: Box<MirExpr> },
    If { cond: Box<MirExpr>, then_branch: Box<MirExpr>, else_branch: Box<MirExpr> },
    Call { name: String, args: Vec<MirExpr> },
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
        let mut saw_inner_block = false;
        for line in source.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") { continue; }
            if current.is_none()
                && let Some((name, parameters)) = parse_fn_header(trimmed)
            {
                let opens = trimmed.matches('{').count();
                let closes = trimmed.matches('}').count();
                brace_depth = opens.saturating_sub(closes);
                saw_inner_block = false;
                if brace_depth > 0 {
                    current = Some(MirFunction { name, parameters, body: Vec::new() });
                }
                continue;
            }
            if let Some((name, parameters, body_str)) = parse_closure_binding(trimmed)
                && !body_str.starts_with('{')
                && let Some(expr) = parse_expr(body_str.trim_end_matches(';'))
            {
                program.functions.push(MirFunction {
                    name,
                    parameters,
                    body: vec![MirStatement::Return(expr)],
                });
                continue;
            }
            let Some(function) = current.as_mut() else { continue };
            let opens = trimmed.matches('{').count();
            let closes = trimmed.matches('}').count();
            brace_depth = brace_depth.saturating_add(opens).saturating_sub(closes);
            if brace_depth > 1 || (opens > 0 && !trimmed.starts_with("return ") && !trimmed.starts_with("if ")) {
                saw_inner_block = true;
            }
            if !saw_inner_block {
                if let Some(expression) = trimmed.strip_prefix("return ") {
                    if let Some(expression) = parse_expr(expression.trim_end_matches(';')) {
                        function.body.push(MirStatement::Return(expression));
                    }
                } else if let Some((name, expression)) = trimmed.strip_prefix("let ").and_then(|line| line.split_once('='))
                    && let Some(expression) = parse_expr(expression.trim_end_matches(';'))
                {
                    let binding = name.trim().trim_start_matches("mut ").split(':').next().unwrap_or(name).trim().to_owned();
                    function.body.push(MirStatement::Assign { name: binding, value: expression });
                } else if !trimmed.ends_with(';')
                    && !trimmed.ends_with('{')
                    && trimmed != "}"
                    && let Some(expression) = parse_expr(trimmed)
                {
                    function.body.push(MirStatement::Return(expression));
                }
            }
            if brace_depth == 0
                && let Some(mut done) = current.take()
            {
                let return_count = done.body.iter().filter(|s| matches!(s, MirStatement::Return(_))).count();
                if saw_inner_block || return_count > 1 {
                    done.body.clear();
                }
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

    /// Returns pairs `(f, g)` of functions in the program that are provably
    /// functionally equivalent under alpha-renaming, `let`-inlining, and algebraic normalization.
    pub fn equivalent_pairs(&self) -> Vec<(String, String)> {
        let mut pairs = Vec::new();
        let canonical: Vec<(&MirFunction, Option<MirExpr>)> = self
            .functions
            .iter()
            .map(|f| (f, f.canonical_expr()))
            .collect();
        for i in 0..canonical.len() {
            let (f, Some(ef)) = (&canonical[i].0, &canonical[i].1) else { continue };
            for (g, eg_opt) in canonical.iter().skip(i + 1) {
                let Some(eg) = eg_opt else { continue };
                if f.parameters.len() == g.parameters.len() && ef == eg {
                    pairs.push((f.name.clone(), g.name.clone()));
                }
            }
        }
        pairs
    }

    /// Checks `*_fast` / `*_v2` / `*_opt` / `*_impl` variants against their base function.
    pub fn check_named_equiv_pairs(&self) -> Vec<(String, String, bool, String)> {
        let mut checks = Vec::new();
        for f in &self.functions {
            let base_name = ["_fast", "_v2", "_opt", "_impl"]
                .iter()
                .find_map(|sfx| f.name.strip_suffix(sfx));
            let Some(base_name) = base_name else { continue };
            let Some(base) = self.functions.iter().find(|b| b.name == base_name) else { continue };
            if base.parameters.len() != f.parameters.len() {
                continue;
            }
            let is_eq = match (base.canonical_expr(), f.canonical_expr()) {
                (Some(eb), Some(ef)) => eb == ef,
                _ => false,
            };
            let params = (0..base.parameters.len())
                .map(|i| format!("(p{i} : Int)"))
                .collect::<Vec<_>>()
                .join(" ");
            let args = (0..base.parameters.len())
                .map(|i| format!("p{i}"))
                .collect::<Vec<_>>()
                .join(" ");
            let prop = if params.is_empty() {
                format!("{} = {}", base.name, f.name)
            } else {
                format!("forall {params}, {} {args} = {} {args}", base.name, f.name)
            };
            checks.push((base.name.clone(), f.name.clone(), is_eq, prop));
        }
        checks
    }
}

impl MirFunction {
    /// Alpha-renames parameters, inlines `let` bindings, and normalizes the return expression.
    pub fn canonical_expr(&self) -> Option<MirExpr> {
        let mut env: std::collections::BTreeMap<String, MirExpr> = self
            .parameters
            .iter()
            .enumerate()
            .map(|(i, p)| (p.clone(), MirExpr::Variable(format!("__p{i}"))))
            .collect();
        let mut ret = None;
        for stmt in &self.body {
            match stmt {
                MirStatement::Assign { name, value } => {
                    let norm = normalize_expr(subst_expr(value, &env));
                    env.insert(name.clone(), norm);
                }
                MirStatement::Return(expr) => {
                    ret = Some(normalize_expr(subst_expr(expr, &env)));
                }
            }
        }
        ret
    }
}

fn subst_expr(expr: &MirExpr, env: &std::collections::BTreeMap<String, MirExpr>) -> MirExpr {
    match expr {
        MirExpr::Int(n) => MirExpr::Int(*n),
        MirExpr::Variable(v) => env.get(v).cloned().unwrap_or_else(|| MirExpr::Variable(v.clone())),
        MirExpr::Binary { op, left, right } => MirExpr::Binary {
            op: *op,
            left: Box::new(subst_expr(left, env)),
            right: Box::new(subst_expr(right, env)),
        },
        MirExpr::Compare { op, left, right } => MirExpr::Compare {
            op: op.clone(),
            left: Box::new(subst_expr(left, env)),
            right: Box::new(subst_expr(right, env)),
        },
        MirExpr::If { cond, then_branch, else_branch } => MirExpr::If {
            cond: Box::new(subst_expr(cond, env)),
            then_branch: Box::new(subst_expr(then_branch, env)),
            else_branch: Box::new(subst_expr(else_branch, env)),
        },
        MirExpr::Call { name, args } => MirExpr::Call {
            name: name.clone(),
            args: args.iter().map(|arg| subst_expr(arg, env)).collect(),
        },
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

fn parse_closure_binding(trimmed: &str) -> Option<(String, Vec<String>, &str)> {
    let rest = trimmed.strip_prefix("let ")?.trim_start();
    let rest = rest.strip_prefix("mut ").unwrap_or(rest).trim_start();
    let (lhs, rhs) = rest.split_once('=')?;
    let name = lhs.split(':').next()?.trim();
    if name.is_empty() || name == "_" || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let rhs = rhs.trim();
    let rhs = rhs.strip_prefix("move ").unwrap_or(rhs).trim_start();
    let after_open = rhs.strip_prefix('|')?;
    let (params_str, body) = after_open.split_once('|')?;
    let parameters = params_str
        .split(',')
        .filter_map(|param| param.trim().split(':').next())
        .map(|p| p.trim().trim_start_matches("mut ").trim())
        .filter(|p| !p.is_empty())
        .map(str::to_owned)
        .collect();
    Some((name.to_owned(), parameters, body.trim()))
}

impl MirExpr {
    fn to_lean(&self) -> String {
        match self {
            Self::Int(value) => value.to_string(),
            Self::Variable(name) => name.to_owned(),
            Self::Binary { op, left, right } => format!("({} {} {})", left.to_lean(), op, right.to_lean()),
            Self::Compare { op, left, right } => format!("({} {} {})", left.to_lean(), op, right.to_lean()),
            Self::If { cond, then_branch, else_branch } => {
                format!("(if {} then {} else {})", cond.to_lean(), then_branch.to_lean(), else_branch.to_lean())
            }
            Self::Call { name, args } => {
                if args.is_empty() {
                    name.to_owned()
                } else {
                    format!("{} {}", name, args.iter().map(MirExpr::to_lean).collect::<Vec<_>>().join(" "))
                }
            }
        }
    }
}

fn parse_expr(expression: &str) -> Option<MirExpr> {
    let mut expr = expression.trim();
    while expr.starts_with('(') && expr.ends_with(')') && has_matching_outer_parens(expr) {
        expr = expr[1..expr.len() - 1].trim();
    }
    if let Some(after_if) = expr.strip_prefix("if ")
        && let Some((cond_str, rest)) = after_if.split_once('{')
        && let Some((then_str, after_then)) = rest.split_once('}')
        && let Some(after_else) = after_then.trim().strip_prefix("else")
        && let Some(else_inner) = after_else.trim().strip_prefix('{')
        && let Some(else_str) = else_inner.strip_suffix('}')
    {
        return Some(MirExpr::If {
            cond: Box::new(parse_expr(cond_str)?),
            then_branch: Box::new(parse_expr(then_str)?),
            else_branch: Box::new(parse_expr(else_str)?),
        });
    }
    if let Ok(value) = expr.parse() { return Some(MirExpr::Int(value)); }
    for cmp_op in ["==", "!=", "<=", ">=", "<", ">"] {
        if let Some((left, right)) = split_top_level_str(expr, cmp_op) {
            return Some(MirExpr::Compare {
                op: cmp_op.to_owned(),
                left: Box::new(parse_expr(left)?),
                right: Box::new(parse_expr(right)?),
            });
        }
    }
    for ops in [&['+', '-'][..], &['*', '/', '%'][..]] {
        let mut depth = 0i32;
        for (idx, ch) in expr.char_indices().rev() {
            match ch {
                ')' => depth += 1,
                '(' => depth -= 1,
                _ if depth == 0 && ops.contains(&ch) => {
                    let left = &expr[..idx];
                    let right = &expr[idx + ch.len_utf8()..];
                    if !left.trim().is_empty() && !right.trim().is_empty() {
                        return Some(MirExpr::Binary {
                            op: ch,
                            left: Box::new(parse_expr(left)?),
                            right: Box::new(parse_expr(right)?),
                        });
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(open) = expr.find('(')
        && expr.ends_with(')')
        && has_matching_outer_parens(&expr[open..])
    {
        let name = expr[..open].trim();
        if !name.is_empty() && name.chars().all(|character| character.is_ascii_alphanumeric() || character == '_' || character == ':') {
            let args_str = &expr[open + 1..expr.len() - 1];
            let args = if args_str.trim().is_empty() {
                Vec::new()
            } else {
                split_top_level_args(args_str)
                    .into_iter()
                    .map(parse_expr)
                    .collect::<Option<Vec<_>>>()?
            };
            return Some(MirExpr::Call { name: name.to_owned(), args });
        }
    }
    if !expr.is_empty() && expr.chars().all(|character| character.is_ascii_alphanumeric() || character == '_') {
        Some(MirExpr::Variable(expr.to_owned()))
    } else {
        None
    }
}

fn split_top_level_args(s: &str) -> Vec<&str> {
    let mut args = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    for (idx, character) in s.char_indices() {
        match character {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            ',' if depth == 0 => {
                args.push(s[start..idx].trim());
                start = idx + character.len_utf8();
            }
            _ => {}
        }
    }
    args.push(s[start..].trim());
    args
}

fn split_top_level_str<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0i32;
    let bytes = s.as_bytes();
    let op_bytes = op.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'{' => depth += 1,
            b')' | b'}' => depth -= 1,
            _ if depth == 0 && bytes[i..].starts_with(op_bytes) => {
                // Avoid matching `<` inside `<=` or `>` inside `>=`
                if (op == "<" || op == ">") && bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                    continue;
                }
                let left = s[..i].trim();
                let right = s[i + op.len()..].trim();
                if !left.is_empty() && !right.is_empty() {
                    return Some((left, right));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn has_matching_outer_parens(s: &str) -> bool {
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && idx + ch.len_utf8() < s.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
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
                '/' => match (&l, &r) {
                    (_, MirExpr::Int(1)) => l,
                    (MirExpr::Int(0), _) => MirExpr::Int(0),
                    _ => MirExpr::Binary { op, left: Box::new(l), right: Box::new(r) },
                },
                _ => MirExpr::Binary { op, left: Box::new(l), right: Box::new(r) },
            }
        }
        MirExpr::Compare { op, left, right } => {
            let l = normalize_expr(*left);
            let r = normalize_expr(*right);
            match op.as_str() {
                ">" => MirExpr::Compare { op: "<".to_owned(), left: Box::new(r), right: Box::new(l) },
                ">=" => MirExpr::Compare { op: "<=".to_owned(), left: Box::new(r), right: Box::new(l) },
                "==" | "!=" => {
                    if l.to_lean() <= r.to_lean() {
                        MirExpr::Compare { op, left: Box::new(l), right: Box::new(r) }
                    } else {
                        MirExpr::Compare { op, left: Box::new(r), right: Box::new(l) }
                    }
                }
                _ => MirExpr::Compare { op, left: Box::new(l), right: Box::new(r) },
            }
        }
        MirExpr::Call { name, args } => MirExpr::Call {
            name,
            args: args.into_iter().map(normalize_expr).collect(),
        },
        MirExpr::If { cond, then_branch, else_branch } => {
            let c = normalize_expr(*cond);
            let t = normalize_expr(*then_branch);
            let e = normalize_expr(*else_branch);
            if t == e { t } else { MirExpr::If { cond: Box::new(c), then_branch: Box::new(t), else_branch: Box::new(e) } }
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

    #[test]
    fn proves_whole_function_equivalence_with_alpha_renaming_and_let_inlining() {
        let src = r#"
fn spec(a: i64, b: i64) -> i64 {
    return (a + b) * 2;
}
fn spec_fast(x: i64, y: i64) -> i64 {
    let s = y + x;
    2 * s
}
fn spec_v2(x: i64, y: i64) -> i64 {
    x + y
}
"#;
        let program = MirProgram::from_source(src);
        let pairs = program.equivalent_pairs();
        assert_eq!(pairs, vec![("spec".to_owned(), "spec_fast".to_owned())]);
        let named = program.check_named_equiv_pairs();
        assert!(named.iter().any(|(b, v, eq, _)| b == "spec" && v == "spec_fast" && *eq));
        assert!(named.iter().any(|(b, v, eq, _)| b == "spec" && v == "spec_v2" && !*eq));
    }

    #[test]
    fn detects_equivalent_wrappers_calling_the_same_function() {
        let src = r#"
fn shared(value: i64) -> i64 {
    return value * 2;
}
fn first(input: i64) -> i64 {
    return shared(input);
}
fn second(argument: i64) -> i64 {
    return shared(argument);
}
fn different(input: i64) -> i64 {
    return shared(input + 1);
}
"#;
        let program = MirProgram::from_source(src);
        let pairs = program.equivalent_pairs();
        assert!(pairs.iter().any(|pair| pair == &("first".to_owned(), "second".to_owned())));
        assert!(!pairs.iter().any(|pair| pair == &("first".to_owned(), "different".to_owned())));
        assert!(program.to_lean().contains("shared input"));
    }

    #[test]
    fn lowers_and_equates_closure_bindings() {
        let src = r#"
fn main_like() {
    let calculate = |a: i32, b: i32| a + b;
    let calculate_fast = |x: i32, y: i32| y + x;
}
"#;
        let program = MirProgram::from_source(src);
        assert_eq!(program.equivalent_pairs(), vec![("calculate".to_owned(), "calculate_fast".to_owned())]);
    }

    #[test]
    fn proves_conditional_if_else_functional_equivalence() {
        let src = r#"
fn clamp_zero(a: i64) -> i64 {
    return if a < 0 { 0 } else { a };
}
fn clamp_zero_v2(x: i64) -> i64 {
    return if 0 > x { 0 } else { x };
}
"#;
        let program = MirProgram::from_source(src);
        assert_eq!(program.equivalent_pairs(), vec![("clamp_zero".to_owned(), "clamp_zero_v2".to_owned())]);
    }
}
