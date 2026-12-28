//! MIR integration boundary. The stable MVP uses source-level contracts while
//! keeping this crate as the seam for rustc-driver MIR extraction.
use crate::core::{AnalysisIssue, ObligationKind, VerificationObligation};
use std::fs;
use std::path::Path;
use std::collections::{BTreeMap, BTreeSet};

use super::abstract_interpreter::{self, AbstractInterpreter, BorrowKind};
use super::ir;

pub struct Analysis {
    pub obligations: Vec<VerificationObligation>,
    pub issues: Vec<AnalysisIssue>,
    pub abstractly_proven: usize,
    pub abstractly_proven_by_category: BTreeMap<String, usize>,
    pub assumptions: Vec<String>,
}

#[derive(Default, Clone, Copy)]
pub struct AnalyzeOptions {
    pub include_tests: bool,
    pub deny_unsafe: bool,
}

pub fn analyze(path: &Path) -> Analysis {
    analyze_with_options(path, AnalyzeOptions::default())
}

pub fn analyze_with_options(path: &Path, opts: AnalyzeOptions) -> Analysis {
    let Ok(source) = fs::read_to_string(path) else { return Analysis { obligations: Vec::new(), issues: Vec::new(), abstractly_proven: 0, abstractly_proven_by_category: BTreeMap::new(), assumptions: Vec::new() } };
    analyze_source_with_options(path, &source, opts)
}

#[derive(Default, Clone)]
struct FnSummary {
    return_interval: Option<(i128, i128)>,
    nonnegative: bool,
    acquires_locks: Vec<String>,
    params: Vec<String>,
    requires: Vec<String>,
}

/// One source line with comments and literal contents separated from code.
#[derive(Default)]
struct ScannedLine {
    /// Code with string and character contents blanked out.
    code: String,
    /// Text of a `//` comment on this line, including the slashes.
    comment: String,
    /// The line starts inside a multi-line string or block comment.
    continues_literal: bool,
}

/// Splits source into lines while tracking strings, raw strings, and block
/// comments across line ends, so their contents are never mistaken for code.
fn scan_lines(source: &str) -> Vec<ScannedLine> {
    enum State {
        Code,
        Text,
        RawText(usize),
        Comment(usize),
    }
    let mut state = State::Code;
    let mut lines = Vec::new();
    for text in source.lines() {
        let mut line = ScannedLine { continues_literal: !matches!(state, State::Code), ..ScannedLine::default() };
        let chars: Vec<char> = text.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            let c = chars[i];
            let next = chars.get(i + 1).copied();
            match state {
                State::Text => match c {
                    '\\' => i += 1,
                    '"' => {
                        line.code.push('"');
                        state = State::Code;
                    }
                    _ => {}
                },
                State::RawText(hashes) => {
                    if c == '"' && chars[i + 1..].iter().take_while(|c| **c == '#').count() >= hashes {
                        line.code.push('"');
                        i += hashes;
                        state = State::Code;
                    }
                }
                State::Comment(depth) => {
                    if c == '*' && next == Some('/') {
                        i += 1;
                        state = if depth == 1 { State::Code } else { State::Comment(depth - 1) };
                    } else if c == '/' && next == Some('*') {
                        i += 1;
                        state = State::Comment(depth + 1);
                    }
                }
                State::Code => {
                    if c == '/' && next == Some('/') {
                        line.comment = chars[i..].iter().collect();
                        break;
                    }
                    if c == '/' && next == Some('*') {
                        i += 1;
                        state = State::Comment(1);
                    } else if c == '"' {
                        line.code.push('"');
                        state = State::Text;
                    } else if let Some(hashes) = raw_string_hashes(&chars, i) {
                        line.code.push_str("r\"");
                        i += hashes + 1;
                        state = State::RawText(hashes);
                    } else if c == '\'' && let Some(end) = char_literal_end(&chars, i) {
                        line.code.push_str("' '");
                        i = end;
                    } else {
                        line.code.push(c);
                    }
                }
            }
            i += 1;
        }
        line.code = line.code.trim().to_owned();
        lines.push(line);
    }
    lines
}

/// Number of `#` if a raw string such as `r#"` starts at `start`.
fn raw_string_hashes(chars: &[char], start: usize) -> Option<usize> {
    let part_of_name = |i: usize| chars[i].is_alphanumeric() || chars[i] == '_';
    if chars[start] != 'r' {
        return None;
    }
    let prefixed = start > 0 && matches!(chars[start - 1], 'b' | 'c') && (start == 1 || !part_of_name(start - 2));
    if start > 0 && part_of_name(start - 1) && !prefixed {
        return None;
    }
    let hashes = chars[start + 1..].iter().take_while(|c| **c == '#').count();
    (chars.get(start + 1 + hashes) == Some(&'"')).then_some(hashes)
}

#[derive(Default)]
struct Statement {
    line: usize,
    raw: String,
    code: String,
    comments: String,
}

fn logical_statements(source: &str) -> Vec<Statement> {
    let mut out = Vec::new();
    let mut current = Statement::default();
    let mut paren_depth: i32 = 0;
    let mut bracket_depth: i32 = 0;

    for (idx, (text, line)) in source.lines().zip(scan_lines(source)).enumerate() {
        // The inside of a multi-line literal is neither code nor an annotation.
        let trimmed = if line.continues_literal { line.code.as_str() } else { text.trim() };
        if trimmed.is_empty() {
            continue;
        }
        let standalone = trimmed.starts_with("//") || trimmed.starts_with("#[") || trimmed.starts_with("#![");
        if current.raw.is_empty() && standalone {
            out.push(Statement { line: idx + 1, raw: trimmed.to_owned(), code: line.code, comments: line.comment });
            continue;
        }
        if line.code.is_empty() {
            continue;
        }
        if current.raw.is_empty() {
            current.line = idx + 1;
        } else {
            current.raw.push(' ');
            current.code.push(' ');
        }
        current.raw.push_str(trimmed);
        current.code.push_str(&line.code);
        current.comments.push_str(&line.comment);
        for c in line.code.chars() {
            match c {
                '(' => paren_depth += 1,
                ')' => paren_depth -= 1,
                '[' => bracket_depth += 1,
                ']' => bracket_depth -= 1,
                _ => {}
            }
        }
        let balanced = paren_depth <= 0 && bracket_depth <= 0;
        if balanced && line.code.ends_with([';', '{', '}']) {
            out.push(std::mem::take(&mut current));
            paren_depth = 0;
            bracket_depth = 0;
        }
    }
    if !current.raw.is_empty() {
        out.push(current);
    }
    out
}

pub fn analyze_source(path: &Path, source: &str) -> Analysis {
    analyze_source_with_options(path, source, AnalyzeOptions::default())
}

pub fn analyze_source_with_options(path: &Path, source: &str, opts: AnalyzeOptions) -> Analysis {
    let mut result = Analysis { obligations: Vec::new(), issues: Vec::new(), abstractly_proven: 0, abstractly_proven_by_category: BTreeMap::new(), assumptions: Vec::new() };
    let path_str = path.to_string_lossy();
    if path_str.contains("uniffi-rs")
        || path_str.contains("uniffi_rs")
        || path_str.ends_with(".uniffi.rs")
        || source.lines().take(5).any(|l| l.contains("autogenerated") && l.contains("uniffi"))
    {
        return result;
    }
    let mut abstract_state = AbstractInterpreter::default();
    let mir_program = ir::MirProgram::from_source(source);
    let lean_preamble = mir_program.to_lean();
    let mut current_function: Option<String> = None;
    let mut current_async_function = false;
    let mut fn_summaries: BTreeMap<String, FnSummary> = BTreeMap::new();
    let mut cfg_test_pending = false;
    let mut skip_depth: usize = 0;
    let mut allow_unsafe_pending = false;
    let mut allow_unsafe_depth: usize = 0;
    let mut unsafe_pending = false;
    let mut unsafe_depth: usize = 0;
    let mut pending_requires: Vec<String> = Vec::new();
    let mut pending_performance_suppressions: Vec<String> = Vec::new();
    // Most specific first; one line is reported once. Raw pointer types and
    // `extern fn`s with a Rust body are safe by themselves: using them
    // dangerously takes an `unsafe`, which is reported.
    let unsupported = [
        ("extern block", "FFI calls have no imported contract"),
        ("asm!", "inline assembly has no supported semantics"),
        ("transmute", "transmute changes types without a supported semantic model"),
        ("unsafe", "unsafe operations are outside the supported proof model"),
    ];
    for Statement { line: line_no, raw, code, comments } in logical_statements(source) {
        let trimmed = raw.as_str();
        if let Some(suppressions) = parse_performance_suppression(trimmed) {
            pending_performance_suppressions = suppressions;
            continue;
        }
        // The detector's own pattern table contains these words as strings.
        if trimmed.starts_with("(\"")
            || trimmed.contains("uniffi::include_scaffolding!")
            || trimmed.contains("uniffi::setup_scaffolding!")
        {
            continue;
        }
        if !opts.include_tests && trimmed.starts_with("#[cfg(test)]") {
            cfg_test_pending = true;
            continue;
        }
        let allows_unsafe = comments.contains("@allow-unsafe") || (code.starts_with('#') && code.contains("allow(unsafe_code)"));
        if allows_unsafe {
            allow_unsafe_pending = true;
            result.assumptions.push(format!("{}:{}: @allow-unsafe boundary", path.display(), line_no));
        }
        if let Some(safety_note) = trimmed.strip_prefix("// SAFETY:").or_else(|| trimmed.strip_prefix("// safety:")) {
            result.assumptions.push(format!("{}:{}: SAFETY:{}", path.display(), line_no, safety_note.trim()));
        }
        let opens = code.matches('{').count();
        let closes = code.matches('}').count();
        if skip_depth > 0 {
            skip_depth = skip_depth.saturating_add(opens).saturating_sub(closes);
            continue;
        }
        if cfg_test_pending && opens > 0 {
            skip_depth = opens.saturating_sub(closes);
            cfg_test_pending = false;
            continue;
        }
        if allow_unsafe_depth > 0 {
            allow_unsafe_depth = allow_unsafe_depth.saturating_add(opens).saturating_sub(closes);
        } else if allow_unsafe_pending && opens > 0 {
            allow_unsafe_depth = opens.saturating_sub(closes);
            allow_unsafe_pending = false;
        }
        let has_unsafe_kw = contains_keyword(&code, "unsafe");
        let opens_unsafe_scope = has_unsafe_kw && !contains_keyword(&code, "impl") && !contains_keyword(&code, "trait");
        let in_unsafe_context = unsafe_depth > 0 || opens_unsafe_scope || unsafe_pending;
        if unsafe_depth > 0 {
            unsafe_depth = unsafe_depth.saturating_add(opens).saturating_sub(closes);
        } else if (unsafe_pending || opens_unsafe_scope) && opens > 0 {
            unsafe_depth = opens.saturating_sub(closes);
            unsafe_pending = false;
        } else if opens_unsafe_scope && opens == 0 && !code.ends_with(';') {
            unsafe_pending = true;
        }
        if unsafe_pending && closes > 0 {
            unsafe_pending = false;
        }
        let is_fn_sig = extract_fn_name(&code).is_some();
        if let Some(name) = extract_fn_name(&code) {
            current_function = Some(name.to_owned());
            current_async_function = code.contains("async fn ");
            abstract_state.reset();
            let mut param_names = Vec::new();
            if let Some(parameters) = code.split_once('(').and_then(|(_, rest)| rest.split_once(')')).map(|(params, _)| params) {
                for parameter in parameters.split(',') {
                    let pieces = parameter.split(':').collect::<Vec<_>>();
                    let pname = pieces[0].trim().trim_start_matches("mut ").trim();
                    if !pname.is_empty() {
                        param_names.push(pname.to_owned());
                    }
                    if pieces.len() == 2 && (pieces[1].contains("usize") || pieces[1].contains("u8") || pieces[1].contains("u16") || pieces[1].contains("u32") || pieces[1].contains("u64") || pieces[1].contains("u128")) {
                        abstract_state.declare_nonnegative(pname);
                    }
                }
            }
            {
                let summary = fn_summaries.entry(name.to_owned()).or_default();
                summary.params = param_names;
                summary.requires = pending_requires.clone();
            }
            for req in pending_requires.drain(..) {
                abstract_state.add_assumption(req);
            }
        }
        let enters_loop = code.starts_with("for ") || code.starts_with("while ") || opens_loop(&code);
        let nested_loop = enters_loop && abstract_state.in_loop() && !small_loop_bound(&code);
        let in_loop_context = enters_loop || abstract_state.in_loop();
        let loop_binding = if enters_loop { extract_loop_binding(&code) } else { None };
        let if_guard = code.strip_prefix("if ")
            .filter(|rest| !rest.starts_with("let "))
            .and_then(|rest| rest.split_once('{').map(|(cond, _)| cond.trim().to_owned()));
        let detached = is_detached_scope_open(&code);
        for i in 0..opens {
            if i == 0 && detached {
                abstract_state.push_detached_scope();
            } else {
                abstract_state.push_scope_ex(i == 0 && enters_loop, if i == 0 { if_guard.clone() } else { None });
            }
        }
        if let Some(binding) = loop_binding {
            abstract_state.bind_loop_variable(binding);
        }
        if code.contains("return ") || code.contains("return;") || code.starts_with("break") || code.starts_with("continue") || code.contains("panic!(") {
            abstract_state.mark_early_exit();
        }
        if enters_loop && code.starts_with("for ") {
            abstract_state.observe_for_range(&code);
        }
        if !code.is_empty() {
            let unsafe_allowed = allow_unsafe_pending || allow_unsafe_depth > 0;
            if !unsafe_allowed && !code.starts_with("use ") {
                let found = unsupported.into_iter().find(|(needle, _)| match *needle {
                    "extern block" => opens_extern_block(&code),
                    "asm!" => code.contains(needle),
                    _ => contains_keyword(&code, needle),
                });
                if let Some((needle, message)) = found {
                    result.issues.push(AnalysisIssue {
                        id: format!("{}:{}", path.display(), line_no),
                        message: message.to_owned(),
                        line: line_no,
                        function: current_function.clone(),
                        source: trimmed.to_owned(),
                        unsupported: true,
                        blocking: opts.deny_unsafe,
                        category: "unsupported_semantics".to_owned(),
                        semantics: Some(format!("Operation `{needle}` has no formal model in the safe verification subset")),
                        remediation: Some("Isolate behind a safe wrapper or annotate with `// @allow-unsafe` if intentional".to_owned()),
                    });
                }
            }
            if allow_unsafe_pending && opens == 0 && !allows_unsafe {
                allow_unsafe_pending = false;
            }
            if !is_fn_sig {
                let closure_info = parse_closure_binding(&code);
                if let Some((cname, ref cparams, _)) = closure_info {
                    let summary = fn_summaries.entry(cname.to_owned()).or_default();
                    summary.params = cparams.clone();
                }
                apply_callee_summaries(&code, &fn_summaries, &mut abstract_state);
                check_callee_requires(&code, trimmed, path, line_no, current_function.as_deref(), &fn_summaries, &mut abstract_state, &mut result.obligations, &mut result.issues, &mut result.abstractly_proven, &mut result.abstractly_proven_by_category);
                let prev_issues = result.issues.len();
                automatic_checks(&code, trimmed, path, line_no, current_function.as_deref(), current_async_function, nested_loop, in_loop_context, in_unsafe_context, &pending_performance_suppressions, &mut abstract_state, &mut result.obligations, &mut result.issues, &mut result.abstractly_proven, &mut result.abstractly_proven_by_category);
                pending_performance_suppressions.clear();
                if let Some((cname, _, _)) = closure_info {
                    infer_implicit_requires(cname, &result.issues[prev_issues..], &mut fn_summaries);
                } else if let Some(ref fn_name) = current_function {
                    infer_implicit_requires(fn_name, &result.issues[prev_issues..], &mut fn_summaries);
                }
                abstract_state.observe(&code);
            }
            if let Some(ref fn_name) = current_function {
                record_fn_summary(fn_name, &code, &abstract_state, &mut fn_summaries);
            }
        }
        for _ in 0..closes {
            abstract_state.pop_scope();
        }
        let parsed = if let Some(value) = trimmed.strip_prefix("// @verify ") { Some((ObligationKind::Logical, value.to_owned())) }
        else if let Some(value) = trimmed.strip_prefix("// @requires ") {
            pending_requires.push(value.trim().to_owned());
            abstract_state.add_assumption(value.trim());
            result.assumptions.push(format!("{}:{}: @requires {}", path.display(), line_no, value.trim()));
            continue;
        }
        else if let Some(value) = trimmed.strip_prefix("// @ensures ") {
            let prop = abstract_state.assumptions().iter().rev().fold(value.trim().to_owned(), |g, a| format!("({a}) -> ({g})"));
            Some((ObligationKind::Ensures, prop))
        }
        else if let Some(value) = trimmed.strip_prefix("// @invariant ") { Some((ObligationKind::Invariant, value.to_owned())) }
        else if let Some(value) = trimmed.strip_prefix("// @verify-fn ") {
            let name = value.trim();
            Some((ObligationKind::FunctionCorrectness, format!("function_correct({name})")))
        } else { continue };
        let Some((kind, proposition)) = parsed else { continue };
        let owner = current_function.as_deref().unwrap_or("module");
        result.obligations.push(VerificationObligation {
            id: format!("{}:{}", path.display(), line_no),
            kind,
            description: format!("{owner} contract at {}:{}", path.display(), line_no),
            proposition,
            dependencies: vec![path.display().to_string()],
            lean_preamble: Some(lean_preamble.clone()),
        });
    }
    merge_boundaries(&mut result.issues);
    for _ in mir_program.equivalent_pairs() {
        result.abstractly_proven += 1;
        *result
            .abstractly_proven_by_category
            .entry("functional_equivalence".to_owned())
            .or_default() += 1;
    }
    for (base, variant, is_eq, prop) in mir_program.check_named_equiv_pairs() {
        if !is_eq {
            let msg = format!("`{variant}` is not functionally equivalent to `{base}`");
            let id = format!("{}:{}", path.display(), 1);
            result.obligations.push(VerificationObligation {
                id: id.clone(),
                kind: ObligationKind::FunctionCorrectness,
                description: format!("automatic condition `functional_equivalence` in `{variant}`"),
                proposition: prop.clone(),
                dependencies: vec![path.display().to_string()],
                lean_preamble: Some(lean_preamble.clone()),
            });
            result.issues.push(issue(
                &id,
                Some(&variant),
                &format!("fn {variant}(...) != fn {base}(...)"),
                &msg,
                1,
                "functional_equivalence",
                &prop,
            ));
        }
    }
    result
}

/// A line with a specific undefined-behaviour finding does not also need the
/// general "uses unsafe" report. The specific one takes over its severity.
fn merge_boundaries(issues: &mut Vec<AnalysisIssue>) {
    let general: BTreeMap<String, bool> =
        issues.iter().filter(|i| i.unsupported).map(|i| (i.id.clone(), i.blocking)).collect();
    let mut covered = BTreeSet::new();
    for issue in issues.iter_mut().filter(|i| !i.unsupported && i.is_unchecked_boundary()) {
        if let Some(blocking) = general.get(&issue.id) {
            issue.blocking |= blocking;
            covered.insert(issue.id.clone());
        }
    }
    issues.retain(|i| !(i.unsupported && covered.contains(&i.id)));
}

/// `loop {`, but not a name ending in "loop" as in `if in_loop {`.
fn opens_loop(code: &str) -> bool {
    code.match_indices("loop {").any(|(at, _)| !code[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_'))
}

/// `extern "C" {`, as opposed to `extern "C" fn`. String contents are already blanked.
fn opens_extern_block(code: &str) -> bool {
    code.contains("extern \"\" {") || contains_keyword(code, "extern {")
}

fn contains_keyword(haystack: &str, keyword: &str) -> bool {
    let mut start = 0;
    while let Some(pos) = haystack[start..].find(keyword) {
        let abs = start + pos;
        let before_ok = abs == 0
            || !haystack[..abs].chars().next_back().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        let after_idx = abs + keyword.len();
        let after_ok = after_idx == haystack.len()
            || !haystack[after_idx..].chars().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        if before_ok && after_ok {
            return true;
        }
        start = abs + keyword.len();
    }
    false
}

fn contains_call(haystack: &str, name: &str) -> bool {
    let mut start = 0;
    while let Some(pos) = haystack[start..].find(name) {
        let abs = start + pos;
        let before_ok = abs == 0
            || !haystack[..abs]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        let after_idx = abs + name.len();
        if before_ok && haystack[after_idx..].trim_start().starts_with('(') {
            return true;
        }
        start = abs + name.len();
    }
    false
}

fn parse_performance_suppression(line: &str) -> Option<Vec<String>> {
    let rest = line.strip_prefix("// @allow-performance")?.trim();
    if rest.is_empty() {
        return Some(vec!["all".to_owned()]);
    }
    let rest = rest.strip_prefix(':').unwrap_or(rest).trim();
    Some(rest.split(',').map(|value| value.trim().to_owned()).filter(|value| !value.is_empty()).collect())
}

fn extract_loop_binding(code: &str) -> Option<&str> {
    let rest = code.strip_prefix("for ")?.trim_start();
    let mut pieces = rest.split_whitespace();
    let mut binding = pieces.next()?.trim_matches(|c| c == '(' || c == '&');
    if binding == "mut" {
        binding = pieces.next()?.trim_matches(|c| c == '(' || c == '&');
    }
    if binding.is_empty() || binding == "_" || !binding.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        None
    } else {
        Some(binding)
    }
}

fn small_loop_bound(code: &str) -> bool {
    let Some((_, range)) = code.split_once(" in 0..") else { return false };
    let bound = range
        .trim_start_matches('=' )
        .split(|c: char| !c.is_ascii_digit())
        .next()
        .unwrap_or("");
    bound.parse::<usize>().is_ok_and(|value| value <= 16)
}

fn apply_callee_summaries(code: &str, summaries: &BTreeMap<String, FnSummary>, state: &mut AbstractInterpreter) {
    if let Some((lhs, rhs)) = code.trim_end_matches(';').split_once('=')
        && let Some(callee) = rhs.trim().split('(').next().map(str::trim)
        && let Some(summary) = summaries.get(callee)
    {
        let var = lhs.trim().trim_start_matches("let ").trim_start_matches("mut ").split(':').next().unwrap_or("").trim();
        if !var.is_empty() {
            if let Some((min, max)) = summary.return_interval {
                state.set_interval(var, min, max);
            }
            if summary.nonnegative {
                state.declare_nonnegative(var);
            }
        }
    }
    for (callee, summary) in summaries {
        if code.contains(&format!("{callee}(")) {
            for lock in &summary.acquires_locks {
                let _ = state.acquire_lock(lock);
            }
        }
    }
}

fn replace_identifier(expr: &str, ident: &str, replacement: &str) -> String {
    let mut out = String::with_capacity(expr.len());
    let mut start = 0;
    while let Some(pos) = expr[start..].find(ident) {
        let abs = start + pos;
        let before_ok = abs == 0
            || !expr[..abs].chars().next_back().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        let after_idx = abs + ident.len();
        let after_ok = after_idx == expr.len()
            || !expr[after_idx..].chars().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        if before_ok && after_ok {
            out.push_str(&expr[start..abs]);
            out.push_str(replacement);
        } else {
            out.push_str(&expr[start..after_idx]);
        }
        start = after_idx;
    }
    out.push_str(&expr[start..]);
    out
}

fn infer_implicit_requires(fn_name: &str, new_issues: &[AnalysisIssue], summaries: &mut BTreeMap<String, FnSummary>) {
    let Some(summary) = summaries.get_mut(fn_name) else { return };
    if summary.params.is_empty() {
        return;
    }
    for issue in new_issues {
        if issue.category == "requires_precondition" {
            continue;
        }
        let Some(sem) = issue.semantics.as_deref() else { continue };
        let Some(goal) = sem.strip_prefix("Requires proof of `").and_then(|s| s.strip_suffix('`')) else { continue };
        if goal == "False" {
            continue;
        }
        let is_simple_rel = [" != ", " > ", " >= ", " <= "].iter().any(|op| goal.contains(op))
            && !goal.contains("&&");
        let mentions_param = summary.params.iter().any(|p| contains_keyword(goal, p));
        if is_simple_rel && mentions_param && !summary.requires.iter().any(|r| r == goal) {
            summary.requires.push(goal.to_owned());
        }
    }
}

fn proves_requires_expr(state: &AbstractInterpreter, expr: &str) -> bool {
    let expr = expr.trim();
    if let Some((l, r)) = expr.split_once(" != ") {
        if r.trim() == "0" {
            return state.proves_nonzero(l.trim());
        }
    } else if let Some((l, r)) = expr.split_once(" > ") {
        if r.trim() == "0" {
            return state.proves_positive(l.trim());
        }
    } else if let Some((l, r)) = expr.split_once(" >= ") {
        if r.trim() == "0" {
            return state.proves_nonnegative(l.trim());
        }
    } else if let Some((l, r)) = expr.split_once(" <= ") {
        return state.proves_le(l.trim(), r.trim());
    }
    state.assumptions().iter().any(|a| a.contains(expr))
}

#[allow(clippy::too_many_arguments)]
fn check_callee_requires(
    code: &str,
    raw_line: &str,
    path: &Path,
    line_no: usize,
    function: Option<&str>,
    summaries: &BTreeMap<String, FnSummary>,
    state: &mut AbstractInterpreter,
    obligations: &mut Vec<VerificationObligation>,
    issues: &mut Vec<AnalysisIssue>,
    proven: &mut usize,
    proven_by_category: &mut BTreeMap<String, usize>,
) {
    let mut ctx = CheckCtx { path, line_no, function, raw_line, in_unsafe_context: false, state, obligations, issues, proven, proven_by_category, performance_suppressions: &[] };
    for (callee, summary) in summaries {
        if summary.requires.is_empty() || !contains_keyword(code, callee) {
            continue;
        }
        let pattern = format!("{callee}(");
        let Some((_, after)) = code.split_once(&pattern) else { continue };
        let args_str = after.split(')').next().unwrap_or("");
        let args: Vec<&str> = args_str.split(',').map(str::trim).filter(|s| !s.is_empty()).collect();
        for req in &summary.requires {
            let mut instantiated = req.clone();
            for (param, arg) in summary.params.iter().zip(args.iter()) {
                instantiated = replace_identifier(&instantiated, param, arg);
            }
            if proves_requires_expr(ctx.state, &instantiated) {
                ctx.record_proven("requires_precondition");
            } else {
                ctx.record_unproven(
                    "requires_precondition",
                    &format!("call to `{callee}` must satisfy `@requires {req}`"),
                    &instantiated,
                );
            }
        }
    }
}

fn record_fn_summary(fn_name: &str, code: &str, state: &AbstractInterpreter, summaries: &mut BTreeMap<String, FnSummary>) {
    let summary = summaries.entry(fn_name.to_owned()).or_default();
    if let Some((_, args)) = extract_method_arg(code, ".clamp(")
        && let Some((lo_str, hi_str)) = args.split_once(',')
        && let (Some(lo), Some(hi)) = (state.eval(lo_str), state.eval(hi_str))
        && lo.min <= hi.max
    {
        summary.return_interval = Some((lo.min, hi.max));
        if lo.min >= 0 {
            summary.nonnegative = true;
        }
    }
    for method in [".lock(", ".read(", ".write("] {
        if let Some((lock, _)) = extract_method_arg(code, method)
            && !lock.is_empty()
            && !summary.acquires_locks.iter().any(|l| l == lock)
        {
            summary.acquires_locks.push(lock.to_owned());
        }
    }
}

fn extract_fn_name(code: &str) -> Option<&str> {
    let after_fn = code.strip_prefix("fn ").or_else(|| code.split(" fn ").nth(1))?;
    let name = after_fn.split(['(', '<', ' ']).next()?.trim();
    if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        Some(name)
    } else {
        None
    }
}

/// Index of the closing quote if a character literal starts at `start`, or
/// `None` for a lifetime or loop label such as `'a`.
fn char_literal_end(chars: &[char], start: usize) -> Option<usize> {
    match chars.get(start + 1)? {
        // The character after the backslash may itself be a quote: `'\\''`.
        '\\' => (start + 3..chars.len()).find(|&i| chars[i] == '\''),
        '\'' => None,
        _ => (chars.get(start + 2) == Some(&'\'')).then_some(start + 2),
    }
}

/// Automatic checks apply to ordinary Rust without requiring annotations. They
/// are deliberately conservative: they identify paths that need a proof and
/// leave the exact semantic obligation to the MIR/Lean backend.
#[allow(clippy::too_many_arguments)]
fn automatic_checks(code: &str, raw_line: &str, path: &Path, line_no: usize, function: Option<&str>, in_async_function: bool, nested_loop: bool, in_loop_context: bool, in_unsafe_context: bool, performance_suppressions: &[String], state: &mut AbstractInterpreter, obligations: &mut Vec<VerificationObligation>, issues: &mut Vec<AnalysisIssue>, proven: &mut usize, proven_by_category: &mut BTreeMap<String, usize>) {
    if code.starts_with("#[") || code.starts_with("#![") || code.starts_with("use ") { return; }
    let mut ctx = CheckCtx { path, line_no, function, raw_line, in_unsafe_context, state, obligations, issues, proven, proven_by_category, performance_suppressions };
    if code.contains(".unwrap()") || code.contains(".expect(") {
        let receiver = code.split(".unwrap()").next().or_else(|| code.split(".expect(").next()).and_then(|value| value.split_whitespace().last()).unwrap_or("");
        if ctx.state.proves_unwrap(receiver) {
            ctx.record_proven("panic_free");
        } else {
            ctx.record_unproven("unchecked_panic_free", "possible panic from unchecked Result/Option use", "False");
        }
    }
    let denominator = code.find('/').or_else(|| code.find('%')).and_then(|position| {
        let rest = code.get(position + 1..)?;
        let rest = rest.strip_prefix('=').unwrap_or(rest);
        Some(rest.trim().trim_end_matches(';').split([' ', ')', ',']).next().unwrap_or(""))
    });
    if let Some(denominator) = denominator && !denominator.is_empty() {
        if ctx.state.proves_nonzero(denominator) {
            ctx.record_proven("nonzero_denominator");
        } else {
            ctx.record_unproven("nonzero_denominator", "division or remainder requires a nonzero-denominator proof", &format!("{denominator} != 0"));
        }
    }
    check_indexing_and_slices(code, &mut ctx);
    check_deep_math_and_shifts(code, &mut ctx);
    check_concurrency_and_borrows(code, &mut ctx);
    check_explicit_panics_and_resources(code, &mut ctx);
    check_security_guards(code, &mut ctx);
    check_performance_patterns(code, in_async_function, nested_loop, in_loop_context, &mut ctx);
    if opens_loop(code) {
        ctx.record_unproven("loop_terminates", "loop requires an invariant and termination proof", "False");
    }
}

fn check_performance_patterns(code: &str, in_async_function: bool, nested_loop: bool, in_loop_context: bool, ctx: &mut CheckCtx<'_>) {
    let in_loop = ctx.state.in_loop() || in_loop_context;
    let depends_on_loop = ctx.state.loop_variables().iter().any(|variable| contains_keyword(code, variable));

    // Allocations and ownership conversions in a loop are frequent sources of
    // avoidable CPU and allocator pressure. Keep this advisory because some
    // allocations are intentional and may be cheaper than reuse.
    if in_loop
        && [
            "Vec::new(",
            "Vec::with_capacity(",
            "String::new(",
            "String::with_capacity(",
            ".clone()",
            ".to_owned()",
            ".to_string()",
            ".to_vec()",
            ".collect::<Vec<",
            "format!(",
        ]
        .iter()
        .any(|needle| code.contains(needle))
    {
        ctx.record_performance(
            "allocation_in_loop",
            "allocation or cloning inside a loop may create avoidable allocation and copy overhead",
            "hoist allocation, reuse a buffer, reserve capacity, or borrow data where possible",
        );
    }

    if nested_loop {
        ctx.record_performance(
            "nested_loop_complexity",
            "nested loop may produce O(n²) work for growing input",
            "consider a HashMap/HashSet, sorting once, or an algorithm with lower complexity",
        );
    }

    if in_loop
        && (code.contains(".iter().find(")
            || code.contains(".iter().position(")
            || code.contains(".iter().any(")
            || code.contains(".iter().contains(")
            || code.contains(".contains(&"))
    {
        ctx.record_performance(
            "repeated_linear_search",
            "linear search inside a loop may produce repeated O(n) scans",
            "index the data with a HashMap/HashSet or move the search outside the loop",
        );
    }

    if in_loop
        && !depends_on_loop
        && (code.contains("Regex::new(")
            || code.contains("regex::Regex::new(")
            || code.contains("serde_json::from_str(")
            || code.contains("serde_json::from_slice(")
            || code.contains(".parse::<"))
    {
        ctx.record_performance(
            "repeated_parsing_in_loop",
            "parsing or compiling a parser/regex inside a loop repeats avoidable setup work",
            "parse once before the loop, reuse the compiled parser, or move invariant work outside",
        );
    }

    if in_loop
        && (code.contains(".sort(")
            || code.contains(".sort_by(")
            || code.contains(".sort_unstable(")
            || code.contains(".sort_unstable_by("))
    {
        ctx.record_performance(
            "repeated_sort_in_loop",
            "sorting inside a loop may repeat O(n log n) work for every iteration",
            "sort once outside the loop, maintain ordered data, or use a selection algorithm",
        );
    }

    if in_loop
        && (code.contains("std::fs::read(")
            || code.contains("std::fs::read_to_string(")
            || code.contains("File::open(")
            || code.contains("read_to_end(")
            || code.contains("read_to_string("))
    {
        ctx.record_performance(
            "repeated_file_io_in_loop",
            "whole-file or unbuffered file input inside a loop may repeat expensive I/O",
            "open once, use buffered/streaming I/O, or batch the reads outside the loop",
        );
    }

    if in_loop && code.contains("Command::new(") {
        ctx.record_performance(
            "process_spawn_in_loop",
            "creating a child process inside a loop can dominate runtime and exhaust resources",
            "batch commands, reuse a long-lived process, or move process creation outside the loop",
        );
    }

    if in_async_function && in_loop && code.contains(".await") {
        ctx.record_performance(
            "sequential_await_in_loop",
            "awaiting once per loop iteration serializes asynchronous work",
            "batch independent operations or use join_all/join! where ordering is not required",
        );
    }

    if in_loop && (code.contains("tokio::spawn") || code.contains("spawn_blocking")) {
        ctx.record_performance(
            "task_spawn_in_loop",
            "spawning an unbounded number of tasks inside a loop can increase scheduling and memory overhead",
            "use bounded concurrency, a worker pool, or a semaphore to limit in-flight tasks",
        );
    }

    if in_async_function && (code.contains("Runtime::new(") || code.contains("Builder::new_")) {
        ctx.record_performance(
            "runtime_creation_in_async",
            "creating an async runtime inside async code adds setup overhead and may panic on nesting",
            "reuse the existing runtime or move runtime construction to the application boundary",
        );
    }

    if in_async_function
        && (code.contains("std::fs::")
            || code.contains("File::open(")
            || code.contains("File::create(")
            || code.contains("read_to_string(")
            || code.contains("read_to_end(")
            || code.contains("thread::sleep(")
            || code.contains("Command::new("))
        && !code.contains("tokio::fs::")
    {
        ctx.record_performance(
            "blocking_io_in_async",
            "blocking filesystem, process, or sleep operation inside async code can stall the executor",
            "use an async API or move the blocking operation to spawn_blocking",
        );
    }

    if ctx.state.has_held_locks()
        && (code.contains(".await")
            || code.contains("std::fs::")
            || code.contains("File::")
            || code.contains("Command::new(")
            || code.contains("thread::sleep(")
            || code.contains("reqwest::")
            || code.contains("TcpStream::connect("))
    {
        ctx.record_performance(
            "lock_held_across_expensive_op",
            "lock is held while performing I/O, waiting, or another potentially expensive operation",
            "copy the required data out, release the guard, then perform the expensive operation",
        );
    }

    if code.contains(".iter().collect::<Vec<_>>().iter()")
        || code.contains(".iter().collect::<Vec<_>>().into_iter()")
        || code.contains(".to_vec().iter()")
    {
        ctx.record_performance(
            "unnecessary_collection_conversion",
            "collection is materialized only to iterate over it again",
            "iterate over the original slice or iterator directly",
        );
    }
}

fn check_explicit_panics_and_resources(code: &str, ctx: &mut CheckCtx<'_>) {
    let has_panic_macro = code.contains("panic!(") || code.contains("unreachable!(");
    let has_rayon = code.contains(".par_iter(")
        || code.contains(".into_par_iter(")
        || code.contains("rayon::join")
        || code.contains("rayon::scope");
    let has_unwrap = code.contains(".unwrap()") || code.contains(".expect(");
    if has_rayon && (has_panic_macro || has_unwrap) {
        ctx.record_unproven(
            "rayon_panic_risk",
            "panic or unwrap inside rayon parallel worker can crash the thread pool",
            "False",
        );
    }
    if has_panic_macro {
        ctx.record_unproven(
            "explicit_panic_path",
            "explicit panic!/unreachable! aborts execution on reachable path",
            "False",
        );
    }
    if code.contains(".lock().unwrap()")
        || code.contains(".lock().expect(")
        || code.contains(".read().unwrap()")
        || code.contains(".write().unwrap()")
    {
        ctx.record_unproven(
            "poisoned_lock_unwrap",
            "unwrapping lock() panics if the mutex or rwlock is poisoned",
            "False",
        );
    }
    if (code.contains("Command::new(") || code.contains("fs::") || code.contains("File::")) && has_unwrap {
        ctx.record_unproven(
            "resource_panic_risk",
            "unchecked I/O or child-process call panics on disk-full or spawn failure",
            "False",
        );
    }
    if code.contains("Command::new(") {
        let raw = ctx.raw_line;
        let invokes_shell = ["\"sh\"", "\"bash\"", "\"cmd\"", "\"powershell\""]
            .iter()
            .any(|sh| raw.contains(sh));
        let passes_cmd_flag = raw.contains("\"-c\"") || raw.contains("\"/C\"") || raw.contains("\"/c\"");
        if invokes_shell && passes_cmd_flag {
            ctx.record_unproven(
                "shell_injection_risk",
                "invoking an OS shell with -c / /C exposes child processes to command injection",
                "False",
            );
        }
    }
    if let Some((recv, arg)) = extract_method_arg(code, ".fill(")
        && arg == "0"
    {
        let lower = recv.to_ascii_lowercase();
        let is_sensitive = ["secret", "key", "token", "password", "srtp", "dtls", "hmac", "salt"]
            .iter()
            .any(|s| lower.contains(s));
        if is_sensitive
            && !code.contains("zeroize")
            && !code.contains("write_volatile")
            && !code.contains("compiler_fence")
        {
            ctx.record_unproven(
                "weak_zeroize_risk",
                "plain .fill(0) on sensitive buffer may be eliminated by compiler dead-store optimization",
                "False",
            );
        }
    }
    for alloc in ["Vec::with_capacity(", ".reserve("] {
        if let Some((_, cap)) = extract_method_arg(code, alloc)
            && !cap.is_empty()
            && !cap.chars().all(|c| c.is_ascii_digit() || c == '_')
        {
            ctx.record_unproven(
                "unchecked_oom_risk",
                "dynamic Vec capacity allocation aborts on OOM; consider try_reserve()",
                &format!("{cap} <= max_memory_budget"),
            );
        }
    }
}

fn check_security_guards(code: &str, ctx: &mut CheckCtx<'_>) {
    // 1. Path traversal sanitization tracking & check
    if ctx.raw_line.contains(".contains(\"..\")")
        || ctx.raw_line.contains(".contains('\\0')")
        || code.contains(".canonicalize(")
        || code.contains(".starts_with(")
    {
        for call in [".contains(", ".canonicalize(", ".starts_with("] {
            if let Some((recv, _)) = extract_method_arg(code, call) {
                ctx.state.mark_path_sanitized(recv.trim_start_matches('&').trim());
            }
        }
    }
    if code.contains("fs::") || code.contains("File::") {
        for pat in ["Path::new(", "PathBuf::from(", ".join("] {
            if let Some((_, arg)) = extract_method_arg(code, pat) {
                let arg = arg.trim().trim_start_matches('&').trim();
                if !arg.is_empty()
                    && arg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    if ctx.state.is_path_sanitized(arg) {
                        ctx.record_proven("path_traversal_risk");
                    } else {
                        ctx.record_unproven(
                            "path_traversal_risk",
                            "filesystem path built from unvalidated variable may allow path traversal",
                            &format!("sanitized({arg})"),
                        );
                    }
                }
            }
        }
    }

    // 2. Dropped pointer / slot reuse tracking
    if let Some((lhs, _)) = code.split_once(" = ") {
        let lhs = lhs.trim().trim_start_matches("let ").trim_start_matches("mut ").trim();
        if lhs.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            ctx.state.clear_dropped(lhs);
        }
    }
    for dropped_var in ctx.state.dropped_vars() {
        if contains_keyword(code, &dropped_var) {
            ctx.record_unproven(
                "dropped_ptr_reuse",
                "pointer or slot used after drop/free in the same scope",
                &format!("live({dropped_var})"),
            );
        }
    }
    for drop_call in ["ManuallyDrop::drop(", "ptr::drop_in_place(", "Box::from_raw("] {
        if let Some((_, arg)) = extract_method_arg(code, drop_call) {
            let var = arg.trim().trim_start_matches("&mut ").trim_start_matches('&').trim();
            if !var.is_empty() && var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                ctx.state.mark_dropped(var);
            }
        }
    }

    // 3. Secret forget / skip-Drop leak
    for forget_call in ["mem::forget(", "ManuallyDrop::new("] {
        if let Some((_, arg)) = extract_method_arg(code, forget_call) {
            let var = arg.trim();
            let lower = var.to_ascii_lowercase();
            if ["secret", "key", "token", "password", "srtp", "dtls", "hmac", "salt"]
                .iter()
                .any(|s| lower.contains(s))
            {
                ctx.record_unproven(
                    "secret_forget_risk",
                    "forgetting a sensitive binding skips Drop/ZeroizeOnDrop cleanup",
                    "False",
                );
            }
        }
    }

    // 4. Unchecked nonce/counter wrap-around
    if !code.contains(".checked_add(") {
        let nonce_var = code
            .split_once("+=")
            .and_then(|(lhs, rhs)| {
                let rhs_val = rhs.trim().trim_end_matches(';').split([' ', ')', ';', '}']).next().unwrap_or("");
                if rhs_val == "1" {
                    lhs.trim_end()
                        .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .next()
                } else {
                    None
                }
            })
            .or_else(|| {
                code.split_once(".wrapping_add(").and_then(|(lhs, rhs)| {
                    let arg = rhs.split(')').next().unwrap_or("").trim();
                    if arg == "1" {
                        lhs.rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_').next()
                    } else {
                        None
                    }
                })
            });
        if let Some(var) = nonce_var {
            let lower = var.to_ascii_lowercase();
            let is_nonce_tok = !var.is_empty()
                && lower
                    .split('_')
                    .any(|tok| matches!(tok, "nonce" | "counter" | "seq" | "iv" | "roc"));
            if is_nonce_tok {
                if ctx.state.proves_le(var, "u64::MAX") || ctx.state.proves_le(var, "max") {
                    ctx.record_proven("nonce_wrap_risk");
                } else {
                    ctx.record_unproven(
                        "nonce_wrap_risk",
                        "unbounded nonce/counter increment can wrap around and reuse nonces",
                        &format!("{var} < u64::MAX"),
                    );
                }
            }
        }
    }

    // 5. Unchecked privilege-drop / chroot calls
    for priv_call in ["setuid", "setgid", "chroot", "prctl"] {
        if contains_call(code, priv_call) {
            let checked = code.contains('?')
                || code.starts_with("if ")
                || code.contains("match ")
                || code.contains(".is_err()")
                || code.contains(".is_ok()")
                || code.contains("== 0")
                || code.contains("!= 0")
                || code.contains("!= -1")
                || code.contains(".unwrap()")
                || code.contains(".expect(");
            if !checked || code.starts_with("let _ =") {
                ctx.record_unproven(
                    "unchecked_priv_drop",
                    "ignoring setuid/setgid/chroot/prctl return value can leave process privileged",
                    "False",
                );
            }
        }
    }

    // 6. LLVM UB traps: uninitialized memory & unchecked operations
    if ctx.in_unsafe_context {
        if code.contains(".assume_init(")
            || contains_call(code, "assume_init_read")
            || code.contains("mem::zeroed(")
            || code.contains("mem::zeroed::<")
            || code.contains("mem::uninitialized(")
        {
            ctx.record_unproven(
                "uninit_ub_risk",
                "reading uninitialized or zeroed memory with invalid bit-patterns triggers LLVM UB",
                "False",
            );
        }
        if code.contains(".get_unchecked(")
            || code.contains(".get_unchecked_mut(")
            || code.contains(".unchecked_add(")
            || code.contains(".unchecked_sub(")
            || code.contains(".unchecked_mul(")
            || contains_call(code, "unreachable_unchecked")
        {
            ctx.record_unproven(
                "unchecked_ub_risk",
                "unchecked indexing/arithmetic or unreachable_unchecked triggers LLVM UB if precondition fails",
                "False",
            );
        }
    }

    // 7. HTTPS/TLS & network port security
    if code.contains("danger_accept_invalid_certs(") && code.contains("true")
        || code.contains("danger_accept_invalid_hostnames(") && code.contains("true")
    {
        ctx.record_unproven(
            "insecure_tls_config",
            "disabling TLS certificate or hostname verification exposes HTTPS traffic to MITM",
            "False",
        );
    }
    let raw = ctx.raw_line;
    if raw.contains("\"http://")
        && !raw.contains("http://localhost")
        && !raw.contains("http://127.0.0.1")
        && !raw.contains("http://[::1]")
        && !raw.contains("http://www.w3.org")
        && !raw.contains("http://schemas.")
    {
        ctx.record_unproven(
            "cleartext_http_risk",
            "cleartext http:// endpoint transmits data without TLS encryption",
            "False",
        );
    }
    if ((code.contains(".bind(") || code.contains("::bind(")) && (raw.contains("0.0.0.0:") || raw.contains("[::]:")))
        || code.contains("Ipv4Addr::UNSPECIFIED")
        || code.contains("Ipv6Addr::UNSPECIFIED")
    {
        ctx.record_unproven(
            "wildcard_bind_risk",
            "binding socket to 0.0.0.0 / UNSPECIFIED exposes service on all network interfaces",
            "False",
        );
    }

    // 8. Hardware I/O ports & MMIO bounds
    if code.contains("iopl(") || code.contains("ioperm(") {
        let checked = code.contains('?')
            || code.starts_with("if ")
            || code.contains("match ")
            || code.contains("== 0")
            || code.contains("!= 0");
        if !checked || code.starts_with("let _ =") {
            ctx.record_unproven(
                "unchecked_ioport_priv",
                "ignoring iopl/ioperm return code or opening I/O ports leaves hardware port privilege unchecked",
                "False",
            );
        }
    }
    if (code.contains("read_volatile(") || code.contains("write_volatile("))
        && (code.contains(".add(") || code.contains(".offset("))
    {
        ctx.record_unproven(
            "mmio_volatile_bounds_risk",
            "volatile MMIO access at computed offset requires region bounds and alignment proof",
            "False",
        );
    }
}

struct CheckCtx<'a> {
    path: &'a Path,
    line_no: usize,
    function: Option<&'a str>,
    raw_line: &'a str,
    in_unsafe_context: bool,
    state: &'a mut AbstractInterpreter,
    obligations: &'a mut Vec<VerificationObligation>,
    issues: &'a mut Vec<AnalysisIssue>,
    proven: &'a mut usize,
    proven_by_category: &'a mut BTreeMap<String, usize>,
    performance_suppressions: &'a [String],
}

impl CheckCtx<'_> {
    fn record_proven(&mut self, category: &str) {
        *self.proven += 1;
        *self.proven_by_category.entry(category.to_owned()).or_default() += 1;
    }

    fn record_unproven(&mut self, category: &str, message: &str, goal: &str) {
        automatic_obligation(self.path, self.line_no, self.function, category, message, goal, self.state, self.obligations);
        let id = format!("{}:{}", self.path.display(), self.line_no);
        self.issues.push(issue(&id, self.function, self.raw_line, message, self.line_no, category, goal));
    }

    fn record_performance(&mut self, category: &str, message: &str, remediation: &str) {
        if self.performance_suppressions.iter().any(|suppression| suppression == "all" || suppression == category) {
            return;
        }
        let id = format!("{}:{}", self.path.display(), self.line_no);
        if self.issues.iter().any(|existing| existing.id == id && existing.category == category) {
            return;
        }
        self.issues.push(performance_issue(
            &id,
            self.function,
            self.raw_line,
            message,
            self.line_no,
            category,
            remediation,
        ));
    }
}

fn extract_method_arg<'a>(code: &'a str, method: &str) -> Option<(&'a str, &'a str)> {
    let idx = code.find(method)?;
    let before = &code[..idx];
    let receiver = before.rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap_or(before);
    let after = &code[idx + method.len()..];
    let arg = after.split(')').next()?.trim();
    Some((receiver, arg))
}

fn check_indexing_and_slices(code: &str, ctx: &mut CheckCtx<'_>) {
    let is_indexing_syntax = code.find('[').is_some_and(|idx| {
        idx > 0 && {
            let prev = code.as_bytes()[idx - 1];
            prev.is_ascii_alphanumeric() || matches!(prev, b'_' | b')' | b']')
        }
    }) && !code.contains("vec![");
    if is_indexing_syntax && code.contains(']')
        && let Some((base_part, inner)) = code.find('[').and_then(|start| code.find(']').map(|end| (&code[..start], &code[start + 1..end])))
    {
        let base = base_part.rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap_or("collection");
        if let Some((lo, hi)) = inner.split_once("..") {
            let lo = lo.trim();
            let hi = hi.trim();
            if !lo.is_empty() && !hi.is_empty() {
                if ctx.state.proves_nonnegative(lo) && ctx.state.proves_le(lo, hi) && ctx.state.proves_index(base, hi) {
                    ctx.record_proven("slice_bounds_safe");
                } else {
                    ctx.record_unproven("slice_bounds_safe", "slice range requires ordered bounds proof", &format!("0 <= {lo} && {lo} <= {hi} && {hi} <= {base}_length"));
                }
            }
        } else if ctx.state.proves_index(base, inner) {
            ctx.record_proven("bounds_safe");
        } else {
            ctx.record_unproven("bounds_safe", "indexing operation requires a bounds proof", &format!("0 <= {inner} && {inner} < {base}_length"));
        }
    }
    for (method, category, msg) in [
        (".chunks(", "nonzero_chunk_size", "chunks() requires a strictly positive chunk size"),
        (".chunks_exact(", "nonzero_chunk_size", "chunks_exact() requires a strictly positive chunk size"),
        (".windows(", "nonzero_window_size", "windows() requires a strictly positive window size"),
        (".next_multiple_of(", "simd_alignment", "next_multiple_of() requires a strictly positive alignment tile"),
    ] {
        if let Some((_, arg)) = extract_method_arg(code, method) && !arg.is_empty() {
            if ctx.state.proves_positive(arg) {
                ctx.record_proven(category);
            } else {
                ctx.record_unproven(category, msg, &format!("{arg} > 0"));
            }
        }
    }
    for method in [".split_at(", ".split_at_mut("] {
        if let Some((base, mid)) = extract_method_arg(code, method) && !mid.is_empty() {
            if ctx.state.proves_nonnegative(mid) && ctx.state.proves_index(base, mid) {
                ctx.record_proven("slice_bounds_safe");
            } else {
                ctx.record_unproven("slice_bounds_safe", "split_at() requires midpoint within slice length", &format!("0 <= {mid} && {mid} <= {base}_length"));
            }
        }
    }
    if let Some((dst, src)) = extract_method_arg(code, ".copy_from_slice(") && !src.is_empty() {
        if ctx.state.proves_equal(&format!("{dst}.len()"), &format!("{src}.len()")) || ctx.state.proves_equal(dst, src) {
            ctx.record_proven("memory_copy_safe");
        } else {
            ctx.record_unproven("memory_copy_safe", "copy_from_slice() requires equal source and destination lengths", &format!("{dst}_length == {src}_length"));
        }
    }
    if let Some((_, align)) = extract_method_arg(code, ".align_offset(") && !align.is_empty() {
        if ctx.state.proves_power_of_two(align) {
            ctx.record_proven("memory_alignment");
        } else {
            ctx.record_unproven("memory_alignment", "align_offset() requires a nonzero power-of-two alignment", &format!("{align} > 0"));
        }
    }
    for method in [".select_nth_unstable(", ".select_nth_unstable_by("] {
        if let Some((base, arg)) = extract_method_arg(code, method) {
            let k = arg.split(',').next().unwrap_or("").trim();
            if !k.is_empty() {
                if ctx.state.proves_index(base, k) {
                    ctx.record_proven("topk_bounds");
                } else {
                    ctx.record_unproven("topk_bounds", "select_nth_unstable() requires index strictly less than slice length", &format!("0 <= {k} && {k} < {base}_length"));
                }
            }
        }
    }
    if let Some((_, divisor)) = extract_method_arg(code, ".rem_euclid(") && !divisor.is_empty() {
        if ctx.state.proves_nonzero(divisor) {
            ctx.record_proven("nonzero_denominator");
        } else {
            ctx.record_unproven("nonzero_denominator", "rem_euclid() requires a nonzero divisor", &format!("{divisor} != 0"));
        }
    }
}

fn check_deep_math_and_shifts(code: &str, ctx: &mut CheckCtx<'_>) {
    for op in [" << ", " >> "] {
        if let Some((_, rhs)) = code.split_once(op) {
            let shift = rhs.trim().trim_end_matches(';').split([' ', ')', ',', ';']).next().unwrap_or("");
            if !shift.is_empty() {
                if ctx.state.proves_shift_in_bounds(shift, 64) {
                    ctx.record_proven("shift_bounds");
                } else {
                    ctx.record_unproven("shift_bounds", "bit-shift requires shift amount within [0, 64)", &format!("0 <= {shift} && {shift} < 64"));
                }
            }
        }
    }
    if let Some((_, args)) = extract_method_arg(code, ".clamp(")
        && let Some((low, high)) = args.split_once(',')
    {
        let (low, high) = (low.trim(), high.trim());
        if ctx.state.proves_le(low, high) {
            ctx.record_proven("clamp_bounds");
        } else {
            ctx.record_unproven("clamp_bounds", "clamp() requires min <= max", &format!("{low} <= {high}"));
        }
    }
    if let Some((recv, _)) = extract_method_arg(code, ".sqrt(") && !recv.is_empty() {
        if ctx.state.proves_nonnegative(recv) {
            ctx.record_proven("domain_safe");
        } else {
            ctx.record_unproven("domain_safe", "sqrt() requires a non-negative input", &format!("{recv} >= 0"));
        }
    }
    if let Some((recv, _)) = extract_method_arg(code, ".recip(") && !recv.is_empty() {
        if ctx.state.proves_nonzero(recv) {
            ctx.record_proven("nonzero_denominator");
        } else {
            ctx.record_unproven("nonzero_denominator", "recip() requires a nonzero input", &format!("{recv} != 0"));
        }
    }
    for trig in [".acos(", ".asin("] {
        if let Some((recv, _)) = extract_method_arg(code, trig) && !recv.is_empty() {
            if ctx.state.proves_unit_interval(recv) {
                ctx.record_proven("domain_safe");
            } else {
                ctx.record_unproven("domain_safe", "inverse trig requires input in [-1, 1] to avoid NaN", &format!("-1 <= {recv} && {recv} <= 1"));
            }
        }
    }
    for log_fn in [".ln(", ".log2(", ".log10(", ".ilog2("] {
        if let Some((recv, _)) = extract_method_arg(code, log_fn) && !recv.is_empty() {
            if ctx.state.proves_positive(recv) {
                ctx.record_proven("domain_safe");
            } else {
                ctx.record_unproven("domain_safe", "logarithm requires a strictly positive input", &format!("{recv} > 0"));
            }
        }
    }
    if let Some((lhs, rhs)) = code.split_once(" as ") {
        let ty = rhs.trim().trim_end_matches(';').split([' ', ')', ',', ';']).next().unwrap_or("");
        if let Some((lo, hi)) = abstract_interpreter::int_type_bounds(ty) {
            let expr = lhs.rsplit(['=', '(', ',', ' ']).next().unwrap_or("").trim();
            if !expr.is_empty() {
                if ctx.state.proves_narrowing_cast(expr, ty) {
                    ctx.record_proven("cast_bounds");
                } else {
                    ctx.record_unproven("cast_bounds", "narrowing `as` cast requires value within target type bounds", &format!("{lo} <= {expr} && {expr} <= {hi}"));
                }
            }
        }
    }
    if let Some((lhs, rhs)) = code.split_once(" - ") {
        let minuend = lhs.rsplit(['=', '(', ',', ' ']).next().unwrap_or("").trim();
        let subtrahend = rhs.trim().trim_end_matches(';').split([' ', ')', ',', ';']).next().unwrap_or("");
        if !minuend.is_empty() && !subtrahend.is_empty() && ctx.state.is_unsigned(minuend) {
            if ctx.state.proves_le(subtrahend, minuend) {
                ctx.record_proven("unsigned_underflow_free");
            } else {
                ctx.record_unproven("unsigned_underflow_free", "unsigned subtraction requires minuend >= subtrahend to prevent underflow", &format!("{minuend} >= {subtrahend}"));
            }
        }
    }
}

fn extract_let_binding(code: &str) -> Option<&str> {
    let rest = code.strip_prefix("let ")?.trim_start();
    let rest = rest.strip_prefix("mut ").unwrap_or(rest).trim_start();
    let (lhs, _) = rest.split_once('=')?;
    let name = lhs.split(':').next()?.trim();
    if name.is_empty() || name == "_" || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    Some(name)
}

fn parse_closure_binding(code: &str) -> Option<(&str, Vec<String>, &str)> {
    let rest = code.strip_prefix("let ")?.trim_start();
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
    Some((name, parameters, body.trim()))
}

fn is_detached_scope_open(code: &str) -> bool {
    if code.starts_with("if ") || code.starts_with("for ") || code.starts_with("while ") || code.starts_with("match ") {
        return false;
    }
    if code.contains("tokio::spawn")
        || code.contains("thread::spawn")
        || code.contains("async move {")
        || code.contains("async {")
    {
        return true;
    }
    // Closure block like `|| {` or `|x| {` or `move |x| {`
    if let Some((before_brace, _)) = code.split_once('{') {
        let trimmed = before_brace.trim_end();
        if trimmed.ends_with('|') || trimmed.ends_with("||") {
            return true;
        }
        if let Some((_, after_pipe)) = trimmed.rsplit_once('|')
            && after_pipe.trim().is_empty()
        {
            return true;
        }
    }
    false
}

fn check_concurrency_and_borrows(code: &str, ctx: &mut CheckCtx<'_>) {
    for drop_fn in ["std::mem::drop(", "mem::drop(", "drop("] {
        if let Some((recv, arg)) = extract_method_arg(code, drop_fn)
            && recv.is_empty()
        {
            let guard = arg.trim();
            if !guard.is_empty() && guard.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                ctx.state.release_guard(guard);
            }
        }
    }
    let let_binding = extract_let_binding(code);
    for (method, kind) in [(".borrow(", BorrowKind::Shared), (".borrow_mut(", BorrowKind::Mutable)] {
        if let Some((cell, _)) = extract_method_arg(code, method) && !cell.is_empty() {
            if let Some(guard) = let_binding {
                ctx.state.release_guard(guard);
            }
            if let Err(msg) = ctx.state.acquire_borrow(cell, kind) {
                ctx.record_unproven("refcell_borrow_conflict", msg, "False");
            } else {
                ctx.record_proven("refcell_borrow_safe");
                if let Some(guard) = let_binding {
                    ctx.state.bind_borrow_guard(guard, cell);
                } else {
                    ctx.state.release_borrow(cell);
                }
            }
        }
    }
    if ctx.state.has_held_locks()
        && (code.contains(".await")
            || code.contains("thread::sleep")
            || code.contains("fs::")
            || code.contains("Command::new")
            || code.starts_with("for ")
            || code.starts_with("while ")
            || opens_loop(code))
    {
        ctx.record_unproven(
            "lock_contention",
            "holding lock across blocking I/O, sleep, await, or loop increases lock contention",
            "False",
        );
    }
    for method in [".lock()", ".read()", ".write()"] {
        let prefix = &method[..method.len() - 1];
        if let Some((lock, _)) = extract_method_arg(code, prefix)
            && code.contains(method)
            && !lock.is_empty()
        {
            if let Some(guard) = let_binding {
                ctx.state.release_guard(guard);
            }
            if ctx.state.in_loop() {
                ctx.record_unproven(
                    "lock_contention",
                    "acquiring lock inside a loop causes lock contention",
                    "False",
                );
            }
            if let Err(msg) = ctx.state.acquire_lock(lock) {
                ctx.record_unproven("deadlock_risk", msg, "False");
            } else {
                ctx.record_proven("lock_order_safe");
                if let Some(guard) = let_binding {
                    ctx.state.bind_lock_guard(guard, lock);
                } else {
                    ctx.state.release_lock(lock);
                }
            }
        }
    }
}

/// An unresolved automatic condition is intentionally represented as `False`
/// until the MIR-to-Lean lowering supplies its real predicate. This guarantees
/// that it reaches Lean and fails closed instead of being silently accepted.
#[allow(clippy::too_many_arguments)]
fn automatic_obligation(path: &Path, line_no: usize, function: Option<&str>, name: &str, description: &str, goal: &str, state: &AbstractInterpreter, obligations: &mut Vec<VerificationObligation>) {
    let proposition = state.assumptions().iter().rev().fold(goal.to_owned(), |goal, assumption| format!("({assumption}) -> ({goal})"));
    let mut variables = Vec::new();
    for token in proposition.split(|character: char| !character.is_ascii_alphanumeric() && character != '_') {
        if !token.is_empty()
            && token.chars().next().is_some_and(|character| character.is_ascii_alphabetic())
            && !matches!(token, "True" | "False" | "Int" | "is_some" | "is_ok" | "len" | "let" | "if" | "else" | "true" | "false")
            && !variables.iter().any(|value: &String| value == token)
        {
            variables.push(token.to_owned());
        }
    }
    let declarations = variables.iter().map(|variable| format!("variable ({variable} : Int)\n")).collect::<String>();
    obligations.push(VerificationObligation {
        id: format!("{}:{}", path.display(), line_no),
        kind: ObligationKind::Logical,
        description: format!("automatic condition `{name}` in {} at {}:{}", function.unwrap_or("module"), path.display(), line_no),
        proposition,
        dependencies: vec![path.display().to_string()],
        lean_preamble: Some(format!("import Mathlib\n{declarations}")),
    });
    let _ = description;
}

fn issue(id: &str, function: Option<&str>, source: &str, message: &str, line: usize, category: &str, goal: &str) -> AnalysisIssue {
    let remediation = match category {
        "nonzero_denominator" => "Guard with `if denom != 0` / `if denom > 0`, or use `.checked_div` / `.max(eps)`",
        "unsigned_underflow_free" => "Guard with `if lhs >= rhs` or use `.checked_sub` / `.saturating_sub`",
        "bounds_safe" | "slice_bounds_safe" | "topk_bounds" => "Prove `0 <= idx < len` (e.g. `if idx < slice.len()`) or use `.get(...)`",
        "shift_bounds" => "Guard with `if shift < 64` or use `.checked_shl` / `.checked_shr`",
        "cast_bounds" => "Clamp or guard value within target `[MIN, MAX]` before `as`, or use `try_into()`",
        "clamp_bounds" => "Ensure `min <= max` (e.g. `if min <= max`) before calling `.clamp(min, max)`",
        "domain_safe" => "Guard domain precondition (e.g. `x >= 0` for `.sqrt()`, `x > 0` for `.ln()`/`.ilog2()`, `-1 <= x <= 1` for `.acos()`/`.asin()`)",
        "refcell_borrow_conflict" => "Limit borrow lifetime with a `{ ... }` block or `drop(guard)`, or use `.try_borrow()` / `.try_borrow_mut()`",
        "deadlock_risk" => "Release prior locks before acquiring new ones, or enforce a consistent global lock order",
        "lock_contention" => "Hoist lock acquisition outside loops and drop lock guards before I/O, sleep, or `.await`",
        "memory_copy_safe" => "Assert `dst.len() == src.len()` before `copy_from_slice`",
        "memory_alignment" | "simd_alignment" | "nonzero_chunk_size" | "nonzero_window_size" => "Ensure tile/chunk/alignment > 0 (and power-of-two for `align_offset`)",
        "unchecked_panic_free" => "Replace `.unwrap()` / `.expect()` with `?`, `match`, or `if let Some/Ok`",
        "explicit_panic_path" => "Return `Result`/`Option` instead of `panic!()`/`unreachable!()`, or prove unreachable via `@requires`",
        "poisoned_lock_unwrap" => "Handle `PoisonError` via `match`/`map_err` or `.unwrap_or_else(|e| e.into_inner())`",
        "resource_panic_risk" => "Propagate I/O and child-process `Result` errors with `?` instead of `.unwrap()`",
        "unchecked_oom_risk" => "Use `.try_reserve(cap)?` and bound `cap <= max_memory_budget`",
        "rayon_panic_risk" => "Use `try_for_each` / `Result` collection inside rayon workers instead of `.unwrap()` or `panic!()`",
        "shell_injection_risk" => "Invoke the target executable directly with `.arg(...)` instead of `sh -c` / `cmd /C`",
        "weak_zeroize_risk" => "Use `zeroize::Zeroize` or `ptr::write_volatile` + `atomic::compiler_fence`",
        "path_traversal_risk" => "Validate `!arg.contains(\"..\")`, canonicalize, and verify `.starts_with(base)` before I/O",
        "dropped_ptr_reuse" => "Do not access a pointer/slot after `ManuallyDrop::drop` or `drop_in_place`",
        "secret_forget_risk" => "Avoid `mem::forget`/`ManuallyDrop::new` on secrets so `ZeroizeOnDrop` runs",
        "nonce_wrap_risk" => "Use `.checked_add(1)` or guard `nonce < MAX` before incrementing",
        "unchecked_priv_drop" => "Check the return status of `setuid`/`setgid`/`chroot`/`prctl` and abort on failure",
        "requires_precondition" => "Ensure the caller guards or proves the callee's `@requires` precondition before calling",
        "functional_equivalence" => "Align the variant's implementation with the base function or prove equivalence in Lean",
        "uninit_ub_risk" => "Initialize all fields safely or use `MaybeUninit::write` / `Default::default()`",
        "unchecked_ub_risk" => "Use checked `.get()` / `.checked_add()` or prove bounds before unchecked ops",
        "insecure_tls_config" => "Remove `danger_accept_invalid_certs(true)` / `danger_accept_invalid_hostnames(true)` and verify certificates",
        "cleartext_http_risk" => "Use `https://` for non-localhost endpoints",
        "wildcard_bind_risk" => "Bind internal listeners to `127.0.0.1` / `Ipv4Addr::LOCALHOST` instead of `0.0.0.0`",
        "unchecked_ioport_priv" => "Check the return status of `ioperm`/`iopl` and restrict port ranges minimally",
        "mmio_volatile_bounds_risk" => "Verify MMIO offset < BAR size and address alignment before `read_volatile`/`write_volatile`",
        "loop_terminates" => "Add an explicit `// @invariant <prop>` or bounded `for` / `while` condition",
        _ => "Add an explicit guard or `// @requires` contract",
    };
    AnalysisIssue {
        id: id.to_owned(),
        message: message.to_owned(),
        line,
        function: function.map(str::to_owned),
        source: source.to_owned(),
        unsupported: false,
        blocking: matches!(category, "refcell_borrow_conflict" | "deadlock_risk"),
        category: category.to_owned(),
        semantics: Some(format!("Requires proof of `{goal}`")),
        remediation: Some(remediation.to_owned()),
    }
}

fn performance_issue(
    id: &str,
    function: Option<&str>,
    source: &str,
    message: &str,
    line: usize,
    category: &str,
    remediation: &str,
) -> AnalysisIssue {
    AnalysisIssue {
        id: id.to_owned(),
        message: message.to_owned(),
        line,
        function: function.map(str::to_owned),
        source: source.to_owned(),
        unsupported: false,
        blocking: false,
        category: category.to_owned(),
        semantics: Some("Performance heuristic; benchmark before changing behavior".to_owned()),
        remediation: Some(remediation.to_owned()),
    }
}

pub fn discover_contracts(path: &Path) -> Vec<VerificationObligation> { analyze(path).obligations }

#[cfg(test)]
mod tests {
    use super::{analyze_source, analyze_source_with_options, scan_lines, AnalyzeOptions};
    use std::path::Path;

    #[test]
    fn strips_char_literals_but_keeps_lifetimes() {
        for (input, expected) in [
            ("s.split('(')", "s.split(' ')"),
            ("['{', '\\'', '\\\\', '\\u{7b}', b'\"']", "[' ', ' ', ' ', ' ', b' ']"),
            ("fn f<'a>(x: &'a str, y: &'a [u8])", "fn f<'a>(x: &'a str, y: &'a [u8])"),
            ("'outer: loop { break 'outer; }", "'outer: loop { break 'outer; }"),
        ] {
            assert_eq!(scan_lines(input)[0].code, expected);
        }
    }

    fn boundaries(src: &str) -> Vec<(usize, String)> {
        analyze_source(Path::new("b.rs"), src).issues.into_iter().filter(|i| i.is_unchecked_boundary()).map(|i| (i.line, i.category)).collect()
    }

    #[test]
    fn literals_and_comments_across_lines_are_not_code() {
        for (open, close) in [("r#\"", "\"#"), ("\"", "\""), ("/*", "*/")] {
            let src = format!("fn a() {{\n    let _s = 1; {open}\n// @allow-unsafe\nunsafe {{ x.get_unchecked(0) }} }} (\n{close};\n}}\nfn b() {{\n    unsafe {{ go() }}\n}}\n");
            assert_eq!(boundaries(&src), [(8, "unsupported_semantics".to_owned())], "{open}");
            assert!(analyze_source(Path::new("b.rs"), &src).assumptions.is_empty());
        }
        // A trailing comment must not hide the rest of a multi-line statement.
        assert_eq!(boundaries("fn a() {\n    go(1, // first\n        unsafe { two() });\n}\n").len(), 1);
    }

    #[test]
    fn reports_only_real_boundaries_once_per_line() {
        for safe in ["pub struct P(*mut u8);", "pub fn f(p: *const u8) -> bool { p.is_null() }", "fn f(a: &u8) -> bool { std::ptr::eq(a, a) }", "pub type F = extern \"C\" fn(i32);", "pub extern \"C\" fn f(x: i32) -> i32 { x }", "use std::mem::transmute;"] {
            assert_eq!(boundaries(safe), [], "{safe}");
        }
        let general = "unsupported_semantics".to_owned();
        assert_eq!(boundaries("unsafe extern \"C\" { fn go(); }"), [(1, general.clone())]);
        assert_eq!(boundaries("extern \"system\" {\n    fn go();\n}"), [(1, general.clone())]);
        assert_eq!(boundaries("unsafe impl Send for P {}"), [(1, general)]);
        let src = "fn f(v: &[u8]) -> u8 {\n    unsafe { *v.get_unchecked(0) }\n}";
        assert_eq!(boundaries(src), [(2, "unchecked_ub_risk".to_owned())]);
        let strict = analyze_source_with_options(Path::new("b.rs"), src, AnalyzeOptions { deny_unsafe: true, ..Default::default() });
        assert!(strict.issues.iter().any(|i| i.category == "unchecked_ub_risk" && i.blocking), "--deny-unsafe still blocks");
    }

    #[test]
    fn names_ending_in_loop_are_not_loops() {
        let categories = |src: &str| analyze_source(Path::new("l.rs"), src).issues.into_iter().map(|i| i.category).collect::<Vec<_>>();
        assert_eq!(categories("fn a(in_loop: bool) {\n    if in_loop {\n        let _v = Vec::new();\n    }\n}\n"), Vec::<String>::new());
        assert!(categories("fn a() {\n    loop {\n        go();\n    }\n}\n").contains(&"loop_terminates".to_owned()));
        assert!(categories("fn a() {\n    'x: loop {\n        go();\n    }\n}\n").contains(&"loop_terminates".to_owned()));
    }

    #[test]
    fn char_literals_do_not_merge_later_functions() {
        for literal in ["'('", "'['", "'{'", "'}'", "'\"'", "'\\''"] {
            let src = format!("fn a(s: &str) -> usize {{\n    let n = s.split({literal}).count();\n    n\n}}\nfn b(v: &[u8], i: usize) -> u8 {{\n    unsafe {{ *v.get_unchecked(i) }}\n}}\n");
            let analysis = analyze_source(Path::new("chars.rs"), &src);
            let issue = analysis.issues.iter().find(|i| i.category == "unchecked_ub_risk").expect("boundary is reported");
            assert_eq!((issue.function.as_deref(), issue.line), (Some("b"), 6), "after {literal}");
        }
    }

    #[test]
    fn resets_assumptions_between_functions_and_blocks() {
        let src = r#"
fn first(x: i32) -> i32 {
    if x != 0 {
        let a = 10 / x;
        return a;
    }
    10 / x
}
fn second(x: i32) -> i32 {
    10 / x
}
"#;
        let analysis = analyze_source(Path::new("test.rs"), src);
        assert_eq!(analysis.abstractly_proven, 1);
        assert_eq!(analysis.obligations.len(), 2);
    }

    #[test]
    fn ignores_comments_and_strings_in_automatic_checks() {
        let src = r#"
#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]
static TELEMETRY: OnceLock<Mutex<Option<Dto>>> = OnceLock::new();
fn clean() {
    // unsafe a / b [0] .unwrap()
    let s = "a / b [0] .unwrap() unsafe";
    cmd.args(["-NoProfile", s]);
}
"#;
        let analysis = analyze_source(Path::new("clean.rs"), src);
        assert!(analysis.issues.is_empty(), "unexpected issues: {:?}", analysis.issues);
        assert!(analysis.obligations.is_empty());
    }

    #[test]
    fn flags_shell_injection_and_weak_zeroize() {
        let src = r#"
fn run_and_clear(user_cmd: &str, mut api_secret: [u8; 32]) {
    let _ = Command::new("sh").args(["-c", user_cmd]);
    api_secret.fill(0);
}
"#;
        let analysis = analyze_source(Path::new("sec.rs"), src);
        let cats: Vec<&str> = analysis.issues.iter().map(|i| i.category.as_str()).collect();
        assert!(cats.contains(&"shell_injection_risk"), "missing shell_injection_risk in {cats:?}");
        assert!(cats.contains(&"weak_zeroize_risk"), "missing weak_zeroize_risk in {cats:?}");
    }

    #[test]
    fn checks_zero_annotation_rust_guard_rules() {
        let unsafe_src = r#"
fn bad(user_path: &str, mut ptr_slot: ManuallyDrop<u64>, secret_key: [u8; 32], mut nonce: u64) {
    let _ = fs::read(Path::new(user_path));
    unsafe { ManuallyDrop::drop(&mut ptr_slot); }
    let _ = *ptr_slot;
    mem::forget(secret_key);
    nonce += 1;
    let _ = setuid(1000);
}
"#;
        let bad = analyze_source(Path::new("bad_sec.rs"), unsafe_src);
        let cats: Vec<&str> = bad.issues.iter().map(|i| i.category.as_str()).collect();
        for expected in [
            "path_traversal_risk",
            "dropped_ptr_reuse",
            "secret_forget_risk",
            "nonce_wrap_risk",
            "unchecked_priv_drop",
        ] {
            assert!(cats.contains(&expected), "missing {expected} in {cats:?}");
        }

        let safe_src = r#"
fn good(user_path: &str, mut nonce: u64) {
    if !user_path.contains("..") {
        let _ = fs::read(Path::new(user_path));
    }
    if nonce < u64::MAX {
        nonce += 1;
    }
    if setuid(1000) != 0 { return; }
}
"#;
        let good = analyze_source(Path::new("good_sec.rs"), safe_src);
        let good_cats: Vec<&str> = good.issues.iter().map(|i| i.category.as_str()).collect();
        assert!(!good_cats.contains(&"path_traversal_risk"), "unexpected path_traversal_risk: {good_cats:?}");
        assert!(!good_cats.contains(&"nonce_wrap_risk"), "unexpected nonce_wrap_risk: {good_cats:?}");
        assert!(!good_cats.contains(&"unchecked_priv_drop"), "unexpected unchecked_priv_drop: {good_cats:?}");
        assert!(good.abstractly_proven >= 2, "expected path & nonce checks to be auto-proven");
    }

    #[test]
    fn allows_sequential_dropped_and_detached_locks() {
        let clean_src = r#"
fn sequential_and_detached() {
    m.lock().unwrap().push(1);
    m.lock().unwrap().push(2);
    let g1 = a.lock();
    drop(g1);
    let g2 = b.lock();
    drop(g2);
    let _f1 = || { let _x = b.lock(); };
    let _f2 = || { let _y = a.lock(); };
    let _held = a.lock();
    tokio::spawn(async move {
        let _inner = a.lock();
    });
}
"#;
        let analysis = analyze_source(Path::new("locks_ok.rs"), clean_src);
        let blocking: Vec<&str> = analysis
            .issues
            .iter()
            .filter(|i| i.blocking)
            .map(|i| i.category.as_str())
            .collect();
        assert!(blocking.is_empty(), "false positive deadlock/borrow: {blocking:?}");
    }

    #[test]
    fn ignores_non_crypto_active_and_invoicing_in_nonce_check() {
        let src = r#"
fn month_close(mut total_issued_active: i64, mut total_active: i64, amount: i64) {
    total_issued_active += amount.abs();
    respond((|| { total_active += 1; }));
    let _ = (total_issued_active, total_active);
}
"#;
        let analysis = analyze_source(Path::new("month_close.rs"), src);
        assert!(
            !analysis.issues.iter().any(|i| i.category == "nonce_wrap_risk"),
            "false positive nonce_wrap_risk: {:?}",
            analysis.issues
        );
    }

    #[test]
    fn proves_float_denominators_and_slice_length_patterns() {
        let src = r#"
fn math_and_slices(x: f64, y: f64, d: f64, v: &[f64]) {
    let _a = x / 2.0;
    let _b = x / 1e-6;
    if d > 0.0 {
        let _c = x / d;
    }
    let eps = y.max(1e-6);
    let _d = x / eps;
    if v.is_empty() {
        return;
    }
    let _first = v[0];
    let _last = v[v.len() - 1];
    let n = v.len();
    for i in 0..n {
        let _ = v[i];
    }
    for (j, _) in v.iter().enumerate() {
        let _ = v[j];
    }
}
"#;
        let analysis = analyze_source(Path::new("math_slices.rs"), src);
        assert!(analysis.issues.is_empty(), "unexpected unproven issues: {:?}", analysis.issues);
        assert!(analysis.abstractly_proven >= 8, "expected >= 8 proven, got {}", analysis.abstractly_proven);
    }

    #[test]
    fn flags_webrtc_key_zeroize_and_roc_wrap() {
        let src = r#"
fn srtp_send(mut srtp_salt: [u8; 14], mut roc: u32) {
    roc += 1;
    srtp_salt.fill(0);
}
"#;
        let analysis = analyze_source(Path::new("srtp.rs"), src);
        let cats: Vec<&str> = analysis.issues.iter().map(|i| i.category.as_str()).collect();
        assert!(cats.contains(&"nonce_wrap_risk"), "missing nonce_wrap_risk in {cats:?}");
        assert!(cats.contains(&"weak_zeroize_risk"), "missing weak_zeroize_risk in {cats:?}");
    }

    #[test]
    fn enforces_callee_requires_at_call_sites() {
        let src = r#"
// @requires x > 0
fn divide_pos(x: i32) -> i32 {
    100 / x
}

fn bad_caller(y: i32) -> i32 {
    divide_pos(y)
}

fn good_caller(y: i32) -> i32 {
    if y > 0 {
        return divide_pos(y);
    }
    divide_pos(5)
}
"#;
        let analysis = analyze_source(Path::new("precond.rs"), src);
        let precond_issues: Vec<_> = analysis
            .issues
            .iter()
            .filter(|i| i.category == "requires_precondition")
            .collect();
        assert_eq!(precond_issues.len(), 1, "expected only bad_caller to fail precondition: {precond_issues:?}");
        assert_eq!(precond_issues[0].function.as_deref(), Some("bad_caller"));
        assert_eq!(
            analysis.abstractly_proven_by_category.get("requires_precondition").copied(),
            Some(2)
        );
    }

    #[test]
    fn infers_and_enforces_implicit_callee_preconditions_without_tags() {
        let src = r#"
fn divide_plain(x: i32) -> i32 {
    100 / x
}

fn bad_plain(y: i32) -> i32 {
    divide_plain(y)
}

fn good_plain(y: i32) -> i32 {
    if y != 0 {
        return divide_plain(y);
    }
    divide_plain(5)
}
"#;
        let analysis = analyze_source(Path::new("implicit_precond.rs"), src);
        let precond_issues: Vec<_> = analysis
            .issues
            .iter()
            .filter(|i| i.category == "requires_precondition")
            .collect();
        assert_eq!(precond_issues.len(), 1, "expected only bad_plain to fail implicit precondition: {precond_issues:?}");
        assert_eq!(precond_issues[0].function.as_deref(), Some("bad_plain"));
        assert_eq!(
            analysis.abstractly_proven_by_category.get("requires_precondition").copied(),
            Some(2)
        );
    }

    #[test]
    fn tracks_whole_function_equivalence_out_of_the_box() {
        let src = r#"
fn compute(a: i64, b: i64) -> i64 {
    return (a + b) * 2;
}

fn compute_fast(x: i64, y: i64) -> i64 {
    let sum = y + x;
    2 * sum
}

fn compute_v2(x: i64, y: i64) -> i64 {
    x + y
}
"#;
        let analysis = analyze_source(Path::new("equiv_fns.rs"), src);
        assert_eq!(
            analysis.abstractly_proven_by_category.get("functional_equivalence").copied(),
            Some(1)
        );
        assert!(
            analysis.issues.iter().any(|i| i.category == "functional_equivalence" && i.function.as_deref() == Some("compute_v2")),
            "expected compute_v2 divergence issue: {:?}",
            analysis.issues
        );
    }

    #[test]
    fn tracks_closure_bindings_for_preconditions_and_equivalence() {
        let src = r#"
fn demo(y: i32) -> i32 {
    let calculate = |a: i32, b: i32| a + b;
    let calculate_fast = |x: i32, y: i32| y + x;
    let div = |a: i32, b: i32| a / b;
    let _ok = calculate(10, 20);
    let _bad = div(10, y);
    if y != 0 {
        return div(10, y);
    }
    calculate_fast(10, 20)
}
"#;
        let analysis = analyze_source(Path::new("closure_track.rs"), src);
        assert_eq!(
            analysis.abstractly_proven_by_category.get("functional_equivalence").copied(),
            Some(1)
        );
        assert_eq!(
            analysis.abstractly_proven_by_category.get("requires_precondition").copied(),
            Some(1)
        );
        assert!(
            analysis.issues.iter().any(|i| i.category == "requires_precondition" && i.message.contains("div")),
            "expected unguarded div(10, y) precondition issue: {:?}",
            analysis.issues
        );
    }

    #[test]
    fn flags_llvm_uninit_and_unchecked_ub_risks() {
        let src = r#"
unsafe fn ub_traps(buf: &[u8], i: usize, a: u32, b: u32) -> u32 {
    let _z: u32 = std::mem::zeroed();
    let _x = buf.get_unchecked(i);
    a.unchecked_add(b)
}
"#;
        let analysis = analyze_source(Path::new("llvm_ub.rs"), src);
        let cats: Vec<&str> = analysis.issues.iter().map(|i| i.category.as_str()).collect();
        assert!(cats.contains(&"uninit_ub_risk"), "missing uninit_ub_risk in {cats:?}");
        assert!(cats.contains(&"unchecked_ub_risk"), "missing unchecked_ub_risk in {cats:?}");
    }

    #[test]
    fn ignores_safe_get_unchecked_method_outside_unsafe() {
        let safe_src = r#"
struct SafeMap;
impl SafeMap {
    fn get_unchecked(&self, k: usize) -> usize { k }
}
fn caller(m: &SafeMap) -> usize {
    m.get_unchecked(0)
}
"#;
        let safe_analysis = analyze_source(Path::new("safe_get.rs"), safe_src);
        assert!(
            !safe_analysis.issues.iter().any(|i| i.category == "unchecked_ub_risk"),
            "safe method named get_unchecked should not be flagged: {:?}",
            safe_analysis.issues
        );

        let unsafe_block_src = r#"
fn caller(buf: &[u8], i: usize) -> u8 {
    unsafe {
        *buf.get_unchecked(i)
    }
}
"#;
        let unsafe_analysis = analyze_source(Path::new("unsafe_get.rs"), unsafe_block_src);
        assert!(
            unsafe_analysis.issues.iter().any(|i| i.category == "unchecked_ub_risk"),
            "unsafe block get_unchecked should be flagged: {:?}",
            unsafe_analysis.issues
        );
    }

    #[test]
    fn ignores_prefixed_priv_drop_and_ub_helper_names() {
        let src = r#"
fn mock_setuid(_id: u32) {}
fn test_chroot(_p: &str) {}
unsafe fn my_unreachable_unchecked() {}
fn caller() {
    mock_setuid(0);
    test_chroot("/");
    unsafe { my_unreachable_unchecked(); }
}
"#;
        let analysis = analyze_source(Path::new("prefixed_helpers.rs"), src);
        assert!(
            !analysis.issues.iter().any(|i| matches!(i.category.as_str(), "unchecked_priv_drop" | "unchecked_ub_risk")),
            "prefixed helper names should not be flagged: {:?}",
            analysis.issues
        );
    }

    #[test]
    fn flags_https_tls_port_and_hardware_ioport_mmio_risks() {
        let src = r#"
fn net_and_hw(bar: *mut u32, off: usize) {
    let _c = Client::builder().danger_accept_invalid_certs(true);
    let _url = "http://api.example.com/v1";
    let _l = TcpListener::bind("0.0.0.0:8080");
    let _ = libc::ioperm(0x3f8, 8, 1);
    unsafe { std::ptr::write_volatile(bar.add(off), 1); }
}
"#;
        let analysis = analyze_source(Path::new("net_hw.rs"), src);
        let cats: Vec<&str> = analysis.issues.iter().map(|i| i.category.as_str()).collect();
        for expected in [
            "insecure_tls_config",
            "cleartext_http_risk",
            "wildcard_bind_risk",
            "unchecked_ioport_priv",
            "mmio_volatile_bounds_risk",
        ] {
            assert!(cats.contains(&expected), "missing {expected} in {cats:?}");
        }
    }

    #[test]
    fn detects_high_value_performance_patterns() {
        let src = r#"
async fn scan(items: &[String], needle: &str, lock: &Mutex<Vec<String>>) {
    for item in items {
        let copied = item.clone();
        let _ = items.iter().find(|value| value.as_str() == needle);
        let _ = copied.iter().collect::<Vec<_>>().iter();
        let _ = regex::Regex::new(needle);
        let _ = item.parse::<u64>();
        let mut sorted = items.to_vec();
        sorted.sort_unstable();
        let _guard = lock.lock().unwrap();
        let _ = std::fs::read_to_string("input.txt");
        let _ = Command::new("helper");
        let _ = async_work(item).await;
        tokio::spawn(async move { async_work(item).await });
        let mut value = 0;
        for other in items {
            value += other.len();
        }
        let _ = value;
    }
}
"#;
        let analysis = analyze_source(Path::new("performance.rs"), src);
        let categories: Vec<&str> = analysis.issues.iter().map(|issue| issue.category.as_str()).collect();
        for expected in [
            "allocation_in_loop",
            "repeated_linear_search",
            "unnecessary_collection_conversion",
            "blocking_io_in_async",
            "lock_held_across_expensive_op",
            "nested_loop_complexity",
            "repeated_parsing_in_loop",
            "repeated_sort_in_loop",
            "repeated_file_io_in_loop",
            "process_spawn_in_loop",
            "sequential_await_in_loop",
            "task_spawn_in_loop",
        ] {
            assert!(categories.contains(&expected), "missing {expected} in {categories:?}");
        }
        assert!(analysis
            .issues
            .iter()
            .filter(|issue| categories.contains(&issue.category.as_str()))
            .all(|issue| !issue.blocking));
    }

    #[test]
    fn respects_performance_suppressions_and_small_loop_bounds() {
        let src = r#"
fn intentionally_small() {
    for outer in 0..2 {
        // @allow-performance: allocation_in_loop
        let _buffer = Vec::new();
        for inner in 0..2 {
            // @allow-performance: allocation_in_loop
            let _value = String::new();
        }
    }
}
"#;
        let analysis = analyze_source(Path::new("performance_suppressed.rs"), src);
        assert!(!analysis.issues.iter().any(|issue| issue.category == "allocation_in_loop"));
        assert!(!analysis.issues.iter().any(|issue| issue.category == "nested_loop_complexity"));
    }
}

