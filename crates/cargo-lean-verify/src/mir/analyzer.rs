//! MIR integration boundary. The stable MVP uses source-level contracts while
//! keeping this crate as the seam for rustc-driver MIR extraction.
use crate::core::{AnalysisIssue, ObligationKind, VerificationObligation};
use std::fs;
use std::path::Path;
use std::collections::BTreeMap;

use super::abstract_interpreter::{self, AbstractInterpreter, BorrowKind};
use super::ir;

pub struct Analysis {
    pub obligations: Vec<VerificationObligation>,
    pub issues: Vec<AnalysisIssue>,
    pub abstractly_proven: usize,
    pub abstractly_proven_by_category: BTreeMap<String, usize>,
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
    let Ok(source) = fs::read_to_string(path) else { return Analysis { obligations: Vec::new(), issues: Vec::new(), abstractly_proven: 0, abstractly_proven_by_category: BTreeMap::new() } };
    analyze_source_with_options(path, &source, opts)
}

#[derive(Default, Clone)]
struct FnSummary {
    return_interval: Option<(i128, i128)>,
    nonnegative: bool,
    acquires_locks: Vec<String>,
}

fn logical_statements(source: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut buf = String::new();
    let mut start_line = 0usize;
    let mut paren_depth: i32 = 0;
    let mut bracket_depth: i32 = 0;

    for (idx, line) in source.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if buf.is_empty() && (trimmed.starts_with("//") || trimmed.starts_with("#[") || trimmed.starts_with("#![")) {
            out.push((idx + 1, trimmed.to_owned()));
            continue;
        }
        if trimmed.starts_with("//") {
            continue;
        }
        if buf.is_empty() {
            start_line = idx + 1;
        } else {
            buf.push(' ');
        }
        buf.push_str(trimmed);
        let code = strip_comments_and_strings(trimmed);
        for c in code.chars() {
            match c {
                '(' => paren_depth += 1,
                ')' => paren_depth -= 1,
                '[' => bracket_depth += 1,
                ']' => bracket_depth -= 1,
                _ => {}
            }
        }
        let balanced = paren_depth <= 0 && bracket_depth <= 0;
        if balanced && (code.ends_with(';') || code.ends_with('{') || code.ends_with('}')) {
            out.push((start_line, std::mem::take(&mut buf)));
            paren_depth = 0;
            bracket_depth = 0;
        }
    }
    if !buf.is_empty() {
        out.push((start_line, buf));
    }
    out
}

pub fn analyze_source(path: &Path, source: &str) -> Analysis {
    analyze_source_with_options(path, source, AnalyzeOptions::default())
}

pub fn analyze_source_with_options(path: &Path, source: &str, opts: AnalyzeOptions) -> Analysis {
    let mut result = Analysis { obligations: Vec::new(), issues: Vec::new(), abstractly_proven: 0, abstractly_proven_by_category: BTreeMap::new() };
    let mut abstract_state = AbstractInterpreter::default();
    let lean_preamble = ir::MirProgram::from_source(source).to_lean();
    let mut current_function: Option<String> = None;
    let mut fn_summaries: BTreeMap<String, FnSummary> = BTreeMap::new();
    let mut cfg_test_pending = false;
    let mut skip_depth: usize = 0;
    let mut allow_unsafe_pending = false;
    let mut allow_unsafe_depth: usize = 0;
    let mut pending_requires: Vec<String> = Vec::new();
    let unsupported = [
        ("unsafe", "unsafe operations are outside the supported proof model"),
        ("asm!", "inline assembly has no supported semantics"),
        ("transmute", "transmute changes types without a supported semantic model"),
        ("extern \"C\"", "FFI calls have no imported contract"),
        ("std::ptr::", "raw-pointer operations are not supported"),
        ("*mut ", "raw mutable pointers are not supported"),
        ("*const ", "raw const pointers are not supported"),
    ];
    for (line_no, stmt) in logical_statements(source) {
        let trimmed = stmt.as_str();
        let code = strip_comments_and_strings(trimmed);
        // The detector's own pattern table contains these words as strings.
        if trimmed.starts_with("(\"") { continue; }
        if !opts.include_tests && trimmed.starts_with("#[cfg(test)]") {
            cfg_test_pending = true;
            continue;
        }
        if trimmed.contains("@allow-unsafe") || trimmed.contains("allow(unsafe_code)") {
            allow_unsafe_pending = true;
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
        let is_fn_sig = extract_fn_name(&code).is_some();
        if let Some(name) = extract_fn_name(&code) {
            current_function = Some(name.to_owned());
            abstract_state.reset();
            for req in pending_requires.drain(..) {
                abstract_state.add_assumption(req);
            }
            if let Some(parameters) = code.split_once('(').and_then(|(_, rest)| rest.split_once(')')).map(|(params, _)| params) {
                for parameter in parameters.split(',') {
                    let pieces = parameter.split(':').collect::<Vec<_>>();
                    if pieces.len() == 2 && (pieces[1].contains("usize") || pieces[1].contains("u8") || pieces[1].contains("u16") || pieces[1].contains("u32") || pieces[1].contains("u64") || pieces[1].contains("u128")) {
                        abstract_state.declare_nonnegative(pieces[0].trim().trim_start_matches("mut ").trim());
                    }
                }
            }
        }
        let enters_loop = code.starts_with("for ") || code.starts_with("while ") || code.contains("loop {");
        let if_guard = code.strip_prefix("if ")
            .filter(|rest| !rest.starts_with("let "))
            .and_then(|rest| rest.split_once('{').map(|(cond, _)| cond.trim().to_owned()));
        for i in 0..opens {
            abstract_state.push_scope_ex(i == 0 && enters_loop, if i == 0 { if_guard.clone() } else { None });
        }
        if code.contains("return ") || code.contains("return;") || code.starts_with("break") || code.starts_with("continue") || code.contains("panic!(") {
            abstract_state.mark_early_exit();
        }
        if enters_loop && code.starts_with("for ") {
            abstract_state.observe_for_range(&code);
        }
        if !code.is_empty() {
            let unsafe_allowed = allow_unsafe_pending || allow_unsafe_depth > 0;
            if !unsafe_allowed {
                for (needle, message) in unsupported {
                    let matched = match needle {
                        "unsafe" | "transmute" => contains_keyword(&code, needle),
                        "extern \"C\"" => trimmed.contains(needle),
                        _ => code.contains(needle),
                    };
                    if matched {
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
            }
            if allow_unsafe_pending && opens == 0 && !trimmed.contains("@allow-unsafe") && !trimmed.contains("allow(unsafe_code)") {
                allow_unsafe_pending = false;
            }
            if !is_fn_sig {
                apply_callee_summaries(&code, &fn_summaries, &mut abstract_state);
                automatic_checks(&code, trimmed, path, line_no, current_function.as_deref(), &mut abstract_state, &mut result.obligations, &mut result.issues, &mut result.abstractly_proven, &mut result.abstractly_proven_by_category);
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
    result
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

fn strip_comments_and_strings(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    let mut in_string = false;
    let mut escape = false;
    while i < chars.len() {
        let c = chars[i];
        if in_string {
            if escape {
                escape = false;
            } else if c == '\\' {
                escape = true;
            } else if c == '"' {
                in_string = false;
                out.push('"');
            }
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            break;
        }
        if c == '"' {
            in_string = true;
            out.push('"');
            i += 1;
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// Automatic checks apply to ordinary Rust without requiring annotations. They
/// are deliberately conservative: they identify paths that need a proof and
/// leave the exact semantic obligation to the MIR/Lean backend.
#[allow(clippy::too_many_arguments)]
fn automatic_checks(code: &str, raw_line: &str, path: &Path, line_no: usize, function: Option<&str>, state: &mut AbstractInterpreter, obligations: &mut Vec<VerificationObligation>, issues: &mut Vec<AnalysisIssue>, proven: &mut usize, proven_by_category: &mut BTreeMap<String, usize>) {
    if code.starts_with("#[") || code.starts_with("#![") || code.starts_with("use ") { return; }
    let mut ctx = CheckCtx { path, line_no, function, raw_line, state, obligations, issues, proven, proven_by_category };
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
    if code.contains("loop {") {
        ctx.record_unproven("loop_terminates", "loop requires an invariant and termination proof", "False");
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

struct CheckCtx<'a> {
    path: &'a Path,
    line_no: usize,
    function: Option<&'a str>,
    raw_line: &'a str,
    state: &'a mut AbstractInterpreter,
    obligations: &'a mut Vec<VerificationObligation>,
    issues: &'a mut Vec<AnalysisIssue>,
    proven: &'a mut usize,
    proven_by_category: &'a mut BTreeMap<String, usize>,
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

fn check_concurrency_and_borrows(code: &str, ctx: &mut CheckCtx<'_>) {
    for (method, kind) in [(".borrow(", BorrowKind::Shared), (".borrow_mut(", BorrowKind::Mutable)] {
        if let Some((cell, _)) = extract_method_arg(code, method) && !cell.is_empty() {
            if let Err(msg) = ctx.state.acquire_borrow(cell, kind) {
                ctx.record_unproven("refcell_borrow_conflict", msg, "False");
            } else {
                ctx.record_proven("refcell_borrow_safe");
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
            || code.contains("loop {"))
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

pub fn discover_contracts(path: &Path) -> Vec<VerificationObligation> { analyze(path).obligations }

#[cfg(test)]
mod tests {
    use super::analyze_source;
    use std::path::Path;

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
}

