//! Performance suggestions confirmed by Lean.
//!
//! The analyzer's performance hints are text heuristics. This pass looks for the
//! subset with a checkable claim: an expression inside a loop that produces the
//! same value on every iteration, so it can be computed once before the loop.
//!
//! For each candidate a theorem is generated in which every variable the loop can
//! change is a function of the iteration number, and Lean decides whether one
//! value serves all iterations. The operations themselves are modelled as
//! deterministic functions of their inputs, so only calls known to behave that
//! way become candidates. Lean confirms the rewrite, not a measured speed-up.
use crate::lean;
use quote::ToTokens;
use std::collections::BTreeSet;
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{BinOp, Block, Expr, Lit, Macro, Pat, Stmt, Token, UnOp};

/// Methods that neither change their receiver nor depend on outside state.
const PURE_METHODS: &[&str] = &[
    "all", "any", "as_bytes", "as_ref", "as_slice", "as_str", "bytes", "chars", "clone", "cloned", "collect", "contains",
    "copied", "ends_with", "filter", "find", "is_empty", "iter", "len", "lines", "map", "parse", "position", "split",
    "split_whitespace", "starts_with", "to_ascii_lowercase", "to_ascii_uppercase", "to_lowercase", "to_owned",
    "to_string", "to_uppercase", "to_vec", "trim",
];
/// Iterator methods that advance the iterator they are called on.
const ADVANCING: &[&str] = &["all", "any", "find", "position"];
/// Methods that only borrow their receiver.
const BORROWING: &[&str] = &[
    "as_bytes", "as_ref", "as_slice", "as_str", "bytes", "chars", "clone", "contains", "ends_with", "is_empty", "is_match",
    "iter", "len", "lines", "split", "split_whitespace", "starts_with", "to_owned", "to_string", "to_vec", "trim",
];
const FORMATTING: &[&str] = &[
    "assert", "assert_eq", "assert_ne", "debug_assert", "debug_assert_eq", "debug_assert_ne", "eprint", "eprintln", "format",
    "panic", "print", "println",
];

/// An expression in a loop that may be computed once instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Candidate {
    pub category: &'static str,
    pub function: Option<String>,
    pub expression: String,
    /// First line of the enclosing statement, and the expression's own line.
    pub statement_line: usize,
    pub line: usize,
    /// Variables the expression reads that the loop leaves alone.
    fixed: Vec<String>,
    /// Variables the expression reads that may differ between iterations.
    varying: Vec<String>,
    /// Iteration count, when the loop range is literal.
    trips: Option<u64>,
}

impl Candidate {
    fn theorem(&self, name: &str) -> String {
        let fixed = (0..self.fixed.len()).map(|i| format!(" (x{i} : V)"));
        let varying = (0..self.varying.len()).map(|i| format!(" (y{i} : Nat → V)"));
        let binders: String = fixed.chain(varying).collect();
        let operands = (0..self.fixed.len())
            .map(|i| format!("x{i}"))
            .chain((0..self.varying.len()).map(|i| format!("y{i} i")))
            .collect::<Vec<_>>()
            .join(", ");
        let (cost, cost_proof) = match self.trips {
            Some(trips) => (format!("1 < {trips}"), "by decide"),
            None => ("(∀ n : Nat, 2 ≤ n → 1 < n)".to_owned(), "fun _ h => h"),
        };
        let binder = if self.varying.is_empty() { "_i" } else { "i" };
        format!(
            "-- {}\ntheorem {name} : ∀ (V : Type) (op : List V → V){binders},\n    (∃ r : V, ∀ {binder} : Nat, op [{operands}] = r) ∧ {cost} := by\n  intros; exact ⟨⟨_, fun _ => rfl⟩, {cost_proof}⟩\n#print axioms {name}\n",
            self.expression
        )
    }
}

/// Asks Lean about every candidate. Returns the indices of the accepted ones,
/// or `None` if Lean could not be run.
pub fn confirm(candidates: &[Candidate], lean_command: &str) -> Option<Vec<usize>> {
    if candidates.is_empty() {
        return Some(Vec::new());
    }
    let file: String = candidates.iter().enumerate().map(|(i, c)| c.theorem(&format!("hint{i}"))).collect();
    let output = lean::check_text(&file, lean_command).ok()?;
    // Rejected theorems are still declared, but with `sorryAx`. Only accept a
    // positive statement that the proof is complete.
    Some(
        (0..candidates.len())
            .filter(|i| output.lines().any(|l| l.trim() == format!("'hint{i}' does not depend on any axioms")))
            .collect(),
    )
}

/// Finds candidates in one source file, leaving out test code.
pub fn candidates(source: &str) -> Vec<Candidate> {
    let Ok(file) = syn::parse_file(source) else { return Vec::new() };
    let mut finder = LoopFinder { lines: source.lines().collect(), function: None, found: Vec::new() };
    finder.visit_file(&file);
    finder.found
}

struct LoopFinder<'s> {
    lines: Vec<&'s str>,
    function: Option<String>,
    found: Vec<Candidate>,
}

impl LoopFinder<'_> {
    fn inspect(&mut self, whole: &Expr, condition: Option<&Expr>, body: &Block, trips: Option<u64>) {
        let mut changes = Changes::default();
        changes.visit_expr(whole);
        let varying = changes.names;
        let mut found = Vec::new();
        let mut bindings = Vec::new();
        let mut walker = Walker::new(false, |expr: &Expr, place: Place| {
            if place.conditional {
                return;
            }
            let Some((category, owned)) = classify(expr) else { return };
            let mut reads = BTreeSet::new();
            if !pure(expr, &mut reads) {
                return;
            }
            let (varying, fixed) = reads.into_iter().partition(|name| varying.contains(name));
            let candidate = Candidate {
                category,
                function: self.function.clone(),
                expression: readable(expr),
                statement_line: place.statement_line,
                line: expr.span().start().line,
                fixed,
                varying,
                trips,
            };
            if !owned || place.borrowed {
                found.push(candidate);
            } else if let Some(name) = place.bound_to {
                bindings.push((name, candidate));
            }
        });
        if let Some(condition) = condition {
            walker.visit_expr(condition);
        }
        walker.visit_block(body);
        // An owned value bound with `let` can be shared if the loop only borrows it.
        for (name, candidate) in bindings {
            let mut moved = false;
            let mut uses = Walker::new(true, |expr: &Expr, place: Place| {
                moved |= !place.borrowed && matches!(expr, Expr::Path(p) if p.path.is_ident(&name));
            });
            uses.visit_block(body);
            let opaque = uses.opaque.contains(&name);
            if !moved && !opaque {
                found.push(candidate);
            }
        }
        found.retain(|c| !self.is_suppressed(c));
        for candidate in found {
            if !self.found.contains(&candidate) {
                self.found.push(candidate);
            }
        }
    }

    /// Honors `// @allow-performance` in the comments above the statement.
    fn is_suppressed(&self, candidate: &Candidate) -> bool {
        self.lines[..candidate.statement_line.saturating_sub(1).min(self.lines.len())]
            .iter()
            .rev()
            .map(|line| line.trim())
            .take_while(|line| line.starts_with("//"))
            .filter_map(|line| line.strip_prefix("// @allow-performance"))
            .any(|rest| {
                let rest = rest.trim().trim_start_matches(':').trim();
                rest.is_empty() || rest.split(',').any(|c| matches!(c.trim(), "all") || c.trim() == candidate.category)
            })
    }
}

impl<'ast> Visit<'ast> for LoopFinder<'_> {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if !is_test_only(&item.attrs) {
            visit::visit_item_mod(self, item);
        }
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        if !is_test_only(&item.attrs) {
            let outer = self.function.replace(item.sig.ident.to_string());
            visit::visit_item_fn(self, item);
            self.function = outer;
        }
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if !is_test_only(&item.attrs) {
            let outer = self.function.replace(item.sig.ident.to_string());
            visit::visit_impl_item_fn(self, item);
            self.function = outer;
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::ForLoop(l) => self.inspect(expr, None, &l.body, literal_trips(&l.expr)),
            Expr::While(l) => self.inspect(expr, Some(&l.cond), &l.body, None),
            Expr::Loop(l) => self.inspect(expr, None, &l.body, None),
            _ => {}
        }
        visit::visit_expr(self, expr);
    }
}

fn is_test_only(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().segments.last().is_some_and(|s| s.ident == "test")
            || (a.path().is_ident("cfg") && a.to_token_stream().to_string().replace(' ', "") == "#[cfg(test)]")
    })
}

fn literal_trips(range: &Expr) -> Option<u64> {
    let range = match range {
        Expr::Paren(p) => &*p.expr,
        other => other,
    };
    let Expr::Range(range) = range else { return None };
    let number = |e: &Expr| match e {
        Expr::Lit(l) => match &l.lit {
            Lit::Int(n) => n.base10_parse::<u64>().ok(),
            _ => None,
        },
        _ => None,
    };
    let start = number(range.start.as_deref()?)?;
    let end = number(range.end.as_deref()?)?;
    let inclusive = matches!(range.limits, syn::RangeLimits::Closed(_));
    Some(end.saturating_add(u64::from(inclusive)).saturating_sub(start))
}

/// The expression as written in the source, on one line.
fn readable(expr: &Expr) -> String {
    let text = expr.span().source_text().unwrap_or_else(|| expr.to_token_stream().to_string());
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The performance category of an expression, and whether its value is owned
/// (so it must not be moved out by each iteration).
fn classify(expr: &Expr) -> Option<(&'static str, bool)> {
    match expr {
        Expr::MethodCall(call) => {
            let name = call.method.to_string();
            let turbofish = call.turbofish.as_ref().map(|t| t.to_token_stream().to_string()).unwrap_or_default();
            match name.as_str() {
                "clone" | "to_owned" | "to_string" | "to_vec" => Some(("allocation_in_loop", true)),
                "collect" if !turbofish.is_empty() => Some(("allocation_in_loop", true)),
                "find" | "position" | "any" if is_fresh_iterator(&call.receiver) => Some(("repeated_linear_search", false)),
                "contains" if matches!(call.args.first(), Some(Expr::Reference(_))) => Some(("repeated_linear_search", false)),
                "parse" if !turbofish.is_empty() => Some(("repeated_parsing_in_loop", true)),
                _ => None,
            }
        }
        Expr::Macro(m) if m.mac.path.is_ident("format") => Some(("allocation_in_loop", true)),
        Expr::Call(call) if is_parser(&call.func) => Some(("repeated_parsing_in_loop", true)),
        _ => None,
    }
}

fn is_fresh_iterator(expr: &Expr) -> bool {
    matches!(expr, Expr::MethodCall(call) if ["iter", "chars", "bytes", "lines", "split", "split_whitespace"].iter().any(|m| call.method == m))
}

fn is_parser(func: &Expr) -> bool {
    let Expr::Path(path) = func else { return false };
    let mut last = path.path.segments.iter().rev().map(|s| s.ident.to_string());
    let (name, owner) = (last.next().unwrap_or_default(), last.next().unwrap_or_default());
    matches!((owner.as_str(), name.as_str()), ("Regex", "new") | ("serde_json", "from_str" | "from_slice"))
}

/// Whether an expression is a deterministic, side-effect-free function of the
/// variables it reads; those are added to `reads`.
fn pure(expr: &Expr, reads: &mut BTreeSet<String>) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::Path(p) => {
            if let Some(ident) = p.path.get_ident() {
                reads.insert(ident.to_string());
            }
            p.qself.is_none()
        }
        Expr::Field(f) => pure(&f.base, reads),
        Expr::Paren(p) => pure(&p.expr, reads),
        Expr::Reference(r) => r.mutability.is_none() && pure(&r.expr, reads),
        Expr::Unary(u) => !matches!(u.op, UnOp::Deref(_)) && pure(&u.expr, reads) || matches!(u.op, UnOp::Deref(_)) && matches!(&*u.expr, Expr::Path(_)) && pure(&u.expr, reads),
        Expr::Binary(b) => !is_assignment(&b.op) && pure(&b.left, reads) && pure(&b.right, reads),
        Expr::MethodCall(call) => {
            let name = call.method.to_string();
            PURE_METHODS.contains(&name.as_str())
                && (!ADVANCING.contains(&name.as_str()) || is_fresh_iterator(&call.receiver))
                && pure(&call.receiver, reads)
                && call.args.iter().all(|a| pure(a, reads))
        }
        Expr::Call(call) => is_parser(&call.func) && call.args.iter().all(|a| pure(a, reads)),
        Expr::Closure(closure) => {
            let mut inner = BTreeSet::new();
            if !pure(&closure.body, &mut inner) {
                return false;
            }
            let mut params = Changes::default();
            closure.inputs.iter().for_each(|p| params.visit_pat(p));
            reads.extend(inner.difference(&params.names).cloned());
            true
        }
        Expr::Macro(m) if m.mac.path.is_ident("format") => {
            let Some(args) = macro_args(&m.mac) else { return false };
            args.iter().enumerate().all(|(i, arg)| match arg {
                Expr::Lit(l) if i == 0 => {
                    if let Lit::Str(s) = &l.lit {
                        reads.extend(captured_names(&s.value()));
                    }
                    true
                }
                Expr::Assign(named) => pure(&named.right, reads),
                other => pure(other, reads),
            })
        }
        _ => false,
    }
}

/// Names used inline in a format string, as in `"{name:>width$}"`. May return
/// more than are really used, which only makes a hint harder to confirm.
fn captured_names(format: &str) -> Vec<String> {
    format
        .split('{')
        .skip(1)
        .flat_map(|part| part.split('}').next().unwrap_or("").split(|c: char| !c.is_alphanumeric() && c != '_'))
        .filter(|name| name.starts_with(|c: char| c.is_alphabetic() || c == '_'))
        .map(str::to_owned)
        .collect()
}

fn macro_args(mac: &Macro) -> Option<Punctuated<Expr, Token![,]>> {
    Punctuated::<Expr, Token![,]>::parse_terminated.parse2(mac.tokens.clone()).ok()
}

fn is_formatting(mac: &Macro) -> bool {
    mac.path.get_ident().is_some_and(|name| FORMATTING.iter().any(|f| name == f))
}

fn is_assignment(op: &BinOp) -> bool {
    op.to_token_stream().to_string().ends_with('=') && !matches!(op, BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Le(_) | BinOp::Ge(_))
}

/// The variable an expression reaches into: `a` for `a.b[0].c()`.
fn root(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        Expr::Field(e) => root(&e.base),
        Expr::Index(e) => root(&e.expr),
        Expr::MethodCall(e) => root(&e.receiver),
        Expr::Unary(e) => root(&e.expr),
        Expr::Paren(e) => root(&e.expr),
        Expr::Reference(e) => root(&e.expr),
        Expr::Try(e) => root(&e.expr),
        _ => None,
    }
}

fn token_names(tokens: &impl ToTokens) -> BTreeSet<String> {
    tokens
        .to_token_stream()
        .to_string()
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|word| !word.is_empty())
        .map(str::to_owned)
        .collect()
}

/// Collects every variable a loop binds or might modify. When in doubt a
/// variable counts as changed.
#[derive(Default)]
struct Changes {
    names: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for Changes {
    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        self.names.insert(pat.ident.to_string());
        visit::visit_pat_ident(self, pat);
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        match expr {
            Expr::Assign(e) => self.names.extend(root(&e.left)),
            Expr::Binary(e) if is_assignment(&e.op) => self.names.extend(root(&e.left)),
            Expr::Reference(e) if e.mutability.is_some() => self.names.extend(root(&e.expr)),
            Expr::MethodCall(e) => {
                let name = e.method.to_string();
                let known = PURE_METHODS.contains(&name.as_str()) || matches!(name.as_str(), "unwrap" | "expect");
                let advances = ADVANCING.contains(&name.as_str()) && !is_fresh_iterator(&e.receiver);
                if !known || advances {
                    self.names.extend(root(&e.receiver));
                }
                if !known {
                    self.names.extend(e.args.iter().filter(|a| !matches!(a, Expr::Reference(_))).filter_map(root));
                }
            }
            // A plain argument may be a `&mut` being passed along.
            Expr::Call(e) if !is_parser(&e.func) => self.names.extend(e.args.iter().filter(|a| !matches!(a, Expr::Reference(_))).filter_map(root)),
            _ => {}
        }
        visit::visit_expr(self, expr);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        match macro_args(mac).filter(|_| is_formatting(mac)) {
            Some(args) => {
                for arg in &args {
                    // `args` is local, so use a fresh visitor for its lifetime.
                    let mut inner = Changes::default();
                    match arg {
                        Expr::Assign(named) => inner.visit_expr(&named.right),
                        other => inner.visit_expr(other),
                    }
                    self.names.extend(inner.names);
                }
            }
            None => self.names.extend(token_names(&mac.tokens)),
        }
    }
}

#[derive(Clone, Default)]
struct Place {
    /// The value is only looked at, not moved.
    borrowed: bool,
    /// The expression might not run on every iteration.
    conditional: bool,
    /// Set for the direct initializer of `let name = ...;`.
    bound_to: Option<String>,
    statement_line: usize,
}

/// Reports every expression in a loop body together with how it is used.
struct Walker<F> {
    on_expr: F,
    into_nested_loops: bool,
    place: Place,
    /// Names inside macros that could not be looked into.
    opaque: BTreeSet<String>,
}

impl<F: FnMut(&Expr, Place)> Walker<F> {
    fn new(into_nested_loops: bool, on_expr: F) -> Self {
        Self { on_expr, into_nested_loops, place: Place::default(), opaque: BTreeSet::new() }
    }

    fn child(&mut self, expr: &Expr, borrowed: bool, conditional: bool) {
        let outer = self.place.clone();
        self.place.borrowed = borrowed;
        self.place.conditional |= conditional;
        self.visit_expr(expr);
        self.place = outer;
    }

    fn branch(&mut self, block: &Block) {
        let outer = self.place.clone();
        self.place.conditional = true;
        self.visit_block(block);
        self.place = outer;
    }
}

impl<'ast, F: FnMut(&Expr, Place)> Visit<'ast> for Walker<F> {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        let outer = std::mem::take(&mut self.place);
        self.place.conditional = outer.conditional;
        self.place.statement_line = stmt.span().start().line;
        if let Stmt::Local(local) = stmt {
            if let Some(init) = &local.init {
                let pat = match &local.pat {
                    Pat::Type(typed) => &*typed.pat,
                    other => other,
                };
                if let Pat::Ident(name) = pat
                    && name.mutability.is_none()
                {
                    self.place.bound_to = Some(name.ident.to_string());
                }
                self.visit_expr(&init.expr);
                self.place.bound_to = None;
                if let Some((_, diverge)) = &init.diverge {
                    self.child(diverge, false, true);
                }
            }
        } else {
            visit::visit_stmt(self, stmt);
        }
        self.place = outer;
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_expr(&mut self, expr: &'ast Expr) {
        let place = self.place.clone();
        (self.on_expr)(expr, place.clone());
        // `?`, `.unwrap()` and parentheses hand the value on unchanged.
        match expr {
            Expr::Paren(e) => return self.visit_expr(&e.expr),
            Expr::Try(e) => return self.visit_expr(&e.expr),
            Expr::MethodCall(e) if e.method == "unwrap" || e.method == "expect" => {
                self.visit_expr(&e.receiver);
                self.place.bound_to = None;
                e.args.iter().for_each(|a| self.child(a, false, false));
                self.place = place;
                return;
            }
            _ => {}
        }
        self.place.bound_to = None;
        match expr {
            Expr::Reference(e) => self.child(&e.expr, e.mutability.is_none(), false),
            Expr::Field(e) => self.child(&e.base, place.borrowed, false),
            Expr::MethodCall(e) => {
                self.child(&e.receiver, BORROWING.iter().any(|m| e.method == m), false);
                e.args.iter().for_each(|a| self.child(a, false, false));
            }
            Expr::Binary(e) => {
                let compares = matches!(e.op, BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_));
                let lazy = matches!(e.op, BinOp::And(_) | BinOp::Or(_));
                self.child(&e.left, compares, false);
                self.child(&e.right, compares, lazy);
            }
            Expr::If(e) => {
                self.child(&e.cond, false, false);
                self.branch(&e.then_branch);
                if let Some((_, other)) = &e.else_branch {
                    self.child(other, false, true);
                }
            }
            Expr::Match(e) => {
                self.child(&e.expr, false, false);
                for arm in &e.arms {
                    let outer = self.place.clone();
                    self.place = Place { conditional: true, ..Place::default() };
                    self.visit_arm(arm);
                    self.place = outer;
                }
            }
            Expr::Closure(e) => self.child(&e.body, false, true),
            Expr::ForLoop(e) => {
                self.child(&e.expr, false, false);
                if self.into_nested_loops {
                    self.branch(&e.body);
                }
            }
            Expr::While(e) if self.into_nested_loops => {
                self.child(&e.cond, false, true);
                self.branch(&e.body);
            }
            Expr::Loop(e) if self.into_nested_loops => self.branch(&e.body),
            Expr::While(_) | Expr::Loop(_) => {}
            _ => {
                self.place.borrowed = false;
                visit::visit_expr(self, expr);
            }
        }
        self.place = place;
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        match macro_args(mac).filter(|_| is_formatting(mac)) {
            Some(args) => {
                for arg in &args {
                    let value = match arg {
                        Expr::Assign(named) => &*named.right,
                        other => other,
                    };
                    let place = self.place.clone();
                    let mut inner = Walker {
                        on_expr: &mut self.on_expr as &mut dyn FnMut(&Expr, Place),
                        into_nested_loops: self.into_nested_loops,
                        place: Place { borrowed: true, bound_to: None, ..place },
                        opaque: BTreeSet::new(),
                    };
                    inner.visit_expr(value);
                    self.opaque.append(&mut inner.opaque);
                }
            }
            None => self.opaque.extend(token_names(&mac.tokens)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (expression, whether the encoder expects Lean to accept it)
    fn found(body: &str) -> Vec<(String, bool)> {
        candidates(&format!("fn f() {{\n{body}\n}}"))
            .into_iter()
            .map(|c| (c.expression.clone(), c.varying.is_empty() && c.trips.is_none_or(|n| n > 1)))
            .collect()
    }

    #[test]
    fn separates_fixed_from_varying_work() {
        assert_eq!(found("for x in xs { if x.name == needle.to_lowercase().to_string() { n += 1; } }"), [("needle.to_lowercase().to_string()".to_owned(), true)]);
        assert_eq!(found("for x in xs { let k = format!(\"{x}-{}\", needle); g(&k); }"), [("format!(\"{x}-{}\", needle)".to_owned(), false)]);
        assert_eq!(found("for x in xs { let re = Regex::new(pattern).unwrap(); if re.is_match(x) { n += 1; } }"), [("Regex::new(pattern)".to_owned(), true)]);
        assert_eq!(found("for x in xs { let i = names.iter().position(|n| n == target); g(i, x); }"), [("names.iter().position(|n| n == target)".to_owned(), true)]);
    }

    #[test]
    fn anything_the_loop_may_change_is_varying() {
        for change in ["buf.push(1);", "buf = other();", "g(&mut buf);", "g(buf);", "write!(buf, \"x\").unwrap();", "buf[0] = 1;", "println!(\"{:?}\", buf.pop());"] {
            assert_eq!(found(&format!("while go() {{ g(&buf.to_vec()); {change} }}")), [("buf.to_vec()".to_owned(), false)], "{change}");
        }
        assert_eq!(found("while go() { g(&self.key.clone()); self.advance(); }"), [("self.key.clone()".to_owned(), false)]);
    }

    #[test]
    fn skips_values_that_are_moved_conditional_or_impure() {
        for body in [
            "for x in xs { out.push(name.clone()); }",
            "for x in xs { let tx = tx.clone(); spawn(move || tx.send(x)); }",
            "for x in xs { let n = name.clone(); out.push(n); }",
            "for x in xs { let mut n = name.clone(); n.push('a'); }",
            "for x in xs { let n = name.clone(); out.extend(vec![n]); }",
            "for x in xs { if x > 1 { g(&name.clone()); } }",
            "for x in xs { g(&read(path).to_string()); }",
            "for x in xs { g(&cell.borrow().to_string()); }",
            "for x in xs { g(it.find(|a| a == b)); }",
        ] {
            assert_eq!(found(body), [], "{body}");
        }
    }

    #[test]
    fn respects_literal_ranges_nesting_suppression_and_tests() {
        assert_eq!(found("for _ in 0..1 { g(&a.to_vec()); }"), [("a.to_vec()".to_owned(), false)]);
        assert_eq!(found("for _ in 0..=1 { g(&a.to_vec()); }"), [("a.to_vec()".to_owned(), true)]);
        // Fixed for the inner loop even though the outer one changes it.
        assert_eq!(found("for a in rows { for b in cols { g(&a.to_vec()); } }"), [("a.to_vec()".to_owned(), true)]);
        assert_eq!(found("for x in xs {\n// @allow-performance: allocation_in_loop\ng(&a.to_vec()); }"), []);
        assert!(candidates("#[cfg(test)]\nmod t { fn f() { for x in xs { g(&a.to_vec()); } } }").is_empty());
    }

    #[test]
    fn lean_accepts_exactly_the_invariant_candidates() {
        if !lean::is_available("lean") {
            eprintln!("skipped: Lean is not installed");
            return;
        }
        let source = "fn f() {\nfor x in xs { g(&a.to_vec()); g(&x.to_vec()); }\nfor _ in 0..1 { g(&b.to_vec()); }\nfor _ in 0..9 { g(&c.to_vec()); g(&\"k\".to_string()); }\n}";
        let all = candidates(source);
        assert_eq!(all.len(), 5);
        let accepted: Vec<String> = confirm(&all, "lean").expect("Lean runs").into_iter().map(|i| all[i].expression.clone()).collect();
        assert_eq!(accepted, ["a.to_vec()", "c.to_vec()", "\"k\".to_string()"]);
    }
}
