//! A small interval abstract interpreter used before Lean.
//!
//! The production MIR adapter can feed the same domain from MIR operands and
//! rvalues. The source fallback below keeps the optimization useful while the
//! rustc-driver integration is being completed.
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nullability { Some, None, Ok, Err }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval { pub min: i128, pub max: i128 }

impl Interval {
    fn add(self, rhs: Self) -> Option<Self> { Some(Self { min: self.min.checked_add(rhs.min)?, max: self.max.checked_add(rhs.max)? }) }
    fn sub(self, rhs: Self) -> Option<Self> { Some(Self { min: self.min.checked_sub(rhs.max)?, max: self.max.checked_sub(rhs.min)? }) }
    fn mul(self, rhs: Self) -> Option<Self> {
        let values = [self.min.checked_mul(rhs.min)?, self.min.checked_mul(rhs.max)?, self.max.checked_mul(rhs.min)?, self.max.checked_mul(rhs.max)?];
        Some(Self { min: *values.iter().min()?, max: *values.iter().max()? })
    }
    pub fn excludes_zero(self) -> bool { self.max < 0 || self.min > 0 }
    pub fn within(self, low: i128, high: i128) -> bool { self.min >= low && self.max <= high }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowKind { Shared, Mutable }

#[derive(Clone, Default)]
struct ScopeSnapshot {
    values: HashMap<String, Interval>,
    arrays: HashMap<String, usize>,
    assumptions: Vec<String>,
    nullability: HashMap<String, Nullability>,
    nonnegative: HashSet<String>,
    borrows: HashMap<String, BorrowKind>,
    held_locks: Vec<String>,
    in_loop: bool,
    if_guard: Option<String>,
    early_exit: bool,
}

#[derive(Default)]
pub struct AbstractInterpreter {
    values: HashMap<String, Interval>,
    arrays: HashMap<String, usize>,
    assumptions: Vec<String>,
    nullability: HashMap<String, Nullability>,
    nonnegative: HashSet<String>,
    borrows: HashMap<String, BorrowKind>,
    held_locks: Vec<String>,
    lock_edges: HashSet<(String, String)>,
    in_loop: bool,
    if_guard: Option<String>,
    early_exit: bool,
    scopes: Vec<ScopeSnapshot>,
}

impl AbstractInterpreter {
    pub fn reset(&mut self) {
        self.values.clear();
        self.arrays.clear();
        self.assumptions.clear();
        self.nullability.clear();
        self.nonnegative.clear();
        self.borrows.clear();
        self.held_locks.clear();
        self.in_loop = false;
        self.if_guard = None;
        self.early_exit = false;
        self.scopes.clear();
    }

    pub fn push_scope_ex(&mut self, enters_loop: bool, if_guard: Option<String>) {
        self.scopes.push(ScopeSnapshot {
            values: self.values.clone(),
            arrays: self.arrays.clone(),
            assumptions: self.assumptions.clone(),
            nullability: self.nullability.clone(),
            nonnegative: self.nonnegative.clone(),
            borrows: self.borrows.clone(),
            held_locks: self.held_locks.clone(),
            in_loop: self.in_loop,
            if_guard: self.if_guard.clone(),
            early_exit: self.early_exit,
        });
        if enters_loop {
            self.in_loop = true;
        }
        self.if_guard = if_guard;
        self.early_exit = false;
    }

    pub fn mark_early_exit(&mut self) {
        self.early_exit = true;
    }

    pub fn add_assumption(&mut self, assumption: impl Into<String>) {
        self.assumptions.push(assumption.into());
    }

    pub fn pop_scope(&mut self) {
        let exited_guard = if self.early_exit { self.if_guard.clone() } else { None };
        if let Some(snapshot) = self.scopes.pop() {
            self.values = snapshot.values;
            self.arrays = snapshot.arrays;
            self.assumptions = snapshot.assumptions;
            self.nullability = snapshot.nullability;
            self.nonnegative = snapshot.nonnegative;
            self.borrows = snapshot.borrows;
            self.held_locks = snapshot.held_locks;
            self.in_loop = snapshot.in_loop;
            self.if_guard = snapshot.if_guard;
            self.early_exit = snapshot.early_exit;
        }
        if let Some(guard) = exited_guard
            && let Some(negated) = negate_guard(&guard)
        {
            self.assumptions.push(negated);
        }
    }
    pub fn observe(&mut self, line: &str) -> bool {
        if let Some(condition) = line.trim().strip_prefix("if ").and_then(|value| value.split_once('{').map(|(condition, _)| condition.trim())) {
            self.assumptions.push(condition.to_owned());
            return true;
        }
        if let Some(condition) = line.trim().strip_prefix("if let Some(").and_then(|value| value.split_once(" = ").map(|(_, value)| value.trim().trim_end_matches('{').trim())) {
            self.assumptions.push(format!("{condition}.is_some()"));
            return true;
        }
        if let Some(condition) = line.trim().strip_prefix("if let Ok(").and_then(|value| value.split_once(" = ").map(|(_, value)| value.trim().trim_end_matches('{').trim())) {
            self.assumptions.push(format!("{condition}.is_ok()"));
            return true;
        }
        for prefix in ["assert!(", "debug_assert!("] {
            if let Some(condition) = line.trim().strip_prefix(prefix).and_then(|value| value.split_once(')').map(|(condition, _)| condition.trim())) {
                self.assumptions.push(condition.to_owned());
                return true;
            }
        }
        if let Some((name, _)) = line.trim().split_once(".push(") {
            let name = name.trim().trim_start_matches("self.");
            if !name.is_empty() { *self.arrays.entry(name.to_owned()).or_default() += 1; }
            return true;
        }
        let Some((lhs, rhs)) = line.trim().trim_end_matches(';').split_once('=') else { return false };
        let declaration = lhs.trim().trim_start_matches("let ");
        let name = declaration.split(':').next().unwrap_or("").trim();
        if name.is_empty() || name.contains(' ') { return false; }
        if declaration.contains(": usize") || declaration.contains(": u8") || declaration.contains(": u16") || declaration.contains(": u32") || declaration.contains(": u64") || declaration.contains(": u128") {
            self.nonnegative.insert(name.to_owned());
        }
        let rhs = rhs.trim();
        let state = if rhs.starts_with("Some(") { Some(Nullability::Some) }
            else if rhs == "None" { Some(Nullability::None) }
            else if rhs.starts_with("Ok(") { Some(Nullability::Ok) }
            else if rhs.starts_with("Err(") { Some(Nullability::Err) }
            else { self.nullability.get(rhs).copied() };
        if let Some(state) = state { self.nullability.insert(name.to_owned(), state); }
        if (rhs.starts_with('[') && rhs.ends_with(']')) || (rhs.starts_with("vec![") && rhs.ends_with(']')) {
            let body = if rhs.starts_with("vec![") { &rhs[5..rhs.len() - 1] } else { &rhs[1..rhs.len() - 1] };
            self.arrays.insert(name.to_owned(), if body.trim().is_empty() { 0 } else { body.split(',').count() });
            return true;
        }
        if let Some(value) = self.eval(rhs) {
            self.values.insert(name.to_owned(), value);
            return true;
        }
        if let Some((_, args)) = rhs.split_once(".clamp(")
            && let Some((lo_str, hi_str)) = args.trim_end_matches(')').split_once(',')
            && let (Some(lo), Some(hi)) = (self.eval(lo_str), self.eval(hi_str))
            && lo.min <= hi.max
        {
            self.values.insert(name.to_owned(), Interval { min: lo.min, max: hi.max });
            return true;
        }
        false
    }

    pub fn eval(&self, expression: &str) -> Option<Interval> {
        let expression = expression.trim().trim_end_matches(';').trim_matches(|c| c == '(' || c == ')');
        if let Ok(value) = expression.parse::<i128>() { return Some(Interval { min: value, max: value }); }
        if let Some(value) = self.values.get(expression) { return Some(*value); }
        for operator in ['+', '-', '*'] {
            if let Some((left, right)) = expression.split_once(operator) {
                let left = self.eval(left)?;
                let right = self.eval(right)?;
                return match operator { '+' => left.add(right), '-' => left.sub(right), '*' => left.mul(right), _ => None };
            }
        }
        None
    }

    pub fn proves_nonzero(&self, expression: &str) -> bool {
        self.eval(expression).is_some_and(Interval::excludes_zero)
            || self.assumptions.iter().any(|assumption| assumption.contains(&format!("{expression} != 0")) || assumption.contains(&format!("{expression} > 0")) || assumption.contains(&format!("{expression} < 0")))
    }

    pub fn proves_positive(&self, expression: &str) -> bool {
        self.eval(expression).is_some_and(|v| v.min > 0)
            || self.assumptions.iter().any(|assumption| assumption.contains(&format!("{expression} > 0")) || assumption.contains(&format!("{expression} >= 1")))
    }

    pub fn proves_nonnegative(&self, expression: &str) -> bool {
        self.nonnegative.contains(expression)
            || self.eval(expression).is_some_and(|v| v.min >= 0)
            || self.assumptions.iter().any(|assumption| assumption.contains(&format!("{expression} >= 0")) || assumption.contains(&format!("{expression} > 0")))
    }

    pub fn proves_le(&self, low: &str, high: &str) -> bool {
        if let (Some(l), Some(h)) = (self.eval(low), self.eval(high)) {
            return l.max <= h.min;
        }
        self.assumptions.iter().any(|a| a.contains(&format!("{low} <= {high}")) || a.contains(&format!("{low} < {high}")))
    }

    pub fn proves_shift_in_bounds(&self, shift: &str, bit_width: i128) -> bool {
        self.eval(shift).is_some_and(|v| v.within(0, bit_width - 1))
            || (self.proves_nonnegative(shift)
                && self.assumptions.iter().any(|a| a.contains(&format!("{shift} < {bit_width}"))))
    }

    pub fn proves_unit_interval(&self, expression: &str) -> bool {
        self.eval(expression).is_some_and(|v| v.within(-1, 1))
            || self.assumptions.iter().any(|a| {
                a.contains(&format!("{expression} >= -1")) && a.contains(&format!("{expression} <= 1"))
            })
    }

    pub fn proves_power_of_two(&self, expression: &str) -> bool {
        self.eval(expression).is_some_and(|v| v.min == v.max && v.min > 0 && (v.min & (v.min - 1)) == 0)
            || self.assumptions.iter().any(|a| a.contains(&format!("{expression}.is_power_of_two()")))
    }

    pub fn proves_equal(&self, lhs: &str, rhs: &str) -> bool {
        lhs == rhs
            || self.assumptions.iter().any(|a| {
                a.contains(&format!("{lhs} == {rhs}")) || a.contains(&format!("{rhs} == {lhs}"))
            })
            || matches!((self.arrays.get(lhs), self.arrays.get(rhs)), (Some(a), Some(b)) if a == b)
    }

    pub fn proves_index(&self, base: &str, index: &str) -> bool {
        let literal_bounds = self.arrays.get(base).is_some_and(|length| self.eval(index).is_some_and(|value| value.within(0, *length as i128 - 1)));
        let lower_bound = self.nonnegative.contains(index) || self.eval(index).is_some_and(|value| value.min >= 0)
            || self.assumptions.iter().any(|assumption| assumption.contains(&format!("{index} >= 0")));
        let upper_bound = self.assumptions.iter().any(|assumption| assumption.contains(&format!("{index} < {base}.len()")) || assumption.contains(&format!("{index} < {base}_length")));
        literal_bounds
            || (lower_bound && upper_bound)
    }

    pub fn assumptions(&self) -> &[String] { &self.assumptions }

    pub fn declare_nonnegative(&mut self, name: &str) { self.nonnegative.insert(name.to_owned()); }

    pub fn set_interval(&mut self, name: &str, min: i128, max: i128) {
        self.values.insert(name.to_owned(), Interval { min, max });
    }

    pub fn observe_for_range(&mut self, code: &str) {
        let Some(rest) = code.trim().strip_prefix("for ") else { return };
        let Some((var_part, iter_part)) = rest.split_once(" in ") else { return };
        let var = var_part.trim();
        if var.is_empty() || !var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return;
        }
        let iter = iter_part.split('{').next().unwrap_or("").trim();
        if let Some(bound) = iter.strip_prefix("0..") {
            if let Some(inclusive) = bound.strip_prefix('=') {
                let bound = inclusive.trim();
                self.nonnegative.insert(var.to_owned());
                self.assumptions.push(format!("{var} >= 0"));
                self.assumptions.push(format!("{var} <= {bound}"));
            } else {
                let bound = bound.trim();
                self.nonnegative.insert(var.to_owned());
                self.assumptions.push(format!("{var} >= 0"));
                self.assumptions.push(format!("{var} < {bound}"));
            }
        }
    }

    pub fn proves_unwrap(&self, receiver: &str) -> bool {
        matches!(self.nullability.get(receiver), Some(Nullability::Some | Nullability::Ok))
            || self.assumptions.iter().any(|assumption| assumption.contains(&format!("{receiver}.is_some()")) || assumption.contains(&format!("{receiver}.is_ok()")))
    }

    pub fn proves_narrowing_cast(&self, expr: &str, target_type: &str) -> bool {
        let Some((lo, hi)) = int_type_bounds(target_type) else { return true };
        if let Some(v) = self.eval(expr) {
            return v.within(lo, hi);
        }
        let lower_ok = (lo == 0 && self.proves_nonnegative(expr))
            || self.assumptions.iter().any(|a| a.contains(&format!("{expr} >= {lo}")));
        let upper_ok = self.assumptions.iter().any(|a| a.contains(&format!("{expr} <= {hi}")));
        lower_ok && upper_ok
    }

    pub fn is_unsigned(&self, name: &str) -> bool {
        self.nonnegative.contains(name)
    }

    pub fn in_loop(&self) -> bool {
        self.in_loop
    }

    pub fn has_held_locks(&self) -> bool {
        !self.held_locks.is_empty()
    }

    /// Records a `RefCell` borrow; returns `Err(message)` on conflict.
    pub fn acquire_borrow(&mut self, cell: &str, kind: BorrowKind) -> Result<(), &'static str> {
        match (self.borrows.get(cell).copied(), kind) {
            (Some(BorrowKind::Mutable), _) => Err("RefCell borrow conflicts with active mutable borrow"),
            (Some(BorrowKind::Shared), BorrowKind::Mutable) => Err("RefCell mutable borrow conflicts with active shared borrow"),
            _ => {
                self.borrows.insert(cell.to_owned(), kind);
                Ok(())
            }
        }
    }

    /// Records a lock acquisition; returns `Err(message)` on self-deadlock or
    /// inconsistent lock ordering across functions.
    pub fn acquire_lock(&mut self, lock: &str) -> Result<(), &'static str> {
        if self.held_locks.iter().any(|held| held == lock) {
            return Err("re-acquiring lock while already held causes self-deadlock");
        }
        for held in &self.held_locks {
            if self.lock_edges.contains(&(lock.to_owned(), held.clone())) {
                return Err("lock acquired in inconsistent order across functions; potential deadlock");
            }
            self.lock_edges.insert((held.clone(), lock.to_owned()));
        }
        self.held_locks.push(lock.to_owned());
        Ok(())
    }
}

fn negate_guard(cond: &str) -> Option<String> {
    let c = cond.trim();
    for (op, neg) in [("==", "!="), ("!=", "=="), ("<=", ">"), (">=", "<"), ("<", ">="), (">", "<=")] {
        if let Some((l, r)) = c.split_once(op) {
            return Some(format!("{} {neg} {}", l.trim(), r.trim()));
        }
    }
    if let Some(inner) = c.strip_prefix('!') {
        return Some(inner.trim().to_owned());
    }
    None
}

pub fn int_type_bounds(ty: &str) -> Option<(i128, i128)> {
    match ty {
        "u8" => Some((0, u8::MAX as i128)),
        "u16" => Some((0, u16::MAX as i128)),
        "u32" => Some((0, u32::MAX as i128)),
        "i8" => Some((i8::MIN as i128, i8::MAX as i128)),
        "i16" => Some((i16::MIN as i128, i16::MAX as i128)),
        "i32" => Some((i32::MIN as i128, i32::MAX as i128)),
        _ => None,
    }
}
