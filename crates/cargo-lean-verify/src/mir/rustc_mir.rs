use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirAssertSite {
    pub function: String,
    pub kind: String,
    pub message: String,
}

#[derive(Debug, Clone, Default)]
pub struct RustcMirSummary {
    pub functions: usize,
    pub float_locals: usize,
    pub int_locals: usize,
    pub assert_sites: Vec<MirAssertSite>,
    pub asserts_by_kind: BTreeMap<String, usize>,
}

/// Parses `rustc --emit=mir` textual output for inferred local types and
/// compiler-emitted panic `assert(...)` terminators (division by zero,
/// bounds checks, shift overflow, and arithmetic overflow).
pub fn parse_rustc_mir(mir_source: &str) -> RustcMirSummary {
    let mut summary = RustcMirSummary::default();
    let mut current_fn = String::from("unknown");
    for line in mir_source.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("fn ")
            && let Some(name) = rest.split(['(', ' ']).next()
            && !name.is_empty()
        {
            current_fn = name.to_owned();
            summary.functions += 1;
            if let Some(params) = rest.split_once('(').and_then(|(_, t)| t.split_once(')')).map(|(p, _)| p) {
                for param in params.split(',') {
                    classify_local_type(param, &mut summary);
                }
            }
            continue;
        }
        if trimmed.starts_with("let ") && trimmed.contains(':') {
            classify_local_type(trimmed, &mut summary);
            continue;
        }
        if trimmed.starts_with("assert(")
            && let Some((kind, msg)) = classify_mir_assert(trimmed)
        {
            *summary.asserts_by_kind.entry(kind.to_owned()).or_default() += 1;
            summary.assert_sites.push(MirAssertSite {
                function: current_fn.clone(),
                kind: kind.to_owned(),
                message: msg.to_owned(),
            });
        }
    }
    summary
}

fn classify_local_type(decl: &str, summary: &mut RustcMirSummary) {
    if decl.contains(": f32") || decl.contains(": f64") {
        summary.float_locals += 1;
    } else if decl.contains(": i8")
        || decl.contains(": i16")
        || decl.contains(": i32")
        || decl.contains(": i64")
        || decl.contains(": i128")
        || decl.contains(": isize")
        || decl.contains(": u8")
        || decl.contains(": u16")
        || decl.contains(": u32")
        || decl.contains(": u64")
        || decl.contains(": u128")
        || decl.contains(": usize")
    {
        summary.int_locals += 1;
    }
}

fn classify_mir_assert(line: &str) -> Option<(&'static str, &'static str)> {
    if line.contains("divide by zero") || line.contains("divisor of zero") {
        Some(("nonzero_denominator", "rustc MIR division/remainder by zero guard"))
    } else if line.contains("index out of bounds") {
        Some(("bounds_safe", "rustc MIR slice/array bounds guard"))
    } else if line.contains("shift left with overflow") || line.contains("shift right with overflow") {
        Some(("shift_bounds", "rustc MIR bit-shift overflow guard"))
    } else if line.contains("add with overflow")
        || line.contains("subtract with overflow")
        || line.contains("multiply with overflow")
    {
        Some(("arithmetic_overflow", "rustc MIR integer arithmetic overflow guard"))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::parse_rustc_mir;

    #[test]
    fn extracts_types_and_assert_sites_from_rustc_mir() {
        let mir = r#"
fn scale(_1: i32, _2: f64) -> i32 {
    let mut _0: i32;
    let _3: usize;
    bb0: {
        assert(!const false, "attempt to divide by zero") -> [success: bb1, unwind: bb2];
        assert(lt(move _3, const 4_usize), "index out of bounds: the length is 4 but the index is {}", copy _3) -> [success: bb1, unwind: bb2];
    }
}
"#;
        let summary = parse_rustc_mir(mir);
        assert_eq!(summary.functions, 1);
        assert_eq!(summary.int_locals, 3);
        assert_eq!(summary.float_locals, 1);
        assert_eq!(summary.assert_sites.len(), 2);
        assert_eq!(summary.asserts_by_kind.get("nonzero_denominator").copied(), Some(1));
        assert_eq!(summary.asserts_by_kind.get("bounds_safe").copied(), Some(1));
    }
}
