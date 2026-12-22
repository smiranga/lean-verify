use std::path::Path;

#[test]
fn proves_deep_rust_invariants_via_abstract_interp_and_smt() {
    let src = r#"
pub fn quantize_and_tile(n: usize, bits: usize, low: i32, high: i32) {
    if bits < 64 {
        let mask = 1usize << bits;
        let _ = mask;
    }
    if low <= high {
        let clamped = 42i32.clamp(low, high);
        let _ = clamped;
    }
    let aligned = n.next_multiple_of(8);
    let _ = aligned;
    let data = [1, 2, 3, 4];
    for c in data.chunks(2) {
        let _ = c;
    }
    let norm = 9.0f64;
    if norm >= 0 {
        let s = norm.sqrt();
        let _ = s;
    }
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("deep_sample.rs"), src);
    assert!(analysis.issues.iter().all(|issue| !issue.blocking), "unexpected blocking issues: {:?}", analysis.issues);
    assert!(analysis.abstractly_proven >= 4, "expected at least 4 abstractly proven deep invariants, got {}", analysis.abstractly_proven);
    assert_eq!(analysis.abstractly_proven_by_category.get("shift_bounds").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("clamp_bounds").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("simd_alignment").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("nonzero_chunk_size").copied(), Some(1));

    // Also verify contract normalization + grouping + SMT-LIB2 translation for deep contracts.
    let smt = lean_verify::lean::smt::to_smtlib2("(tile > 0) -> (tile != 0)").expect("SMT-LIB2 translation");
    assert!(smt.contains("(declare-const tile Int)"));
}

#[test]
fn audits_workspace_lean_suites_for_deep_proof_hygiene() {
    let lean_verify_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().and_then(Path::parent).expect("workspace root");
    let audit = lean_verify::lean::audit_lean_suites(lean_verify_root);
    assert!(audit.files > 0, "expected Lean files in lean_verify");
    assert!(audit.theorems > 0, "expected proved theorems in lean_verify");
    assert!(audit.holes.is_empty(), "found unproven Lean holes: {:?}", audit.holes);

    let extract_experts_root = Path::new(r"e:\CODING_PROJECTS\extract_experts");
    if extract_experts_root.is_dir() {
        let ee_audit = lean_verify::lean::audit_lean_suites(extract_experts_root);
        assert!(ee_audit.files > 0, "expected Lean files in extract_experts/verification/lean4");
        assert!(ee_audit.theorems > 0, "expected proved theorems in extract_experts");
    }
}

#[test]
fn proves_algorithms_numerics_and_memory_invariants() {
    let src = r#"
pub fn algorithms_numerics_memory(cos_theta: i32, dt: i32, k: usize, mid: usize, cap: usize) {
    if cos_theta >= -1 && cos_theta <= 1 {
        let angle = cos_theta.acos();
        let _ = angle;
    }
    if dt > 0 {
        let deriv = 100 / dt;
        let _ = deriv;
    }
    let logits = [1, 2, 3, 4];
    if k < logits.len() {
        let top = logits.select_nth_unstable(k);
        let _ = top;
    }
    let dst = [0, 0, 0, 0];
    dst.copy_from_slice(logits);
    if mid < dst.len() {
        let halves = dst.split_at_mut(mid);
        let _ = halves;
    }
    let offset = dst.align_offset(16);
    let _ = offset;
    if cap > 0 {
        let idx = 5usize.rem_euclid(cap);
        let _ = idx;
    }
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("domains.rs"), src);
    assert!(analysis.issues.is_empty(), "expected all guarded domain checks to discharge, got: {:?}", analysis.issues);
    assert_eq!(analysis.abstractly_proven_by_category.get("domain_safe").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("nonzero_denominator").copied(), Some(2));
    assert_eq!(analysis.abstractly_proven_by_category.get("topk_bounds").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("memory_copy_safe").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("slice_bounds_safe").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("memory_alignment").copied(), Some(1));
}

#[test]
fn proves_casts_clamp_propagation_ilog2_and_algebraic_equivalence() {
    let src = r#"
pub fn quantize_and_log(raw: i64, n: usize) {
    let q = raw.clamp(0, 255);
    let byte = q as u8;
    let _ = byte;
    if n > 0 {
        let bits = n.ilog2();
        let _ = bits;
    }
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("math_extra.rs"), src);
    assert!(analysis.issues.is_empty(), "expected all checks to discharge, got: {:?}", analysis.issues);
    assert_eq!(analysis.abstractly_proven_by_category.get("clamp_bounds").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("cast_bounds").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("domain_safe").copied(), Some(1));

    assert!(lean_verify::mir::ir::are_algebraically_equivalent("(a + 0) * 1", "a"));
    assert!(lean_verify::mir::ir::are_algebraically_equivalent("x + y", "y + x"));
    assert!(lean_verify::mir::ir::are_algebraically_equivalent("x - x", "0"));
    assert!(!lean_verify::mir::ir::are_algebraically_equivalent("x + 1", "x + 2"));
}

#[test]
fn detects_refcell_conflicts_deadlocks_and_unsigned_underflow() {
    let bad_src = r#"
pub fn buggy(a: usize, b: usize) {
    let _u = a - b;
    let _r = cell.borrow();
    let _w = cell.borrow_mut();
}
pub fn thread_one() {
    let _g1 = m1.lock();
    let _g2 = m2.lock();
}
pub fn thread_two() {
    let _g2 = m2.lock();
    let _g1 = m1.lock();
}
"#;
    let bad = lean_verify::mir::analyze_source(Path::new("concurrency.rs"), bad_src);
    assert!(bad.issues.iter().any(|i| i.message.contains("underflow")));
    assert!(bad.issues.iter().any(|i| i.message.contains("RefCell")));
    assert!(bad.issues.iter().any(|i| i.message.contains("deadlock")));

    let good_src = r#"
pub fn safe_fn(a: usize, b: usize) {
    if b <= a {
        let _u = a - b;
    }
    {
        let _r = cell.borrow();
    }
    let _w = cell.borrow_mut();
}
"#;
    let good = lean_verify::mir::analyze_source(Path::new("safe_concurrency.rs"), good_src);
    assert!(good.issues.is_empty(), "expected scoped borrows and guarded subtraction to pass, got: {:?}", good.issues);
    assert_eq!(good.abstractly_proven_by_category.get("unsigned_underflow_free").copied(), Some(1));
    assert_eq!(good.abstractly_proven_by_category.get("refcell_borrow_safe").copied(), Some(2));
}

#[test]
fn detects_lock_contention_in_loops_and_blocking_calls() {
    let contended_src = r#"
pub fn contended(items: &[i32]) {
    for _ in items {
        let _g = shared.lock();
    }
    let _held = other.lock();
    std::thread::sleep(dur);
}
"#;
    let contended = lean_verify::mir::analyze_source(Path::new("contention.rs"), contended_src);
    let contention_issues = contended.issues.iter().filter(|i| i.category == "lock_contention").count();
    assert_eq!(contention_issues, 2, "expected 2 lock_contention issues, got: {:?}", contended.issues);

    let clean_src = r#"
pub fn uncontended() {
    {
        let _g = shared.lock();
    }
    std::thread::sleep(dur);
}
"#;
    let clean = lean_verify::mir::analyze_source(Path::new("clean_locks.rs"), clean_src);
    assert!(clean.issues.is_empty(), "expected scoped lock drop before sleep to pass, got: {:?}", clean.issues);
}

#[test]
fn discharges_bounds_inside_for_range_loops() {
    let src = r#"
pub fn sum_slice(arr: &[i32]) -> i32 {
    let mut total = 0;
    for i in 0..arr.len() {
        total += arr[i];
    }
    total
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("for_loop.rs"), src);
    assert!(analysis.issues.is_empty(), "expected for 0..arr.len() indexing to discharge, got: {:?}", analysis.issues);
    assert_eq!(analysis.abstractly_proven_by_category.get("bounds_safe").copied(), Some(1));
}

#[test]
fn models_multiline_statements_and_interprocedural_summaries() {
    let src = r#"
pub fn clamp_byte(v: i64) -> i64 {
    v.clamp(
        0,
        255
    )
}
pub fn use_clamped(raw: i64) -> u8 {
    let b = clamp_byte(raw);
    b as u8
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("multiline_interproc.rs"), src);
    assert!(analysis.issues.is_empty(), "expected multi-line clamp + callee summary to discharge cast, got: {:?}", analysis.issues);
    assert_eq!(analysis.abstractly_proven_by_category.get("clamp_bounds").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("cast_bounds").copied(), Some(1));
}

#[test]
fn skips_fn_sigs_array_literals_io_read_cfg_test_and_annotated_unsafe() {
    let src = r#"
pub fn digest_file(input: &[u8], min_unsafe_refusal: f64, unsafe_refusal_rate: f64) -> [u8; 32] {
    let _ = min_unsafe_refusal + unsafe_refusal_rate;
    let mut buf = [0u8; 32];
    let _ = file.read(&mut buf);
    buf
}

pub fn probe_symbol() {
    // @allow-unsafe
    unsafe {
        let _ = 1;
    }
    unsafe {
        let _ = 2;
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn inside_cfg_test() {
        let x = [1, 2];
        let _ = x[99];
    }
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("clean_probe.rs"), src);
    assert_eq!(analysis.issues.len(), 1, "expected only unannotated unsafe warning, got: {:?}", analysis.issues);
    assert_eq!(analysis.issues[0].category, "unsupported_semantics");
    assert!(!analysis.issues[0].blocking, "unannotated unsafe should be non-blocking by default");
}

#[test]
fn discharges_guard_clauses_and_requires_contracts_and_blocks_deadlocks() {
    let guard_src = r#"
pub fn safe_div_without_annotations(denom: i32, arr: &[i32], idx: usize) -> i32 {
    if denom == 0 {
        return 0;
    }
    if idx >= arr.len() {
        return 0;
    }
    arr[idx] / denom
}
"#;
    let guard_res = lean_verify::mir::analyze_source(Path::new("guards.rs"), guard_src);
    assert!(guard_res.issues.is_empty(), "expected guard clauses to discharge division and indexing, got: {:?}", guard_res.issues);
    assert_eq!(guard_res.abstractly_proven_by_category.get("nonzero_denominator").copied(), Some(1));
    assert_eq!(guard_res.abstractly_proven_by_category.get("bounds_safe").copied(), Some(1));

    let contract_src = r#"
// @requires x > 0
// @ensures x != 0
pub fn with_requires(x: i32) -> i32 {
    100 / x
}
"#;
    let contract_res = lean_verify::mir::analyze_source(Path::new("contracts.rs"), contract_src);
    assert!(contract_res.issues.is_empty(), "expected @requires to discharge division, got: {:?}", contract_res.issues);
    assert_eq!(contract_res.obligations.len(), 1);
    assert!(contract_res.obligations[0].proposition.contains("(x > 0) -> (x != 0)"));

    let deadlock_src = r#"
pub fn bad_lock() {
    let _g1 = m.lock();
    let _g2 = m.lock();
}
"#;
    let deadlock_res = lean_verify::mir::analyze_source(Path::new("deadlock.rs"), deadlock_src);
    assert!(deadlock_res.issues.iter().any(|i| i.category == "deadlock_risk" && i.blocking));
}

#[test]
fn detects_explicit_panics_poisoned_locks_oom_io_and_rayon_panics() {
    let src = r#"
pub fn risky_ops(n: usize) {
    let _v = Vec::with_capacity(n);
    let _g = mutex.lock().unwrap();
    let _out = Command::new("ls").output().unwrap();
    items.par_iter().for_each(|x| { let _ = x.checked_add(1).unwrap(); });
    if n == 0 {
        panic!("boom");
    }
}
"#;
    let res = lean_verify::mir::analyze_source(Path::new("resources.rs"), src);
    assert!(res.issues.iter().any(|i| i.category == "unchecked_oom_risk"));
    assert!(res.issues.iter().any(|i| i.category == "poisoned_lock_unwrap"));
    assert!(res.issues.iter().any(|i| i.category == "resource_panic_risk"));
    assert!(res.issues.iter().any(|i| i.category == "rayon_panic_risk"));
    assert!(res.issues.iter().any(|i| i.category == "explicit_panic_path"));
}

#[test]
fn end_to_end_cli_passes_clean_crate_and_fails_blocking_bug() {
    let dir = tempfile::tempdir().expect("tempdir");
    let manifest = dir.path().join("Cargo.toml");
    let src_dir = dir.path().join("src");
    std::fs::create_dir_all(&src_dir).expect("mkdir src");
    std::fs::write(
        &manifest,
        "[package]\nname = \"e2e_sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .expect("write Cargo.toml");

    std::fs::write(
        src_dir.join("lib.rs"),
        "pub fn safe_div(x: i32, d: i32) -> i32 {\n    if d == 0 { return 0; }\n    x / d\n}\n",
    )
    .expect("write clean lib.rs");

    let workspace_manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .join("Cargo.toml");

    let pass = std::process::Command::new("cargo")
        .args(["run", "--quiet", "--manifest-path"])
        .arg(&workspace_manifest)
        .args(["--bin", "cargo-lean-verify", "--", "--manifest-path"])
        .arg(&manifest)
        .arg("--json")
        .output()
        .expect("run cargo-lean-verify on clean crate");
    assert!(
        pass.status.success(),
        "expected clean crate to pass, stderr: {}",
        String::from_utf8_lossy(&pass.stderr)
    );
    let stdout = String::from_utf8_lossy(&pass.stdout);
    assert!(stdout.contains("\"abstractly_proven\": 1"), "expected 1 abstractly proven, got: {stdout}");

    std::fs::write(
        src_dir.join("lib.rs"),
        "pub fn bad_borrow() {\n    let c = std::cell::RefCell::new(1);\n    let _a = c.borrow();\n    let _b = c.borrow_mut();\n}\n",
    )
    .expect("write buggy lib.rs");

    let fail = std::process::Command::new("cargo")
        .args(["run", "--quiet", "--manifest-path"])
        .arg(&workspace_manifest)
        .args(["--bin", "cargo-lean-verify", "--", "--manifest-path"])
        .arg(&manifest)
        .output()
        .expect("run cargo-lean-verify on buggy crate");
    assert!(!fail.status.success(), "expected RefCell borrow conflict to fail CLI run");
    let stderr = String::from_utf8_lossy(&fail.stderr);
    assert!(stderr.contains("refcell_borrow_conflict"), "expected refcell_borrow_conflict diagnostic, got: {stderr}");
}

#[test]
fn proves_kalman_filter_and_embedding_rust_invariants() {
    let src = r#"
pub fn kalman_and_embed(p_pred: i32, r_meas: i32, cos_sim: i32, seq_len: usize, idx: usize) -> i32 {
    let s = p_pred + r_meas;
    if s == 0 {
        return 0;
    }
    let gain = p_pred / s;
    let mut angle = 0;
    if cos_sim >= -1 && cos_sim <= 1 {
        angle = cos_sim.acos();
    }
    let emb = [1, 2, 3, 4];
    if idx < emb.len() && seq_len > 0 {
        let pooled = emb[idx] / seq_len;
        return gain + angle + pooled;
    }
    gain + angle
}
"#;
    let analysis = lean_verify::mir::analyze_source(Path::new("kalman_embed.rs"), src);
    assert!(analysis.issues.is_empty(), "expected guarded Kalman & embedding code to discharge, got: {:?}", analysis.issues);
    assert_eq!(analysis.abstractly_proven_by_category.get("nonzero_denominator").copied(), Some(2));
    assert_eq!(analysis.abstractly_proven_by_category.get("domain_safe").copied(), Some(1));
    assert_eq!(analysis.abstractly_proven_by_category.get("bounds_safe").copied(), Some(1));
}
