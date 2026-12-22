# lean-verify

[![Crates.io](https://img.shields.io/crates/v/cargo-lean-verify.svg)](https://crates.io/crates/cargo-lean-verify)
[![CI](https://github.com/smiranga/lean-verify/actions/workflows/ci.yml/badge.svg)](https://github.com/smiranga/lean-verify/actions/workflows/ci.yml)

`cargo-lean-verify` is a `cargo clippy`-style Cargo subcommand and Rust library (`lean_verify`) for verifying Rust contracts, safety invariants, and Lean 4 proof suites.

It runs a **3-tier hybrid pipeline** with zero C++ dependencies and without duplicating `cargo check` or `clippy`:

1. **Interval & Scope Abstract Interpretation (pure Rust, in-process):** Discharges guarded arithmetic, array/slice bounds (`for i in 0..arr.len()`), bit-shifts (`<<`, `>>`), `.clamp()` propagation, narrowing `as` casts, unsigned subtraction underflow, `RefCell` borrow conflicts, `Mutex`/`RwLock` lock-order deadlocks, and lock contention (locks in loops or held across `.await`/I/O/sleep).
2. **SMT-LIB2 Solver (pure-Rust stdio client, optional):** If `z3` or `cvc5` is on `PATH`, translates remaining linear integer/boolean obligations to SMT-LIB2 (`QF_LIA`) and checks `unsat`.
3. **Lean 4 Proof Engine & Suite Auditor:** Audits `lean/`, `lean_workspace/`, and `verification/lean4/` for theorem counts and unproven holes (`sorry`, `admit`, `axiom`), and checks remaining `@verify` / `@requires` / `@ensures` / `@invariant` / `@verify-fn` obligations in Lean 4.

## Installation

Install from [crates.io](https://crates.io/crates/cargo-lean-verify):

```bash
cargo install cargo-lean-verify
```

Or build from source:

```bash
cargo install --path crates/cargo-lean-verify
```

## Usage

Run in any Cargo workspace just like `cargo clippy`:

```bash
cargo lean-verify
cargo lean-verify --workspace --verbose
```

Common flags:

- `--workspace` / `-p <package>` — verify all workspace members (auto-detected from `Cargo.toml` by default) or narrow to a specific package
- `--json` — emit the full `VerificationReport` as JSON for CI or AI agents
- `--verbose` — include unconfirmed heuristic checks alongside confirmed/blocking findings
- `--include-tests` — include `tests/`, `examples/`, and `benches/` targets
- `--emit-mir` — opt-in `cargo rustc -- --emit=mir` artifact emission
- `--lean <path>` — custom path to the `lean` executable (auto-detects `~/.elan/bin/lean`, Linux `/usr/bin` / `/usr/local/bin`, and macOS Homebrew)
- `--manifest-path <path>` — target a specific workspace `Cargo.toml`
- `-D` / `--deny-warnings` — treat all warnings as errors (like `clippy -D warnings`)

## Contracts & Supported Checks

Developer contracts use comments:

```rust
// @requires x > 0
// @ensures result >= 0
// @verify 0 <= 1 + 2
```

Supported annotations: `@verify`, `@requires`, `@ensures`, `@invariant`, and `@verify-fn <name>`.

Automatic checks cover:
- **Arithmetic & Casts:** division/modulo by zero, `<<`/`>>` shift bounds, narrowing `as` casts, unsigned subtraction underflow (`a - b`), `.clamp(min, max)` bounds.
- **Memory & Slices:** `arr[i]`, `&s[a..b]`, `.split_at` / `.split_at_mut`, `.copy_from_slice`, `.align_offset` power-of-two alignment, `.next_multiple_of`, `.chunks` / `.windows`.
- **Algorithms & Numerics:** `.select_nth_unstable(k)` Top-K bounds, `.sqrt()`, `.ln()`/`.log2()`/`.ilog2()`, `.acos()`/`.asin()` unit-interval domain bounds, `.recip()`.
- **Concurrency & Borrows:** `RefCell` borrow conflicts, `Mutex`/`RwLock` self-deadlocks and cross-function lock-order inversions, and lock contention inside loops or across `.await`/I/O/sleep.
- **Soundness Boundary:** `unsafe`, `asm!`, `transmute`, `extern "C"`, raw pointers (`*mut`, `*const`), and Lean `sorry`/`admit`/`axiom` holes are reported as blocking errors.

## GitHub Actions CI

```yaml
- run: cargo install cargo-lean-verify
- run: cargo lean-verify
```

## Lean Models

The `lean/` directory includes Lean 4 models for CPU/SIMD (`RustCpu.lean`), memory regions (`RustRam.lean`), parallel work partitions (`RustCores.lean`), KV-cache invariants (`RustKvCache.lean`), and numerical/algorithmic kernels (`RustTopK.lean`, `RustSoftmax.lean`, `RustQuantization.lean`, `RustReshape.lean`, `RustMatmul.lean`, `RustGguf.lean`, `RustParallelReduction.lean`).
