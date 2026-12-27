# lean-verify

[![Crates.io](https://img.shields.io/crates/v/cargo-lean-verify.svg)](https://crates.io/crates/cargo-lean-verify)
[![CI](https://github.com/smiranga/lean-verify/actions/workflows/ci.yml/badge.svg)](https://github.com/smiranga/lean-verify/actions/workflows/ci.yml)

`cargo-lean-verify` is a `cargo clippy`-style Cargo subcommand and Rust library (`lean_verify`) for verifying Rust contracts, safety invariants, and Lean 4 proof suites.

It runs a **3-tier hybrid pipeline** with zero C++ dependencies and without duplicating `cargo check` or `clippy`:

1. **Interval & Scope Abstract Interpretation (pure Rust, in-process):** Discharges guarded integer & float arithmetic (`2.0`, `1e-6`, `.max(pos)`), slice/array bounds (`for i in 0..arr.len()`, `.iter().enumerate()`, `!v.is_empty()`, `let n = v.len()`), bit-shifts (`<<`, `>>`), `.clamp()` propagation, narrowing `as` casts, unsigned subtraction underflow, `RefCell` borrow conflicts, `Mutex`/`RwLock` lock-order deadlocks (tracking sequential/dropped guards and detached `tokio::spawn`/closure scopes), and lock contention.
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
cargo lean-verify --json > report.json
cargo lean-verify --jsonl report.jsonl
```

Common flags:

- `--workspace` / `-p <package>` — verify all workspace members (auto-detected from `Cargo.toml` and omitted sub-crates on disk by default) or narrow to a specific package
- `--json` — print the full `VerificationReport` JSON to stdout (save via `cargo lean-verify --json > report.json`)
- `--jsonl <path>` — append the `VerificationReport` (claims, assumptions, boundaries, toolchain provenance) as a JSONL line to `<path>` (e.g. `cargo lean-verify --jsonl report.jsonl`)
- `--verbose` — include unconfirmed heuristic checks alongside confirmed/blocking findings
- `--include-tests` — include `tests/`, `examples/`, and `benches/` targets
- `--temp-tests` — generate and run temporary tests for the reported unchecked boundaries (see below)
- `--keep-temp-tests` — same, but leave the generated workspace on disk and print its path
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
- **Arithmetic & Casts:** integer/float division & modulo by zero, `<<`/`>>` shift bounds, narrowing `as` casts, unsigned subtraction underflow (`a - b`), `.clamp(min, max)` bounds.
- **Memory & Slices:** `arr[i]`, `&s[a..b]`, `.split_at` / `.split_at_mut`, `.copy_from_slice`, `.align_offset` power-of-two alignment, `.next_multiple_of`, `.chunks` / `.windows`.
- **Algorithms & Numerics:** `.select_nth_unstable(k)` Top-K bounds, `.sqrt()`, `.ln()`/`.log2()`/`.ilog2()`, `.acos()`/`.asin()` unit-interval domain bounds, `.recip()`.
- **Concurrency & Borrows:** `RefCell` borrow conflicts, `Mutex`/`RwLock` self-deadlocks and cross-function lock-order inversions (respecting sequential temporaries, `drop(...)`, and detached async/closure scopes), and lock contention inside loops or across `.await`/I/O/sleep.
- **Panics & Resources:** `.unwrap()` / `.expect()`, `panic!()` / `unreachable!()`, poisoned lock unwraps, unchecked I/O/process unwraps, dynamic `Vec::with_capacity` / `.reserve` OOM risks, and panics inside Rayon workers.
- **Security Guards (zero-annotation):** `shell_injection_risk` (`sh -c` / `cmd /C`), `weak_zeroize_risk` (plain `.fill(0)` on secrets), `secret_forget_risk` (`mem::forget` on secrets), `path_traversal_risk` (unvalidated path I/O), `dropped_ptr_reuse` (use after `ManuallyDrop::drop` / `drop_in_place` / `Box::from_raw`), `nonce_wrap_risk` (unbounded `nonce`/`counter`/`seq`/`iv` increments), and `unchecked_priv_drop` (ignored `setuid`/`setgid`/`chroot`/`prctl`).
- **Soundness Boundary:** `refcell_borrow_conflict`, `deadlock_risk`, and Lean `sorry`/`admit`/`axiom` holes fail the run as blocking errors; `unsafe`, `asm!`, `transmute`, and `extern` blocks emit warnings by default (or block with `--deny-unsafe`), once per line. Raw pointer types and `extern "C" fn`s with a Rust body are not reported, because using them dangerously requires an `unsafe` that is. `// @allow-unsafe` silences these general warnings, but not specific undefined-behaviour findings such as `get_unchecked`.

## Performance Suggestions

Performance advice is listed separately from verification findings and never fails a run, including with `-D`. Lean confirms a suggestion when an expression in a loop provably gives the same result on every iteration, so it can be computed once before the loop:

```text
Performance suggestions: 1 confirmed by Lean | 1 unconfirmed

  ✓ `needle.to_string()` gives the same result on every iteration of the loop; compute it once before the loop
      at src/lib.rs:4 (count) [allocation_in_loop]
```

The proof treats known standard-library operations as deterministic and relies on `lean-verify` spotting which variables the loop can change. It shows that the result stays the same, not how much time is saved, so benchmark hot code. Other suggestions are pattern matches; list them with `--verbose`. Silence one with `// @allow-performance` above the statement.

## Temporary Tests for Unchecked Boundaries

```bash
cargo lean-verify --temp-tests
```

For each unchecked boundary, the enclosing function is called with up to 64 edge-case inputs (empty and short slices, `0`, `MAX`, `NAN`, ...). The tests run in a temporary copy of the workspace that is deleted afterwards, so your sources are never modified. Debug assertions are on, which enables the standard library's own undefined-behaviour checks.

| Result | Meaning |
| --- | --- |
| crashed | The process aborted or segfaulted; the input is printed and the run fails. |
| panicked | A safe panic for some inputs; reported, does not fail the run. |
| inconclusive | Stopped after 10 seconds, ran out of memory, or `@requires` excluded every input. |
| passed | No input failed. This is evidence, not proof: the boundary stays unchecked. |
| skipped | No test could be made; the reason is printed. |

`// @requires` conditions written as Rust expressions filter the inputs, and an `unsafe fn` is only tested if it has one. Skipped: generic and `async` functions, raw-pointer arguments, types with neither `Default` nor a plain `new(...)`, and functions that appear to reach files, processes, the network, or FFI. That last check goes by name within the workspace, so side effects hidden inside external crates are not detected.

## GitHub Actions CI

```yaml
- run: cargo install cargo-lean-verify
- run: cargo lean-verify
```

## Lean Models

The `lean/` directory is organized into domain suites (zero `sorry`/`admit`/`axiom` holes), imported via `lean/Verification.lean`:

- **`lean/RustCore/` (`RustCore.lean`)** — arithmetic, collections, `Option`/`Result`, algebraic equivalence, semantics, state machines, and types.
- **`lean/RustHardware/` (`RustHardware.lean`)** — CPU/SIMD, cores, memory, RAM, resources, and parallel reduction.
- **`lean/RustMath/` (`RustMath.lean`)** — `TensorLinear.lean`, `AttentionLayers.lean`, `SoftmaxSampling.lean`, `TrainingOpt.lean`, and `LossDataLora.lean`.
- **`lean/RustAlgorithms/` (`RustAlgorithms.lean`)** — sorting/binary-search/graph algorithms, Monte Carlo, UCB, probability, Kalman filter, and GGUF.
- **`lean/RustFinance/` (`RustFinance.lean`)** — loan amortization, compounding monotonicity, and share dilution/buybacks.
- **`lean/RustGuard/` (`RustGuard.lean`)** — fenced secret zeroization, unconditional bounds-checked redzone canary preservation, poisoned-slot quarantine, capability-drop lattice, path-traversal sanitizer, bounded 64-bit nonces, intra-window anti-replay, and auth-trace invariants.

## Threat Model

- **Trusted Computing Base (TCB):** `rustc` + LLVM codegen, the Lean 4 kernel, OS/hardware, and external `extern "C"` FFI libraries.
- **Explicit assumptions & unchecked boundaries:** `// @requires`, `// @allow-unsafe`, and `// SAFETY:` annotations are recorded as assumptions in output summaries and `--jsonl`; `unsafe`, `asm!`, `transmute`, and `extern` blocks are tracked as unchecked boundaries.
- **Out-of-scope:** hardware side channels (Spectre, cache timing, cold-boot DRAM), physical tampering, and compiler/LLVM backend miscompilations.
