//! End-to-end check of `--temp-tests` on a small workspace.
use lean_verify::core::{TempTestStatus, VerificationReport};
use std::path::Path;
use std::process::{Command, Output};

const LIB: &str = r#"#![no_std]
#![allow(dead_code)]
extern crate alloc;
use alloc::vec::Vec;

pub fn unsound(v: &[u8], i: usize) -> u8 {
    unsafe { *v.get_unchecked(i) }
}

pub fn sound(v: &[u8], i: usize) -> u8 {
    if i < v.len() { unsafe { *v.get_unchecked(i) } } else { helper::zero() }
}

// @requires i < v.len()
pub unsafe fn contracted(v: &[u8], i: usize) -> u8 {
    unsafe { *v.get_unchecked(i) }
}

pub fn panics(v: &[u8]) -> u8 {
    assert!(!v.is_empty(), "needs data");
    unsafe { *v.get_unchecked(0) }
}

pub fn hangs(n: bool) -> u8 {
    while n { core::hint::spin_loop(); }
    unsafe { *[1u8].get_unchecked(0) }
}

pub struct Opaque(u8);

pub fn not_default(o: Option<core::num::NonZeroU8>) -> u8 {
    unsafe { *[1u8].get_unchecked(0) + o.map_or(0, |n| n.get()) }
}

mod inner {
    use super::Vec;
    pub struct Buf { data: Vec<u8> }
    impl Buf {
        pub fn new(n: usize) -> Self { Buf { data: alloc::vec![7; n] } }
        fn first(&mut self) -> &mut u8 {
            unsafe { self.data.get_unchecked_mut(0) }
        }
    }
}

unsafe extern "C" { fn getpid() -> i32; }
pub fn ffi() -> i32 {
    unsafe { getpid() }
}

unsafe impl Sync for Opaque {}
"#;

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn verify(manifest: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cargo-lean-verify"))
        .arg("lean-verify")
        .arg("--manifest-path")
        .arg(manifest)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn runs_temporary_tests_without_touching_the_sources() {
    let dir = tempfile::tempdir().unwrap();
    let app = dir.path().join("app");
    write(&app.join("Cargo.toml"), "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\nhelper = { path = \"../helper\" }\n[workspace]\n");
    write(&app.join("src/lib.rs"), LIB);
    write(&dir.path().join("helper/Cargo.toml"), "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write(&dir.path().join("helper/src/lib.rs"), "pub fn zero() -> u8 { 0 }\n");
    let manifest = app.join("Cargo.toml");

    let output = verify(&manifest, &["--json", "--temp-tests"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "a crash must fail the run: {stderr}");
    assert!(stderr.contains("1 temporary test(s) crashed"), "{stderr}");
    let report: VerificationReport = serde_json::from_slice(&output.stdout).expect("stdout is only JSON");
    let find = |name: &str| {
        report.temp_tests.iter().find(|t| t.function.as_deref() == Some(name)).unwrap_or_else(|| panic!("no result for {name}: {:#?}", report.temp_tests))
    };
    assert_eq!(find("unsound").status, TempTestStatus::Crashed, "{:?}", find("unsound"));
    assert!(find("unsound").detail.contains("unsafe precondition"), "{:?}", find("unsound"));
    assert!(find("unsound").input.is_some());
    assert_eq!(find("sound").status, TempTestStatus::Passed, "{:?}", find("sound"));
    assert_eq!(find("contracted").status, TempTestStatus::Passed, "{:?}", find("contracted"));
    assert!(find("contracted").detail.contains("excluded"));
    assert_eq!(find("panics").status, TempTestStatus::Panicked, "{:?}", find("panics"));
    assert!(find("panics").detail.contains("needs data"));
    assert_eq!(find("hangs").status, TempTestStatus::Inconclusive, "{:?}", find("hangs"));
    assert_eq!(find("Buf::first").status, TempTestStatus::Passed, "{:?}", find("Buf::first"));
    // Does not compile, and must not take the other tests down with it.
    assert_eq!(find("not_default").status, TempTestStatus::Skipped);
    assert!(find("not_default").detail.contains("do not compile"), "{:?}", find("not_default"));
    assert!(find("ffi").detail.contains("extern getpid"));

    // Every reported boundary is accounted for.
    for boundary in &report.unchecked_boundaries {
        let label = boundary.split("]:").next().unwrap().to_owned() + "]";
        assert!(report.temp_tests.iter().any(|t| t.boundaries.contains(&label)), "unaccounted: {label}");
    }
    assert_eq!(std::fs::read_to_string(app.join("src/lib.rs")).unwrap(), LIB);
}

#[test]
fn flag_is_recognized_after_forwarded_cargo_arguments_and_can_keep_files() {
    let dir = tempfile::tempdir().unwrap();
    write(&dir.path().join("Cargo.toml"), "[package]\nname = \"kept\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n");
    write(&dir.path().join("src/main.rs"), "fn first(v: [u8; 2]) -> u8 {\n    unsafe { *v.get_unchecked(0) }\n}\nfn main() { first([1, 2]); }\n");
    let output = verify(&dir.path().join("Cargo.toml"), &["--workspace", "--keep-temp-tests"]);
    let (stdout, stderr) = (String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success(), "{stdout}{stderr}");
    assert!(stdout.contains("passed first (3 inputs)"), "{stdout}");
    let kept = stderr.lines().find_map(|l| l.strip_prefix("lean-verify: temporary tests kept in ")).expect("path is printed");
    assert!(std::fs::read_to_string(Path::new(kept).join("src/main.rs")).unwrap().contains("__lv_probe"));
    std::fs::remove_dir_all(kept).unwrap();
}
