//! End-to-end check of performance suggestions.
use lean_verify::core::VerificationReport;
use std::process::Command;

#[test]
fn suggestions_are_separate_from_findings_and_confirmed_only_by_lean() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    std::fs::write(dir.path().join("Cargo.toml"), "[package]\nname = \"hints\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n").unwrap();
    std::fs::write(
        dir.path().join("src/lib.rs"),
        "pub fn count(names: &[String], needle: &str) -> usize {\n    let mut n = 0;\n    for name in names {\n        if *name == needle.to_string() { n += 1; }\n        let key = format!(\"{name}!\");\n        n += key.len();\n    }\n    n\n}\n",
    )
    .unwrap();
    let run = |lean: &str| -> VerificationReport {
        let output = Command::new(env!("CARGO_BIN_EXE_cargo-lean-verify"))
            .args(["--json", "--deny-warnings", "--lean", lean, "--manifest-path"])
            .arg(dir.path().join("Cargo.toml"))
            .output()
            .unwrap();
        assert!(output.status.success(), "suggestions must not fail --deny-warnings: {}", String::from_utf8_lossy(&output.stderr));
        serde_json::from_slice(&output.stdout).unwrap()
    };

    let without = run("no-such-lean");
    assert!(without.issues.is_empty());
    assert_eq!(without.suggestions.len(), 2);
    assert!(without.suggestions.iter().all(|s| !s.confirmed));

    if lean_verify::lean::is_available("lean") {
        let with = run("lean");
        assert_eq!(with.suggestions.len(), 2, "a confirmed suggestion replaces its hint");
        let confirmed: Vec<&str> = with.suggestions.iter().filter(|s| s.confirmed).map(|s| s.source.as_str()).collect();
        assert_eq!(confirmed, ["needle.to_string()"]);
    }
}
