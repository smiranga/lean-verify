//! Temporary tests for the boundaries the verifier reports as unchecked.
//!
//! For each unchecked boundary the enclosing function is located, a test that
//! calls it with edge-case inputs is generated, and the test is run in a
//! throwaway copy of the workspace. The user's sources are never modified.
//!
//! These tests are evidence, not proof: a passing test does not remove the
//! boundary from the unchecked list.
mod generate;
mod runner;

pub use generate::{Plan, PlannedTest, plan};
pub use runner::{Options, Outcome, run};
