import Mathlib
namespace LeanVerify
def softmax (values : List ℝ) : List ℝ :=
  let denominator := (values.map Real.exp).sum
  values.map (fun value => Real.exp value / denominator)
def rmsNorm (values : List ℝ) (epsilon : ℝ) : List ℝ :=
  let meanSquare := (values.map (fun value => value * value)).sum / values.length
  values.map (fun value => value / Real.sqrt (meanSquare + epsilon))
def probabilities (values : List ℝ) : Prop := ∀ value ∈ values, 0 <= value
theorem softmax_nonnegative (values : List ℝ) : probabilities (softmax values) := by
  intro value hvalue
  simp [softmax, probabilities] at hvalue ⊢
end LeanVerify
