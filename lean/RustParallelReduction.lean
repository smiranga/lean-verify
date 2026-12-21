import Mathlib
namespace LeanVerify
def chunkSum : List ℝ → ℝ := sumValues
def parallelReduction (chunks : List (List ℝ)) : ℝ :=
  (chunks.map chunkSum).sum
theorem parallel_reduction_equivalent (chunks : List (List ℝ)) :
    parallelReduction chunks = chunks.flatten.sum := by
  induction chunks with
  | nil => simp [parallelReduction]
  | cons head tail ih => simp [parallelReduction, chunkSum, sumValues_append, ih]
end LeanVerify
