import Mathlib
namespace LeanVerify
def matmulEntry (row column : List ℝ) : ℝ := dotProduct row column
def matmulCompatible (left right : List (List ℝ)) : Prop :=
  left.isEmpty ∨ right.isEmpty ∨ (∀ row ∈ left, row.length = right.length)
theorem matmul_entry_linear (factor : ℝ) (row column : List ℝ) :
    matmulEntry (scaleTensor factor row) column = factor * matmulEntry row column := by
  simp [matmulEntry, dotProduct_scale_left]
end LeanVerify
