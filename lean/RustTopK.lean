import Mathlib
namespace LeanVerify
def topKValid (scores : List ℝ) (indices : List Nat) (k : Nat) : Prop :=
  indices.length = k ∧ (∀ index ∈ indices, index < scores.length)
theorem topK_length {scores : List ℝ} {indices : List Nat} {k : Nat}
    (h : topKValid scores indices k) : indices.length = k := h.1
end LeanVerify
