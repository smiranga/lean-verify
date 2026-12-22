import Mathlib

namespace LeanVerify

def aligned (offset alignment : Int) : Prop := alignment > 0 ∧ offset % alignment = 0

theorem aligned_zero (alignment : Int) (h : alignment > 0) : aligned 0 alignment := by
  exact ⟨h, by omega⟩

theorem aligned_add (offset alignment size : Int)
    (h : aligned offset alignment) (hs : size % alignment = 0) :
    aligned (offset + size) alignment := by
  rcases h with ⟨positive, remainder⟩
  exact ⟨positive, by omega⟩

end LeanVerify
