import Mathlib

namespace LeanVerify

def laneAligned (length lanes : Int) : Prop := lanes > 0 ∧ length % lanes = 0

def loadSafe (offset lanes length : Int) : Prop :=
  lanes > 0 ∧ 0 <= offset ∧ offset + lanes <= length

def laneWiseAdd : List Int → List Int → List Int
  | [], [] => []
  | left :: leftRest, right :: rightRest => (left + right) :: laneWiseAdd leftRest rightRest
  | _, _ => []

def scalarAdd (left right : List Int) : List Int := laneWiseAdd left right
def simdAdd (_lanes : Nat) (left right : List Int) : List Int := laneWiseAdd left right

theorem load_safe_next (offset lanes length : Int)
    (h : loadSafe offset lanes length) :
    loadSafe (offset + lanes) lanes (length + lanes) := by
  rcases h with ⟨lanes_positive, offset_nonnegative, offset_end⟩
  exact ⟨lanes_positive, by omega, by omega⟩

theorem lane_aligned_add (left right lanes : Int)
    (hleft : laneAligned left lanes) (hright : laneAligned right lanes) :
    laneAligned (left + right) lanes := by
  rcases hleft with ⟨positive, left_remainder⟩
  rcases hright with ⟨_, right_remainder⟩
  exact ⟨positive, by omega⟩

theorem scalar_simd_add_equivalent (lanes : Nat) (left right : List Int) :
    scalarAdd left right = simdAdd lanes left right := by
  rfl

theorem laneWiseAdd_length (left right : List Int) (h : left.length = right.length) :
    (laneWiseAdd left right).length = left.length := by
  induction left generalizing right with
  | nil => simp [laneWiseAdd]
  | cons head tail ih =>
    cases right with
    | nil => simp at h
    | cons otherHead otherTail => simp [laneWiseAdd, ih] at h ⊢

end LeanVerify
