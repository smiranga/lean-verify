import Mathlib

namespace LeanVerify

def inBounds (index length : Int) : Prop := 0 <= index ∧ index < length

theorem literal_index_in_bounds (index length : Int)
    (hindex : 0 <= index) (hlength : index < length) : inBounds index length := by
  exact ⟨hindex, hlength⟩

theorem list_get_safe {α : Type} (xs : List α) (index : Nat)
    (h : index < xs.length) : ∃ value, xs[index]? = some value := by
  exact List.get?_eq_some h

end LeanVerify
