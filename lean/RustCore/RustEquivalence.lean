import Mathlib

namespace LeanVerify

def equivalent {α β : Type} (left right : α → β) : Prop := ∀ input, left input = right input

theorem equivalent_refl {α β : Type} (function : α → β) : equivalent function function := by
  intro input
  rfl

theorem equivalent_trans {α β : Type} (left middle right : α → β)
    (hleft : equivalent left middle) (hright : equivalent middle right) :
    equivalent left right := by
  intro input
  exact (hleft input).trans (hright input)

end LeanVerify
