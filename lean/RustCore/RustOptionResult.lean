import Mathlib

namespace LeanVerify

def optionSafe {α : Type} (value : Option α) : Prop := ∃ result, value = some result
def resultSafe {α ε : Type} (value : Result α ε) : Prop := ∃ result error, value = .ok result ∨ value = .error error

theorem some_is_safe {α : Type} (value : α) : optionSafe (some value) := by
  exact ⟨value, rfl⟩

theorem ok_is_safe {α ε : Type} (value : α) : ∃ result, Result.ok value = Result.ok result := by
  exact ⟨value, rfl⟩

end LeanVerify
