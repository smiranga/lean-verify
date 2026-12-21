import Mathlib

namespace LeanVerify

structure Transition (State Event : Type) where
  source : State
  event : Event
  target : State

def preserves {State : Type} (invariant : State → Prop)
    (step : State → State) : Prop := ∀ state, invariant state → invariant (step state)

theorem invariant_after_steps {State : Type} (invariant : State → Prop)
    (step : State → State) (initial : State)
    (hinitial : invariant initial) (hpreserves : preserves invariant step) :
    ∀ count, invariant (Function.iterate step count initial) := by
  intro count
  induction count with
  | zero => simpa using hinitial
  | succ count ih =>
    simpa [Function.iterate_succ_apply] using hpreserves _ ih

end LeanVerify
