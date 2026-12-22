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

inductive IceState
  | new
  | checking
  | connected
  | completed
  | closed
  deriving DecidableEq

inductive IceEvent
  | gather
  | nominate
  | complete
  | close
  deriving DecidableEq

def stepIce (s : IceState) (ev : IceEvent) : IceState :=
  match s, ev with
  | .new, .gather => .checking
  | .checking, .nominate => .connected
  | .connected, .complete => .completed
  | _, .close => .closed
  | state, _ => state

def runIceTrace : IceState → List IceEvent → IceState
  | s, [] => s
  | s, ev :: evs => runIceTrace (stepIce s ev) evs

def canSendMedia : IceState → Bool
  | .connected => true
  | .completed => true
  | _ => false

theorem ice_closed_is_terminal (evs : List IceEvent) :
    runIceTrace .closed evs = .closed := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    cases ev <;> simpa [runIceTrace, stepIce] using ih

theorem ice_unconnected_cannot_send_media (evs : List IceEvent)
    (h : ∀ ev ∈ evs, ev ≠ .nominate) :
    canSendMedia (runIceTrace .new evs) = false := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    simp only [runIceTrace]
    have hev : ev ≠ .nominate := h ev (by simp)
    have hrest : ∀ x ∈ rest, x ≠ .nominate := fun x hx => h x (by simp [hx])
    cases ev with
    | nominate => exact absurd rfl hev
    | close =>
      clear ih
      have hterm : runIceTrace .closed rest = .closed := ice_closed_is_terminal rest
      simpa [stepIce, hterm]
    | gather =>
      clear ih
      induction rest with
      | nil => rfl
      | cons e es ihe =>
        simp only [runIceTrace] at ihe ⊢
        have he : e ≠ .nominate := hrest e (by simp)
        have hes : ∀ x ∈ es, x ≠ .nominate := fun x hx => hrest x (by simp [hx])
        cases e with
        | nominate => exact absurd rfl he
        | close =>
          have hterm : runIceTrace .closed es = .closed := ice_closed_is_terminal es
          simpa [stepIce, hterm]
        | gather => exact ihe hes
        | complete => exact ihe hes
    | complete => exact ih hrest

end LeanVerify
