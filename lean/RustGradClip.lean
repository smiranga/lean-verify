namespace RustGradClip

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def clipList (grads : List Nat) (maxNorm : Nat) : List Nat :=
  grads.map (fun g => min g maxNorm)

/-- Inductive elementwise clipping bound: `sum(clipList grads maxNorm) ≤ grads.length * maxNorm`. -/
theorem grad_clip_list_sum_bounded (grads : List Nat) (maxNorm : Nat) :
    listSum (clipList grads maxNorm) ≤ grads.length * maxNorm := by
  induction grads with
  | nil => simp [clipList, listSum]
  | cons g gs ih =>
    simp only [clipList, List.map_cons, listSum, List.length_cons] at ih ⊢
    have hmul : (gs.length + 1) * maxNorm = gs.length * maxNorm + maxNorm :=
      Nat.succ_mul gs.length maxNorm
    omega

/-- Gradient norm positivity guarantees `maxNorm / gradNorm` cannot divide by zero. -/
theorem grad_clip_denom_nonzero (gradNorm : Nat) (h : gradNorm > 0) : gradNorm ≠ 0 := by
  omega

end RustGradClip
