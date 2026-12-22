namespace RustNSteps

/-- Recursive N-step rollout return `∑_{k=0}^{N-1} r(k)`. -/
def nStepReturn (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nStepReturn r n + r n

/-- Induction bound: if every step reward `r k ≤ rMax`, then `nStepReturn r N ≤ N * rMax`. -/
theorem n_step_return_bounded (r : Nat → Nat) (rMax : Nat)
    (h : ∀ k, r k ≤ rMax) (n : Nat) :
    nStepReturn r n ≤ n * rMax := by
  induction n with
  | zero => simp [nStepReturn]
  | succ k ih =>
    simp only [nStepReturn]
    have hk := h k
    have hmul : (k + 1) * rMax = k * rMax + rMax := Nat.succ_mul k rMax
    omega

/-- Checkpoint resume bijection: encoding `(epoch, localStep)` as `epoch * stepsPerEpoch + localStep`
    recovers `epoch` exactly via division when `localStep < stepsPerEpoch`. -/
theorem checkpoint_resume_epoch (epoch localStep stepsPerEpoch : Nat)
    (hl : localStep < stepsPerEpoch) :
    (epoch * stepsPerEpoch + localStep) / stepsPerEpoch = epoch := by
  have hs : stepsPerEpoch > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- Checkpoint resume bijection: modulo recovers `localStep` without skipping or duplicating steps. -/
theorem checkpoint_resume_local_step (epoch localStep stepsPerEpoch : Nat)
    (hl : localStep < stepsPerEpoch) :
    (epoch * stepsPerEpoch + localStep) % stepsPerEpoch = localStep := by
  rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hl]

/-- Gradient accumulation decomposition: `microStep = (microStep / accum) * accum + microStep % accum`. -/
theorem grad_accum_decomposition (microStep accum : Nat) (ha : accum > 0) :
    (microStep / accum) * accum + microStep % accum = microStep ∧ microStep % accum < accum := by
  refine ⟨?_, Nat.mod_lt microStep ha⟩
  rw [Nat.mul_comm]
  exact Nat.div_add_mod microStep accum

end RustNSteps
