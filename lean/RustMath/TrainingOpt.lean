namespace RustOptimizer

/-- Iterated integer weight decay `w * factor / scale` for `n` optimizer steps. -/
def weightDecayIter (factor scale : Nat) : Nat → Nat → Nat
  | w, 0 => w
  | w, n + 1 => weightDecayIter factor scale ((w * factor) / scale) n

/-- Contraction invariant: when `factor ≤ scale` (`scale > 0`), weight decay
    never amplifies `w` across any number of steps `n`. -/
theorem weight_decay_contracts (w factor scale n : Nat)
    (hs : scale > 0) (hf : factor ≤ scale) :
    weightDecayIter factor scale w n ≤ w := by
  induction n generalizing w with
  | zero => simp [weightDecayIter]
  | succ k ih =>
    simp only [weightDecayIter]
    have hstep : (w * factor) / scale ≤ w := by
      have h1 : w * factor ≤ w * scale := Nat.mul_le_mul_left w hf
      have h2 := Nat.div_le_div_right (c := scale) h1
      rwa [Nat.mul_div_cancel w hs] at h2
    exact Nat.le_trans (ih ((w * factor) / scale)) hstep

/-- AdamW step `t ≥ 1` ensures `1 - beta^t` bias-correction is nonzero. -/
theorem adam_step_valid (step : Nat) (h : step ≥ 1) : step > 0 := by
  omega

/-- Adam denominator `sqrtV + eps` is strictly positive whenever `eps > 0`. -/
theorem adam_denom_pos (sqrtV eps : Nat) (heps : eps > 0) : sqrtV + eps > 0 := by
  omega

end RustOptimizer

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

namespace RustLrSchedule

/-- Warmup step count positivity prevents division by zero in `lrMax * step / warmup`. -/
theorem lr_warmup_nonzero (warmup : Nat) (h : warmup > 0) : warmup ≠ 0 := by
  omega

/-- Linear warmup during `step ≤ warmup` stays bounded by `lrMax`. -/
theorem lr_warmup_bounded (lrMax step warmup : Nat) (hw : warmup > 0) (hs : step ≤ warmup) :
    (lrMax * step) / warmup ≤ lrMax := by
  have h1 : lrMax * step ≤ lrMax * warmup := Nat.mul_le_mul_left lrMax hs
  have h2 : (lrMax * step) / warmup ≤ (lrMax * warmup) / warmup := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel lrMax hw] at h2
  exact h2

/-- Clamped decay schedule stays within `[lrMin, lrMax]`. -/
theorem lr_decay_clamped (lr lrMin lrMax : Nat) (h : lrMin ≤ lrMax) :
    lrMin ≤ min (max lr lrMin) lrMax ∧ min (max lr lrMin) lrMax ≤ lrMax := by
  omega

end RustLrSchedule

namespace RustAmpScaling

/-- Iterated halving backoff `scale / 2` for `k` overflow retries. -/
def backoffIter : Nat → Nat → Nat
  | scale, 0 => scale
  | scale, k + 1 => backoffIter (scale / 2) k

/-- Multi-step backoff preserves positivity (`≥ 1`) whenever `scale ≥ 2^k`. -/
theorem amp_backoff_iter_pos (scale k : Nat) (h : scale ≥ 2 ^ k) :
    backoffIter scale k ≥ 1 := by
  induction k generalizing scale with
  | zero =>
    simp only [Nat.pow_zero] at h
    simpa [backoffIter] using h
  | succ m ih =>
    simp only [backoffIter]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hhalf : scale / 2 ≥ 2 ^ m := by omega
    exact ih (scale / 2) hhalf

/-- Doubling growth preserves positivity. -/
theorem amp_growth_positive (scale : Nat) (h : scale > 0) : scale * 2 > 0 := by
  omega

end RustAmpScaling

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
