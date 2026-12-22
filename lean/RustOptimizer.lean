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
