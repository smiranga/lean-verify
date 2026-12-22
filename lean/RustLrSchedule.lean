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
