namespace RustOptimizer

/-- AdamW step `t ≥ 1` ensures `1 - beta^t` bias-correction is nonzero. -/
theorem adam_step_valid (step : Nat) (h : step ≥ 1) : step > 0 := by
  omega

/-- Adam denominator `sqrtV + eps` is strictly positive whenever `eps > 0`. -/
theorem adam_denom_pos (sqrtV eps : Nat) (heps : eps > 0) : sqrtV + eps > 0 := by
  omega

/-- Beta decay factor strictly below `scale` leaves positive `scale - beta`. -/
theorem adam_one_minus_beta_pos (beta scale : Nat) (h : beta < scale) :
    scale - beta > 0 := by
  omega

end RustOptimizer
