namespace RustSoftmaxCore

/-- Strictly positive temperature guarantees `logit / temp` cannot divide by zero. -/
theorem softmax_temp_nonzero (temp : Nat) (h : temp > 0) : temp ≠ 0 := by
  omega

/-- RMSNorm denominator `meanSq + eps` is strictly positive whenever `eps > 0`. -/
theorem rms_norm_denom_pos (meanSq eps : Nat) (heps : eps > 0) : meanSq + eps > 0 := by
  omega

/-- Fixed-point softmax probability weights (`10000` bps) stay bounded in `[0, 10000]`. -/
theorem softmax_bps_bounded (w rest : Nat) (h : w + rest = 10000) : w ≤ 10000 := by
  omega

end RustSoftmaxCore
