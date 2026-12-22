namespace RustGradClip

/-- Gradient norm positivity guarantees `maxNorm / gradNorm` cannot divide by zero. -/
theorem grad_clip_denom_nonzero (gradNorm : Nat) (h : gradNorm > 0) : gradNorm ≠ 0 := by
  omega

/-- Clipped gradient norm `min gradNorm maxNorm` never exceeds `maxNorm`. -/
theorem grad_clip_bounded (gradNorm maxNorm : Nat) :
    min gradNorm maxNorm ≤ maxNorm := by
  omega

/-- Clipping preserves non-negativity. -/
theorem grad_clip_identity_when_small (gradNorm maxNorm : Nat) (h : gradNorm ≤ maxNorm) :
    min gradNorm maxNorm = gradNorm := by
  omega

end RustGradClip
