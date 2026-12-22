namespace RustAmpScaling

/-- Dynamic AMP loss scale `scale > 0` prevents division by zero when unscaling gradients. -/
theorem amp_loss_scale_nonzero (scale : Nat) (h : scale > 0) : scale ≠ 0 := by
  omega

/-- Halving backoff (`scale / 2`) keeps `scale ≥ 1` whenever `scale ≥ 2`. -/
theorem amp_backoff_remains_positive (scale : Nat) (h : scale ≥ 2) :
    scale / 2 ≥ 1 := by
  omega

/-- Doubling growth preserves positivity. -/
theorem amp_growth_positive (scale : Nat) (h : scale > 0) : scale * 2 > 0 := by
  omega

end RustAmpScaling
