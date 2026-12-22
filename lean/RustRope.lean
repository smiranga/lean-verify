namespace RustRope

/-- RoPE requires even `headDim` so every pair `(2 * p, 2 * p + 1)` is in bounds. -/
theorem rope_pair_in_bounds (p halfDim : Nat) (hp : p < halfDim) :
    2 * p + 1 < 2 * halfDim := by
  omega

/-- Positive RoPE base frequency `theta > 0` avoids `0^exp` / `log(0)`. -/
theorem rope_theta_nonzero (theta : Nat) (h : theta > 0) : theta ≠ 0 := by
  omega

/-- Even-dimension check guarantees exact pairing without remainder. -/
theorem rope_even_dim_splits_cleanly (halfDim : Nat) :
    (2 * halfDim) % 2 = 0 := by
  omega

end RustRope
