namespace RustRope

/-- RoPE requires even `headDim` so every pair `(2 * p, 2 * p + 1)` is in bounds. -/
theorem rope_pair_in_bounds (p halfDim : Nat) (hp : p < halfDim) :
    2 * p + 1 < 2 * halfDim := by
  omega

/-- Disjointness of RoPE even/odd rotation slots: `2 * p1 ≠ 2 * p2 + 1` for all `p1, p2`. -/
theorem rope_even_odd_disjoint (p1 p2 : Nat) : 2 * p1 ≠ 2 * p2 + 1 := by
  omega

/-- Injectivity of RoPE pair indexing: distinct pairs never collide on the same slot. -/
theorem rope_pair_injective (p1 p2 : Nat) (h : 2 * p1 = 2 * p2) : p1 = p2 := by
  omega

/-- Even-dimension check guarantees exact pairing without remainder. -/
theorem rope_even_dim_splits_cleanly (halfDim : Nat) :
    (2 * halfDim) % 2 = 0 := by
  omega

end RustRope
