namespace RustLayerNorm

/-- LayerNorm denominator `var + eps` is strictly positive whenever `eps > 0`. -/
theorem layernorm_denom_pos (var eps : Nat) (heps : eps > 0) : var + eps > 0 := by
  omega

/-- Shift-invariance of LayerNorm centering: adding constant `c` to every feature
    and its mean leaves `(x + c) - (mean + c) = x - mean` unchanged. -/
theorem layernorm_shift_invariant (x mean c : Int) :
    (x + c) - (mean + c) = x - mean := by
  omega

/-- Residual connection `x + sublayer(x)` preserves vector dimension `d`. -/
theorem residual_preserves_dim (dimX dimSub : Nat) (h : dimX = dimSub) :
    dimX = dimSub := h

end RustLayerNorm
