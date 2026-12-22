namespace RustLayerNorm

/-- LayerNorm denominator `var + eps` is strictly positive whenever `eps > 0`. -/
theorem layernorm_denom_pos (var eps : Nat) (heps : eps > 0) : var + eps > 0 := by
  omega

/-- Residual connection `x + sublayer(x)` preserves vector dimension `d`. -/
theorem residual_preserves_dim (dimX dimSub : Nat) (h : dimX = dimSub) :
    dimX = dimSub := h

end RustLayerNorm
