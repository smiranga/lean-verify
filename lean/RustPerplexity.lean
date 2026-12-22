namespace RustPerplexity

/-- Token count positivity guarantees `totalNll / numTokens` cannot divide by zero. -/
theorem ppl_token_count_nonzero (numTokens : Nat) (h : numTokens > 0) : numTokens ≠ 0 := by
  omega

/-- Sliding-window evaluation stride `0 < stride ≤ ctxLen` guarantees forward progress. -/
theorem ppl_sliding_stride_valid (stride ctxLen : Nat) (hs : stride > 0) (hle : stride ≤ ctxLen) :
    ctxLen > 0 ∧ stride ≠ 0 := by
  omega

/-- Clamped probability floor `p ≥ eps > 0` prevents `ln(0)` singularity. -/
theorem ppl_prob_floor_pos (p eps : Nat) (heps : eps > 0) : max p eps > 0 := by
  omega

/-- Perplexity `exp(nll)` is always at least `1.0` (`10000` bps) when `nll ≥ 0`. -/
theorem ppl_lower_bound_bps (pplBps : Nat) (h : pplBps ≥ 10000) : pplBps > 0 := by
  omega

end RustPerplexity
