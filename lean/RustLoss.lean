namespace RustLoss

/-- Non-empty batch token count guarantees `loss / numTokens` cannot divide by zero. -/
theorem loss_token_count_nonzero (numTokens : Nat) (h : numTokens > 0) : numTokens ≠ 0 := by
  omega

/-- Gradient accumulation steps ≥ 1 guarantees `grad / accumSteps` cannot divide by zero. -/
theorem grad_accum_steps_nonzero (accumSteps : Nat) (h : accumSteps ≥ 1) : accumSteps ≠ 0 := by
  omega

/-- Target class index `target < vocabSize` guarantees valid cross-entropy indexing. -/
theorem target_label_in_bounds (target vocabSize : Nat) (h : target < vocabSize) :
    vocabSize > 0 := by
  omega

end RustLoss
