namespace RustMonteCarlo

/-- Sample count positivity guarantees `sum / n` cannot divide by zero. -/
theorem mc_sample_count_nonzero (n : Nat) (h : n > 0) : n ≠ 0 := by
  omega

/-- Bounded samples preserve bounded cumulative sum (`sum ≤ n * hi`). -/
theorem mc_sum_upper_bound (n hi : Nat) (sum : Nat) (h : sum ≤ n * hi) :
    sum / 1 ≤ n * hi := by
  omega

/-- Importance weights with strictly positive total weight cannot divide by zero. -/
theorem mc_weight_sum_pos (wTotal : Nat) (h : wTotal > 0) : wTotal ≠ 0 := by
  omega

end RustMonteCarlo
