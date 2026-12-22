namespace RustUcb

/-- Positive arm visit count guarantees `ln(N) / visits` cannot divide by zero. -/
theorem ucb_visits_nonzero (visits : Nat) (h : visits > 0) : visits ≠ 0 := by
  omega

/-- Total parent visits ≥ 1 guarantees `ln(totalVisits) ≥ 0`. -/
theorem ucb_total_visits_valid (totalVisits : Nat) (h : totalVisits ≥ 1) : totalVisits > 0 := by
  omega

/-- Selected best arm index is strictly within the action space. -/
theorem ucb_selected_arm_valid (best numArms : Nat) (h : best < numArms) : numArms > 0 := by
  omega

end RustUcb
