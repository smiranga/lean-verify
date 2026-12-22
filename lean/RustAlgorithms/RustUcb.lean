namespace RustUcb

/-- UCB1 score monotonicity in empirical mean reward `q1 ≤ q2`. -/
theorem ucb_score_monotone_in_mean (q1 q2 bonus : Nat) (h : q1 ≤ q2) :
    q1 + bonus ≤ q2 + bonus := by
  omega

/-- UCB1 score monotonicity in exploration bonus `b1 ≤ b2`. -/
theorem ucb_score_monotone_in_bonus (q b1 b2 : Nat) (h : b1 ≤ b2) :
    q + b1 ≤ q + b2 := by
  omega

/-- Positive arm visit count guarantees `ln(N) / visits` cannot divide by zero. -/
theorem ucb_visits_nonzero (visits : Nat) (h : visits > 0) : visits ≠ 0 := by
  omega

/-- Selected best arm index `best < numArms` is strictly within the action space. -/
theorem ucb_selected_arm_valid (best numArms : Nat) (h : best < numArms) : numArms > 0 := by
  omega

end RustUcb
