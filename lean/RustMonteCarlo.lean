namespace RustMonteCarlo

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Inductive sample sum bound: if every sample `x ≤ hi`, then `sum ≤ n * hi`. -/
theorem mc_sum_bounded (samples : List Nat) (hi : Nat)
    (h : ∀ x ∈ samples, x ≤ hi) :
    listSum samples ≤ samples.length * hi := by
  induction samples with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.length_cons]
    have hx : x ≤ hi := h x (by simp)
    have hxs : listSum xs ≤ xs.length * hi :=
      ih (fun y hy => h y (by simp [hy]))
    have hmul : (xs.length + 1) * hi = xs.length * hi + hi := Nat.succ_mul xs.length hi
    omega

/-- Empirical Monte Carlo mean never exceeds sample upper bound `hi`. -/
theorem mc_mean_bounded (samples : List Nat) (hi : Nat)
    (hne : samples.length > 0) (h : ∀ x ∈ samples, x ≤ hi) :
    listSum samples / samples.length ≤ hi := by
  have hsum := mc_sum_bounded samples hi h
  have hdiv := Nat.div_le_div_right (c := samples.length) hsum
  rwa [Nat.mul_div_cancel_left hi hne] at hdiv

/-- Importance weights with strictly positive total weight cannot divide by zero. -/
theorem mc_weight_sum_pos (wTotal : Nat) (h : wTotal > 0) : wTotal ≠ 0 := by
  omega

end RustMonteCarlo
