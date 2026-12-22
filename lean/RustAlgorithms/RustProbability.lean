namespace RustProbability

/-- Bayes posterior probability in basis points never exceeds `10000` (1.0)
    whenever `joint ≤ marginal` (`marginal > 0`). -/
theorem bayes_posterior_le_one (joint marginal : Nat)
    (hm : marginal > 0) (hle : joint ≤ marginal) :
    (joint * 10000) / marginal ≤ 10000 := by
  have h1 : joint * 10000 ≤ marginal * 10000 := Nat.mul_le_mul_right 10000 hle
  have h2 := Nat.div_le_div_right (c := marginal) h1
  rwa [Nat.mul_div_cancel_left 10000 hm] at h2

/-- Independent event product `P(A) * P(B)` in basis points never exceeds `min P(A) P(B)`. -/
theorem prob_product_le_min (p1 p2 : Nat) (h1 : p1 ≤ 10000) (h2 : p2 ≤ 10000) :
    (p1 * p2) / 10000 ≤ min p1 p2 := by
  have ha : (p1 * p2) / 10000 ≤ p1 := by
    have hm : p1 * p2 ≤ p1 * 10000 := Nat.mul_le_mul_left p1 h2
    have hd := Nat.div_le_div_right (c := 10000) hm
    rwa [Nat.mul_div_cancel p1 (by omega)] at hd
  have hb : (p1 * p2) / 10000 ≤ p2 := by
    have hm : p1 * p2 ≤ 10000 * p2 := Nat.mul_le_mul_right p2 h1
    have hd := Nat.div_le_div_right (c := 10000) hm
    rwa [Nat.mul_div_cancel_left p2 (by omega)] at hd
  omega

/-- Discrete two-outcome variance non-negativity (`E[X^2] * W ≥ (E[X] * W)^2 / W` in exact form):
    `(w1 * x1 + w2 * x2)^2 ≤ (w1 + w2) * (w1 * x1^2 + w2 * x2^2)`,
    guaranteeing `E[X^2] - E[X]^2 ≥ 0` cannot underflow before `.sqrt()`. -/
theorem discrete_variance_nonneg_two (w1 w2 x1 x2 : Nat) :
    (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) ≤
    (w1 + w2) * (w1 * (x1 * x1) + w2 * (x2 * x2)) := by
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z =>
    match Int.le_total 0 z with
    | Or.inl h => Int.mul_nonneg h h
    | Or.inr h => Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hdiff := hsq ((x1 : Int) - (x2 : Int))
  have hw : (0 : Int) ≤ (w1 : Int) * (w2 : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg w1) (Int.natCast_nonneg w2)
  have hprod : (0 : Int) ≤ (w1 : Int) * (w2 : Int) * (((x1 : Int) - (x2 : Int)) * ((x1 : Int) - (x2 : Int))) :=
    Int.mul_nonneg hw hdiff
  have hexp : ((x1 : Int) - (x2 : Int)) * ((x1 : Int) - (x2 : Int)) =
      (x1 : Int) * (x1 : Int) - 2 * ((x1 : Int) * (x2 : Int)) + (x2 : Int) * (x2 : Int) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x2 : Int) (x1 : Int)]
    omega
  rw [hexp] at hprod
  have hid : ((w1 : Int) + (w2 : Int)) * ((w1 : Int) * ((x1 : Int) * (x1 : Int)) + (w2 : Int) * ((x2 : Int) * (x2 : Int))) -
      ((w1 : Int) * (x1 : Int) + (w2 : Int) * (x2 : Int)) * ((w1 : Int) * (x1 : Int) + (w2 : Int) * (x2 : Int)) =
      (w1 : Int) * (w2 : Int) * ((x1 : Int) * (x1 : Int) - 2 * ((x1 : Int) * (x2 : Int)) + (x2 : Int) * (x2 : Int)) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have h1 : (w1 : Int) * ((w1 : Int) * ((x1 : Int) * (x1 : Int))) =
        ((w1 : Int) * (x1 : Int)) * ((w1 : Int) * (x1 : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h2 : (w2 : Int) * ((w2 : Int) * ((x2 : Int) * (x2 : Int))) =
        ((w2 : Int) * (x2 : Int)) * ((w2 : Int) * (x2 : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h3 : (w1 : Int) * ((w2 : Int) * ((x2 : Int) * (x2 : Int))) =
        (w1 : Int) * (w2 : Int) * ((x2 : Int) * (x2 : Int)) := by
      rw [Int.mul_assoc]
    have h4 : (w2 : Int) * ((w1 : Int) * ((x1 : Int) * (x1 : Int))) =
        (w1 : Int) * (w2 : Int) * ((x1 : Int) * (x1 : Int)) := by
      rw [Int.mul_left_comm, Int.mul_assoc]
    have h5 : ((w1 : Int) * (x1 : Int)) * ((w2 : Int) * (x2 : Int)) =
        (w1 : Int) * (w2 : Int) * ((x1 : Int) * (x2 : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h6 : ((w2 : Int) * (x2 : Int)) * ((w1 : Int) * (x1 : Int)) =
        (w1 : Int) * (w2 : Int) * ((x1 : Int) * (x2 : Int)) := by
      rw [Int.mul_comm ((w2 : Int) * (x2 : Int)) ((w1 : Int) * (x1 : Int)), h5]
    have h7 : (w1 : Int) * (w2 : Int) * (2 * ((x1 : Int) * (x2 : Int))) =
        2 * ((w1 : Int) * (w2 : Int) * ((x1 : Int) * (x2 : Int))) := by
      rw [Int.mul_left_comm]
    omega
  have hcast : ((w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) : Int) ≤
      (((w1 + w2) * (w1 * (x1 * x1) + w2 * (x2 * x2)) : Nat) : Int) := by
    push_cast
    omega
  exact Int.ofNat_le.mp hcast

/-- RFC 3550 jitter estimator step `J' = (15 * J + |D|) / 16` stays non-negative
    and cannot underflow. -/
def rfc3550JitterStep (jitter absTransitDiff : Nat) : Nat :=
  (15 * jitter + absTransitDiff) / 16

theorem rfc3550_jitter_nonneg (jitter absTransitDiff : Nat) :
    0 ≤ rfc3550JitterStep jitter absTransitDiff := by
  exact Nat.zero_le _

/-- WebRTC EWMA RTT update `(7 * rtt + sample) / 8` remains inside `[lo, hi]`
    whenever both `rtt` and `sample` are in `[lo, hi]`. -/
theorem ewma_rtt_bounded (rtt sample lo hi : Nat)
    (hr : lo ≤ rtt ∧ rtt ≤ hi) (hs : lo ≤ sample ∧ sample ≤ hi) :
    lo ≤ (7 * rtt + sample) / 8 ∧ (7 * rtt + sample) / 8 ≤ hi := by
  omega

end RustProbability
