namespace RustKalman

/-- Innovation covariance `S = pPred + rMeas` is strictly positive whenever `rMeas > 0`. -/
theorem innovation_cov_pos (pPred rMeas : Nat) (hr : rMeas > 0) : pPred + rMeas > 0 := by
  omega

/-- Kalman gain in basis points `K = (pPred * 10000) / (pPred + rMeas)`
    never exceeds `10000` (1.0), keeping the state update a convex combination. -/
theorem kalman_gain_le_one (pPred rMeas : Nat) (hr : rMeas > 0) :
    (pPred * 10000) / (pPred + rMeas) ≤ 10000 := by
  have hs : pPred + rMeas > 0 := by omega
  have h1 : pPred * 10000 ≤ (pPred + rMeas) * 10000 :=
    Nat.mul_le_mul_right 10000 (Nat.le_add_right pPred rMeas)
  have h2 := Nat.div_le_div_right (c := pPred + rMeas) h1
  rwa [Nat.mul_div_cancel_left 10000 hs] at h2

/-- Posterior covariance `pPost = (pPred * rMeas) / (pPred + rMeas)` is bounded
    by both prior covariance `pPred` and measurement noise `rMeas`. -/
theorem posterior_cov_contracts (pPred rMeas : Nat) (hr : rMeas > 0) :
    (pPred * rMeas) / (pPred + rMeas) ≤ pPred ∧
    (pPred * rMeas) / (pPred + rMeas) ≤ rMeas := by
  have hs : pPred + rMeas > 0 := by omega
  refine ⟨?_, ?_⟩
  · have h1 : pPred * rMeas ≤ pPred * (pPred + rMeas) :=
      Nat.mul_le_mul_left pPred (Nat.le_add_left rMeas pPred)
    have h2 := Nat.div_le_div_right (c := pPred + rMeas) h1
    rwa [Nat.mul_div_cancel pPred hs] at h2
  · have h1 : pPred * rMeas ≤ (pPred + rMeas) * rMeas :=
      Nat.mul_le_mul_right rMeas (Nat.le_add_right pPred rMeas)
    have h2 := Nat.div_le_div_right (c := pPred + rMeas) h1
    rwa [Nat.mul_div_cancel_left rMeas hs] at h2

/-- WebRTC GCC target bitrate clamp keeps pacing bitrate strictly positive and
    within `[minBitrate, maxBitrate]` when `0 < minBitrate ≤ maxBitrate`. -/
def gccBitrateClamp (rate minRate maxRate : Nat) : Nat :=
  min maxRate (max minRate rate)

theorem gcc_bitrate_positive (rate minRate maxRate : Nat)
    (hmin : 0 < minRate) (hle : minRate ≤ maxRate) :
    0 < gccBitrateClamp rate minRate maxRate ∧
      minRate ≤ gccBitrateClamp rate minRate maxRate ∧
      gccBitrateClamp rate minRate maxRate ≤ maxRate := by
  unfold gccBitrateClamp
  omega

end RustKalman
