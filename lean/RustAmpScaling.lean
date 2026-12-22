namespace RustAmpScaling

/-- Iterated halving backoff `scale / 2` for `k` overflow retries. -/
def backoffIter : Nat → Nat → Nat
  | scale, 0 => scale
  | scale, k + 1 => backoffIter (scale / 2) k

/-- Multi-step backoff preserves positivity (`≥ 1`) whenever `scale ≥ 2^k`. -/
theorem amp_backoff_iter_pos (scale k : Nat) (h : scale ≥ 2 ^ k) :
    backoffIter scale k ≥ 1 := by
  induction k generalizing scale with
  | zero =>
    simp only [Nat.pow_zero] at h
    simpa [backoffIter] using h
  | succ m ih =>
    simp only [backoffIter]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hhalf : scale / 2 ≥ 2 ^ m := by omega
    exact ih (scale / 2) hhalf

/-- Doubling growth preserves positivity. -/
theorem amp_growth_positive (scale : Nat) (h : scale > 0) : scale * 2 > 0 := by
  omega

end RustAmpScaling
