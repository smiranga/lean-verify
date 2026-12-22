namespace RustDataMix

/-- Floor-allocated batch quotas `r * batchSize / totalBps`. -/
def allocQuotas (ratios : List Nat) (batchSize totalBps : Nat) : List Nat :=
  ratios.map (fun r => (r * batchSize) / totalBps)

/-- Sum of `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Sum of floor-divided quotas is bounded by `(listSum ratios * batchSize) / totalBps`. -/
theorem alloc_quotas_sum_le (ratios : List Nat) (batchSize totalBps : Nat)
    (ht : totalBps > 0) :
    listSum (allocQuotas ratios batchSize totalBps) ≤ (listSum ratios * batchSize) / totalBps := by
  induction ratios with
  | nil => simp [allocQuotas, listSum]
  | cons r rs ih =>
    simp only [allocQuotas, List.map_cons, listSum] at ih ⊢
    have ha : (r * batchSize) / totalBps * totalBps ≤ r * batchSize := by
      have h := Nat.div_add_mod (r * batchSize) totalBps
      rw [Nat.mul_comm] at h
      omega
    have hb : (listSum rs * batchSize) / totalBps * totalBps ≤ listSum rs * batchSize := by
      have h := Nat.div_add_mod (listSum rs * batchSize) totalBps
      rw [Nat.mul_comm] at h
      omega
    have hmul : ((r * batchSize) / totalBps + (listSum rs * batchSize) / totalBps) * totalBps ≤
        r * batchSize + listSum rs * batchSize := by
      rw [Nat.add_mul]
      omega
    have hadd : (r * batchSize) / totalBps + (listSum rs * batchSize) / totalBps ≤
        (r * batchSize + listSum rs * batchSize) / totalBps :=
      (Nat.le_div_iff_mul_le ht).mpr hmul
    have hdist : (r + listSum rs) * batchSize = r * batchSize + listSum rs * batchSize :=
      Nat.add_mul r (listSum rs) batchSize
    rw [hdist]
    exact Nat.le_trans (Nat.add_le_add_left ih _) hadd

/-- When `listSum ratios = totalBps > 0`, floor quotas never overflow `batchSize`. -/
theorem alloc_quotas_never_overflow (ratios : List Nat) (batchSize totalBps : Nat)
    (ht : totalBps > 0) (hsum : listSum ratios = totalBps) :
    listSum (allocQuotas ratios batchSize totalBps) ≤ batchSize := by
  have h1 := alloc_quotas_sum_le ratios batchSize totalBps ht
  rw [hsum, Nat.mul_div_cancel_left batchSize ht] at h1
  exact h1

/-- A disabled source (`ratio = 0`) receives zero samples. -/
theorem zero_ratio_gets_zero_samples (batchSize totalBps : Nat) :
    (0 * batchSize) / totalBps = 0 := by
  simp

/-- Cyclic shard wraparound preserves in-bounds index and exact epoch periodicity. -/
theorem shard_epoch_periodic (idx stride shardLen : Nat) :
    (idx + stride * shardLen) % shardLen = idx % shardLen := by
  rw [Nat.add_mul_mod_self_right]

end RustDataMix
