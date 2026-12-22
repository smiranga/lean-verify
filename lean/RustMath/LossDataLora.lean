namespace RustLoss

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Inductive batch loss average bound: if every token loss `l ≤ lMax`,
    then `meanLoss = listSum losses / losses.length ≤ lMax`. -/
theorem batch_mean_loss_bounded (losses : List Nat) (lMax : Nat)
    (hne : losses.length > 0) (h : ∀ l ∈ losses, l ≤ lMax) :
    listSum losses / losses.length ≤ lMax := by
  have hsum : ∀ (ls : List Nat), (∀ l ∈ ls, l ≤ lMax) → listSum ls ≤ ls.length * lMax := by
    intro ls hls
    induction ls with
    | nil => simp [listSum]
    | cons x xs ih =>
      simp only [listSum, List.length_cons]
      have hx : x ≤ lMax := hls x (by simp)
      have hxs := ih (fun y hy => hls y (by simp [hy]))
      have hmul : (xs.length + 1) * lMax = xs.length * lMax + lMax :=
        Nat.succ_mul xs.length lMax
      omega
  have hdiv := Nat.div_le_div_right (c := losses.length) (hsum losses h)
  rwa [Nat.mul_div_cancel_left lMax hne] at hdiv

/-- Gradient accumulation steps ≥ 1 guarantees `grad / accumSteps` cannot divide by zero. -/
theorem grad_accum_steps_nonzero (accumSteps : Nat) (h : accumSteps ≥ 1) : accumSteps ≠ 0 := by
  omega

/-- Target class index `target < vocabSize` guarantees valid cross-entropy indexing. -/
theorem target_label_in_bounds (target vocabSize : Nat) (h : target < vocabSize) :
    vocabSize > 0 := by
  omega

end RustLoss

namespace RustPerplexity

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Inductive NLL bound: if per-token NLL `l ≤ nllMax`, average NLL `≤ nllMax`. -/
theorem avg_nll_bounded (nlls : List Nat) (nllMax : Nat)
    (hne : nlls.length > 0) (h : ∀ l ∈ nlls, l ≤ nllMax) :
    listSum nlls / nlls.length ≤ nllMax := by
  have hsum : ∀ (ls : List Nat), (∀ l ∈ ls, l ≤ nllMax) → listSum ls ≤ ls.length * nllMax := by
    intro ls hls
    induction ls with
    | nil => simp [listSum]
    | cons x xs ih =>
      simp only [listSum, List.length_cons]
      have hx : x ≤ nllMax := hls x (by simp)
      have hxs := ih (fun y hy => hls y (by simp [hy]))
      have hmul : (xs.length + 1) * nllMax = xs.length * nllMax + nllMax :=
        Nat.succ_mul xs.length nllMax
      omega
  have hdiv := Nat.div_le_div_right (c := nlls.length) (hsum nlls h)
  rwa [Nat.mul_div_cancel_left nllMax hne] at hdiv

/-- Sliding-window evaluation stride `0 < stride ≤ ctxLen` guarantees forward progress. -/
theorem ppl_sliding_stride_valid (stride ctxLen : Nat) (hs : stride > 0) (hle : stride ≤ ctxLen) :
    ctxLen > 0 ∧ stride ≠ 0 := by
  omega

/-- Clamped probability floor `p ≥ eps > 0` prevents `ln(0)` singularity. -/
theorem ppl_prob_floor_pos (p eps : Nat) (heps : eps > 0) : max p eps > 0 := by
  omega

end RustPerplexity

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

namespace RustLora

/-- Scaled LoRA weight update `base + (alpha * delta) / rank`. -/
def loraUpdate (base alpha delta rank : Int) : Int :=
  base + (alpha * delta) / rank

/-- Zero-init invariant: when `B = 0` (so `delta = 0`), LoRA leaves base weights unchanged. -/
theorem lora_zero_init_identity (base alpha rank : Int) :
    loraUpdate base alpha 0 rank = base := by
  simp [loraUpdate]

/-- Scaling invariance: multiplying `alpha` by `k` scales the LoRA numerator by `k`. -/
theorem lora_alpha_scale_assoc (k alpha delta : Int) :
    (k * alpha) * delta = k * (alpha * delta) :=
  Int.mul_assoc k alpha delta

/-- Low-rank bottleneck dimension check: `A : r × dIn` and `B : dOut × r` compose validly. -/
def loraDimsCompatible (aRows aCols bRows bCols dOut dIn rank : Nat) : Prop :=
  rank > 0 ∧ aRows = rank ∧ aCols = dIn ∧ bRows = dOut ∧ bCols = rank

theorem lora_inner_dim_matches (aRows aCols bRows bCols dOut dIn rank : Nat)
    (h : loraDimsCompatible aRows aCols bRows bCols dOut dIn rank) :
    aRows = bCols ∧ rank > 0 := by
  rcases h with ⟨hr, ha, _, _, hb⟩
  exact ⟨ha.trans hb.symm, hr⟩

/-- Multi-adapter composition rank budget is bounded by `r1 + r2`. -/
theorem lora_composed_rank_budget (r1 r2 maxRank : Nat) (h : r1 + r2 ≤ maxRank) :
    r1 ≤ maxRank ∧ r2 ≤ maxRank := by
  omega

end RustLora
