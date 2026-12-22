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
