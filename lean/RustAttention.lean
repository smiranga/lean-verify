namespace RustAttention

/-- Attention scaling factor `headDim > 0` prevents division by `sqrt(0)`. -/
theorem attention_scale_nonzero (headDim : Nat) (h : headDim > 0) : headDim ≠ 0 := by
  omega

/-- GQA mapping: every query head `q < groupSize * kvHeads` maps to `q / groupSize < kvHeads`. -/
theorem gqa_query_maps_to_valid_kv_head (q groupSize kvHeads : Nat)
    (_hg : groupSize > 0) (hq : q < groupSize * kvHeads) :
    q / groupSize < kvHeads :=
  Nat.div_lt_of_lt_mul hq

/-- GQA inverse bijection: `kv * groupSize + offset` recovers both `kv` and `offset`. -/
theorem gqa_head_bijection (kv offset groupSize : Nat) (ho : offset < groupSize) :
    (kv * groupSize + offset) / groupSize = kv ∧
    (kv * groupSize + offset) % groupSize = offset := by
  have hg : groupSize > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) ho
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt ho, Nat.zero_add]
  · rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ho]

/-- Causal attention mask invariant: `j ≤ i < seqLen` implies `j < seqLen`. -/
theorem causal_mask_in_bounds (i j seqLen : Nat) (hle : j ≤ i) (hi : i < seqLen) :
    j < seqLen := by
  omega

end RustAttention
