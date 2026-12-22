namespace RustAttention

/-- Attention scaling factor `headDim > 0` prevents division by `sqrt(0)`. -/
theorem attention_scale_nonzero (headDim : Nat) (h : headDim > 0) : headDim ≠ 0 := by
  omega

/-- GQA mapping: every query head `q < groupSize * kvHeads` maps to `q / groupSize < kvHeads`. -/
theorem gqa_query_maps_to_valid_kv_head (q groupSize kvHeads : Nat)
    (_hg : groupSize > 0) (hq : q < groupSize * kvHeads) :
    q / groupSize < kvHeads :=
  Nat.div_lt_of_lt_mul hq

/-- Causal attention mask invariant: `j ≤ i < seqLen` implies `j < seqLen`. -/
theorem causal_mask_in_bounds (i j seqLen : Nat) (hle : j ≤ i) (hi : i < seqLen) :
    j < seqLen := by
  omega

end RustAttention
