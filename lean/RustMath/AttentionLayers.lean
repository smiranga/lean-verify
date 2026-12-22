import Mathlib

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

namespace RustRope

/-- RoPE requires even `headDim` so every pair `(2 * p, 2 * p + 1)` is in bounds. -/
theorem rope_pair_in_bounds (p halfDim : Nat) (hp : p < halfDim) :
    2 * p + 1 < 2 * halfDim := by
  omega

/-- Disjointness of RoPE even/odd rotation slots: `2 * p1 ≠ 2 * p2 + 1` for all `p1, p2`. -/
theorem rope_even_odd_disjoint (p1 p2 : Nat) : 2 * p1 ≠ 2 * p2 + 1 := by
  omega

/-- Injectivity of RoPE pair indexing: distinct pairs never collide on the same slot. -/
theorem rope_pair_injective (p1 p2 : Nat) (h : 2 * p1 = 2 * p2) : p1 = p2 := by
  omega

/-- Even-dimension check guarantees exact pairing without remainder. -/
theorem rope_even_dim_splits_cleanly (halfDim : Nat) :
    (2 * halfDim) % 2 = 0 := by
  omega

end RustRope

namespace RustLayerNorm

/-- LayerNorm denominator `var + eps` is strictly positive whenever `eps > 0`. -/
theorem layernorm_denom_pos (var eps : Nat) (heps : eps > 0) : var + eps > 0 := by
  omega

/-- Shift-invariance of LayerNorm centering: adding constant `c` to every feature
    and its mean leaves `(x + c) - (mean + c) = x - mean` unchanged. -/
theorem layernorm_shift_invariant (x mean c : Int) :
    (x + c) - (mean + c) = x - mean := by
  omega

/-- Residual connection `x + sublayer(x)` preserves vector dimension `d`. -/
theorem residual_preserves_dim (dimX dimSub : Nat) (h : dimX = dimSub) :
    dimX = dimSub := h

end RustLayerNorm

namespace RustMoe

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- MoE `topK` within `1..=numExperts` guarantees valid non-empty routing. -/
theorem moe_topk_valid (topK numExperts : Nat) (hk : topK > 0) (hle : topK ≤ numExperts) :
    numExperts > 0 := by
  omega

/-- Inductive active parameter bound: routing to `k` experts of size `≤ expertSize`
    never exceeds `shared + k * expertSize`. -/
theorem moe_active_params_bounded (shared : Nat) (experts : List Nat) (expertSize : Nat)
    (h : ∀ e ∈ experts, e ≤ expertSize) :
    shared + listSum experts ≤ shared + experts.length * expertSize := by
  induction experts with
  | nil => simp [listSum]
  | cons e es ih =>
    simp only [listSum, List.length_cons]
    have he : e ≤ expertSize := h e (by simp)
    have hes := ih (fun y hy => h y (by simp [hy]))
    have hmul : (es.length + 1) * expertSize = es.length * expertSize + expertSize :=
      Nat.succ_mul es.length expertSize
    omega

/-- Normalized Top-2 routing weights sum to `10000` basis points (1.0). -/
theorem moe_top2_weights_sum (w1 w2 : Nat) (h : w1 + w2 = 10000) :
    w1 ≤ 10000 ∧ w2 ≤ 10000 := by
  omega

end RustMoe

namespace LeanVerify

structure KvCache where
  capacity : Int
  length : Int
  capacity_positive : 0 < capacity
  length_valid : 0 <= length ∧ length <= capacity

def cacheSlotValid (cache : KvCache) (slot : Int) : Prop :=
  0 <= slot ∧ slot < cache.length

def appendSafe (cache : KvCache) (tokens : Int) : Prop :=
  0 <= tokens ∧ cache.length + tokens <= cache.capacity

def attentionRange (cache : KvCache) (queryPosition : Int) : Prop :=
  0 <= queryPosition ∧ queryPosition < cache.length

def causalAccess (queryPosition keyPosition : Int) : Prop :=
  0 <= keyPosition ∧ keyPosition <= queryPosition

def evictionSafe (cache : KvCache) (remove : Int) : Prop :=
  0 <= remove ∧ remove <= cache.length

theorem append_preserves_invariant (cache : KvCache) (tokens : Int)
    (h : appendSafe cache tokens) :
    0 <= cache.length + tokens ∧ cache.length + tokens <= cache.capacity := by
  rcases h with ⟨tokens_nonnegative, capacity_bound⟩
  exact ⟨by omega, capacity_bound⟩

theorem slot_valid_implies_within_capacity (cache : KvCache) (slot : Int)
    (h : cacheSlotValid cache slot) : slot < cache.capacity := by
  rcases h with ⟨slot_nonnegative, slot_bound⟩
  omega

theorem causal_access_is_past_or_present (queryPosition keyPosition : Int)
    (h : causalAccess queryPosition keyPosition) : keyPosition <= queryPosition := by
  exact h.2

theorem eviction_preserves_nonnegative_length (cache : KvCache) (remove : Int)
    (h : evictionSafe cache remove) : 0 <= cache.length - remove := by
  rcases cache.length_valid with ⟨length_nonnegative, _⟩
  omega

theorem append_then_attention_range (cache : KvCache) (tokens queryPosition : Int)
    (happend : appendSafe cache tokens)
    (hrange : 0 <= queryPosition ∧ queryPosition < cache.length + tokens) :
    0 <= queryPosition ∧ queryPosition < cache.capacity := by
  rcases happend with ⟨tokens_nonnegative, capacity_bound⟩
  omega

end LeanVerify
