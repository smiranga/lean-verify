import Mathlib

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
