namespace RustResources

/-- A fallible allocation (`try_reserve`) succeeds only within the memory budget. -/
def withinMemoryBudget (used req maxCap : Nat) : Prop :=
  used + req ≤ maxCap

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem try_reserve_preserves_budget (used req maxCap : Nat)
    (h : withinMemoryBudget used req maxCap) : used ≤ maxCap := by
  dsimp [withinMemoryBudget] at h
  omega

/-- Inductive multi-allocation budget: every prefix of a valid allocation list stays within `maxCap`. -/
theorem alloc_prefix_within_budget (x : Nat) (xs : List Nat) (maxCap : Nat)
    (h : listSum (x :: xs) ≤ maxCap) : x ≤ maxCap ∧ listSum xs ≤ maxCap := by
  simp only [listSum] at h
  omega

/-- Aligned base + aligned offset preserves pointer alignment. -/
theorem aligned_ptr_add (base offset align : Nat)
    (hb : base % align = 0) (ho : offset % align = 0) :
    (base + offset) % align = 0 := by
  rw [Nat.add_mod, hb, ho]
  simp

/-- Disjoint raw-pointer / parallel-worker ranges cannot alias. -/
def disjointRanges (s1 l1 s2 l2 : Nat) : Prop :=
  s1 + l1 ≤ s2 ∨ s2 + l2 ≤ s1

theorem disjoint_ranges_symm (s1 l1 s2 l2 : Nat)
    (h : disjointRanges s1 l1 s2 l2) : disjointRanges s2 l2 s1 l1 := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

/-- Disjoint ranges have empty intersection (no index `p` lies in both). -/
theorem disjoint_ranges_no_overlap (s1 l1 s2 l2 p : Nat)
    (h : disjointRanges s1 l1 s2 l2)
    (h1 : s1 ≤ p ∧ p < s1 + l1) (h2 : s2 ≤ p ∧ p < s2 + l2) : False := by
  cases h with
  | inl ha => omega
  | inr hb => omega

end RustResources
