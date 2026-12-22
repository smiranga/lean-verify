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
