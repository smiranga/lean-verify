namespace RustSoftmaxCore

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem mem_le_listSum (weights : List Nat) (w : Nat) (hw : w ∈ weights) :
    w ≤ listSum weights := by
  induction weights with
  | nil => simp at hw
  | cons x xs ih =>
    simp only [listSum]
    simp only [List.mem_cons] at hw
    cases hw with
    | inl hwx => omega
    | inr hwxs => have := ih hwxs; omega

/-- Inductive probability-list bound: if `listSum weights = 10000`, every weight `w ≤ 10000`. -/
theorem softmax_bps_all_bounded (weights : List Nat) (h : listSum weights = 10000) :
    ∀ w ∈ weights, w ≤ 10000 := by
  intro w hw
  have hle := mem_le_listSum weights w hw
  omega

/-- RMSNorm denominator `meanSq + eps` is strictly positive whenever `eps > 0`. -/
theorem rms_norm_denom_pos (meanSq eps : Nat) (heps : eps > 0) : meanSq + eps > 0 := by
  omega

/-- Strictly positive temperature guarantees `logit / temp` cannot divide by zero. -/
theorem softmax_temp_nonzero (temp : Nat) (h : temp > 0) : temp ≠ 0 := by
  omega

end RustSoftmaxCore
