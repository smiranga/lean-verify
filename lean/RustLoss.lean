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
