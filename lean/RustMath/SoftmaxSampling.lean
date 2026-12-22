import Mathlib

namespace LeanVerify
def softmax (values : List ℝ) : List ℝ :=
  let denominator := (values.map Real.exp).sum
  values.map (fun value => Real.exp value / denominator)
def rmsNorm (values : List ℝ) (epsilon : ℝ) : List ℝ :=
  let meanSquare := (values.map (fun value => value * value)).sum / values.length
  values.map (fun value => value / Real.sqrt (meanSquare + epsilon))
def probabilities (values : List ℝ) : Prop := ∀ value ∈ values, 0 <= value
theorem softmax_nonnegative (values : List ℝ) : probabilities (softmax values) := by
  intro value hvalue
  simp [softmax, probabilities] at hvalue ⊢
end LeanVerify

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

namespace RustActivation

/-- Integer ReLU (`max x 0`) is always non-negative. -/
def relu (x : Int) : Int := max x 0

theorem relu_nonneg (x : Int) : relu x ≥ 0 := by
  dsimp [relu]
  omega

theorem relu_idempotent (x : Int) : relu (relu x) = relu x := by
  dsimp [relu]
  omega

theorem relu_mono (x y : Int) (h : x ≤ y) : relu x ≤ relu y := by
  dsimp [relu]
  omega

/-- Active and dead neuron counts partition `totalNeurons`. -/
theorem neuron_salience_partition (active dead total : Nat) (h : active + dead = total) :
    active ≤ total ∧ dead ≤ total := by
  omega

/-- Sigmoid derivative in basis points `p * (10000 - p) / 10000` never exceeds `2500` (0.25). -/
theorem sigmoid_deriv_bps_bounded (p : Nat) (hp : p ≤ 10000) :
    (p * (10000 - p)) / 10000 ≤ 2500 := by
  have hsq : ∀ x : Int, 0 ≤ x * x := fun x =>
    match Int.le_total 0 x with
    | Or.inl h => Int.mul_nonneg h h
    | Or.inr h => Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h0 := hsq ((p : Int) - 5000)
  have hexp : ((p : Int) - 5000) * ((p : Int) - 5000) =
      (p : Int) * (p : Int) - 10000 * (p : Int) + 25000000 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hmul : (p : Int) * ((10000 - p : Nat) : Int) =
      10000 * (p : Int) - (p : Int) * (p : Int) := by
    have hsub : ((10000 - p : Nat) : Int) = 10000 - (p : Int) := by omega
    rw [hsub, Int.mul_sub, Int.mul_comm (p : Int) 10000]
  have hnat : ((p * (10000 - p) : Nat) : Int) ≤ 25000000 := by
    rw [Int.natCast_mul]
    omega
  omega

/-- Shifting logits by `maxLogit ≥ x` ensures `maxLogit - x ≥ 0` (prevents `exp` overflow). -/
theorem logsumexp_shift_safe (x maxLogit : Int) (h : x ≤ maxLogit) :
    x - maxLogit ≤ 0 := by
  omega

end RustActivation

namespace LeanVerify
def topKValid (scores : List ℝ) (indices : List Nat) (k : Nat) : Prop :=
  indices.length = k ∧ (∀ index ∈ indices, index < scores.length)
theorem topK_length {scores : List ℝ} {indices : List Nat} {k : Nat}
    (h : topKValid scores indices k) : indices.length = k := h.1
end LeanVerify

namespace RustKneserNey

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Inductive discounted count conservation: subtracting discount `d` per entry
    and adding `d * counts.length` recovers the exact original total mass. -/
theorem kn_discounted_mass_conserved (counts : List Nat) (d : Nat)
    (h : ∀ c ∈ counts, d ≤ c) :
    listSum (counts.map (fun c => c - d)) + d * counts.length = listSum counts := by
  induction counts with
  | nil => simp [listSum]
  | cons c cs ih =>
    simp only [List.map_cons, listSum, List.length_cons]
    have hc : d ≤ c := h c (by simp)
    have hcs := ih (fun y hy => h y (by simp [hy]))
    have hmul : d * (cs.length + 1) = d * cs.length + d := Nat.mul_succ d cs.length
    omega

/-- Fixed-point basis-point probability conservation (`10000` bps = 1.0). -/
theorem kn_partition_bps (pMain pBackoff : Nat) (h : pMain + pBackoff = 10000) :
    pMain ≤ 10000 ∧ pBackoff ≤ 10000 := by
  omega

end RustKneserNey
