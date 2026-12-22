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
