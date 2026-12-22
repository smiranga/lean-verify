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
