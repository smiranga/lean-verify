namespace RustCompounding

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Single compounding step in basis points (`rateBps / 10000`). -/
def compoundStep (principal rateBps : Nat) : Nat :=
  principal + (principal * rateBps) / 10000

/-- Iterated compound growth over `n` periods. -/
def compoundIter (rateBps : Nat) : Nat → Nat → Nat
  | principal, 0 => principal
  | principal, n + 1 => compoundIter rateBps (compoundStep principal rateBps) n

/-- Monotonicity of one compounding step in principal (`p1 ≤ p2 → step p1 ≤ step p2`). -/
theorem compound_step_mono (p1 p2 rateBps : Nat) (h : p1 ≤ p2) :
    compoundStep p1 rateBps ≤ compoundStep p2 rateBps := by
  dsimp [compoundStep]
  have hmul : p1 * rateBps ≤ p2 * rateBps := Nat.mul_le_mul_right rateBps h
  have hdiv := Nat.div_le_div_right (c := 10000) hmul
  omega

/-- Inductive lower bound: compound growth is always at least simple interest
    `principal + n * ((principal * rateBps) / 10000)`. -/
theorem compound_ge_simple (principal rateBps n : Nat) :
    principal + n * ((principal * rateBps) / 10000) ≤ compoundIter rateBps principal n := by
  induction n generalizing principal with
  | zero => simp [compoundIter]
  | succ k ih =>
    simp only [compoundIter]
    have hstep : principal ≤ compoundStep principal rateBps := by
      dsimp [compoundStep]; omega
    have hdiv : (principal * rateBps) / 10000 ≤ (compoundStep principal rateBps * rateBps) / 10000 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right rateBps hstep)
    have hih := ih (compoundStep principal rateBps)
    have hmul : (k + 1) * ((principal * rateBps) / 10000) =
        k * ((principal * rateBps) / 10000) + (principal * rateBps) / 10000 :=
      Nat.succ_mul k _
    have hk : k * ((principal * rateBps) / 10000) ≤
        k * ((compoundStep principal rateBps * rateBps) / 10000) :=
      Nat.mul_le_mul_left k hdiv
    dsimp [compoundStep] at hih hk ⊢
    omega

/-- Pro-rata dividend/share payouts `(s * pool) / totalShares`. -/
def proRataPayouts (shares : List Nat) (pool totalShares : Nat) : List Nat :=
  shares.map (fun s => (s * pool) / totalShares)

/-- Inductive pool conservation: pro-rata shareholder payouts never overdraw `pool`
    due to integer division rounding. -/
theorem dividends_never_exceed_pool (shares : List Nat) (pool totalShares : Nat)
    (ht : totalShares > 0) (hsum : listSum shares = totalShares) :
    listSum (proRataPayouts shares pool totalShares) ≤ pool := by
  have hle : ∀ (xs : List Nat),
      listSum (proRataPayouts xs pool totalShares) ≤ (listSum xs * pool) / totalShares := by
    intro xs
    induction xs with
    | nil => simp [proRataPayouts, listSum]
    | cons s ss ih =>
      simp only [proRataPayouts, List.map_cons, listSum] at ih ⊢
      have ha : (s * pool) / totalShares * totalShares ≤ s * pool := by
        have h := Nat.div_add_mod (s * pool) totalShares
        rw [Nat.mul_comm] at h; omega
      have hb : (listSum ss * pool) / totalShares * totalShares ≤ listSum ss * pool := by
        have h := Nat.div_add_mod (listSum ss * pool) totalShares
        rw [Nat.mul_comm] at h; omega
      have hmul : ((s * pool) / totalShares + (listSum ss * pool) / totalShares) * totalShares ≤
          s * pool + listSum ss * pool := by
        rw [Nat.add_mul]; omega
      have hadd := (Nat.le_div_iff_mul_le ht).mpr hmul
      have hdist : (s + listSum ss) * pool = s * pool + listSum ss * pool :=
        Nat.add_mul s (listSum ss) pool
      rw [hdist]
      exact Nat.le_trans (Nat.add_le_add_left ih _) hadd
  have h1 := hle shares
  rwa [hsum, Nat.mul_div_cancel_left pool ht] at h1

end RustCompounding
