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
