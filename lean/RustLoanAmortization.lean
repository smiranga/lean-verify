namespace RustLoanAmortization

/-- Monthly/periodic interest in basis points (`rateBps / 10000`). -/
def periodInterest (bal rateBps : Nat) : Nat :=
  (bal * rateBps) / 10000

/-- Remaining balance after one payment. -/
def nextBalance (bal rateBps payment : Nat) : Nat :=
  (bal + periodInterest bal rateBps) - payment

/-- Iterated amortization schedule over `n` periods. -/
def amortBalance (bal rateBps payment : Nat) : Nat → Nat
  | 0 => bal
  | n + 1 => amortBalance (nextBalance bal rateBps payment) rateBps payment n

/-- Non-negative amortization: whenever payment covers period interest,
    remaining balance never exceeds the starting balance. -/
theorem amort_no_negative_amortization (bal rateBps payment : Nat)
    (h : periodInterest bal rateBps ≤ payment) :
    nextBalance bal rateBps payment ≤ bal := by
  dsimp [nextBalance]
  omega

/-- Principal + interest decomposition for a covering payment. -/
theorem amort_payment_splits_cleanly (bal rateBps payment : Nat)
    (hi : periodInterest bal rateBps ≤ payment) :
    (payment - periodInterest bal rateBps) + periodInterest bal rateBps = payment := by
  omega

/-- Zero-interest inductive payoff: `n` zero-rate payments reduce balance by `n * payment`. -/
theorem amort_zero_rate_exact (bal payment n : Nat) :
    amortBalance bal 0 payment n = bal - n * payment := by
  induction n generalizing bal with
  | zero => simp [amortBalance]
  | succ k ih =>
    simp only [amortBalance, nextBalance, periodInterest, Nat.mul_zero, Nat.zero_div, Nat.add_zero]
    rw [ih (bal - payment), Nat.sub_sub, Nat.succ_mul, Nat.add_comm]

/-- Complete payoff bound: when `n * payment ≥ bal` at 0% rate, balance reaches `0`. -/
theorem amort_zero_rate_paid_off (bal payment n : Nat) (h : bal ≤ n * payment) :
    amortBalance bal 0 payment n = 0 := by
  rw [amort_zero_rate_exact]
  omega

end RustLoanAmortization
