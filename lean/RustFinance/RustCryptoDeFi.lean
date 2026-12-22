namespace RustCryptoDeFi

/-! ## 1. Constant-Product AMM (`x * y ≥ k`) -/

def ammOutput (x y dx : Nat) : Nat :=
  (y * dx) / (x + dx)

/-- Swap output is always strictly less than reserve `y` when `x > 0` and `y > 0`,
    so a single swap can never drain the pool to zero. -/
theorem amm_output_lt_reserve (x y dx : Nat) (hx : 0 < x) (hy : 0 < y) :
    ammOutput x y dx < y := by
  unfold ammOutput
  have hden : 0 < x + dx := by omega
  have hlt : y * dx < y * (x + dx) := by
    rw [Nat.mul_add]
    have hyx : 0 < y * x := Nat.mul_pos hy hx
    omega
  rw [Nat.mul_comm y (x + dx)] at hlt
  exact Nat.div_lt_of_lt_mul hlt

/-- Floor division in `ammOutput` guarantees `(x + dx) * (y - dy) ≥ x * y`
    (rounding always favors the liquidity pool). -/
theorem amm_swap_preserves_k (x y dx : Nat) (hx : 0 < x) (hy : 0 < y) :
    x * y ≤ (x + dx) * (y - ammOutput x y dx) := by
  have hdy_le : ammOutput x y dx ≤ y := Nat.le_of_lt (amm_output_lt_reserve x y dx hx hy)
  have hden : 0 < x + dx := by omega
  have hmul : ammOutput x y dx * (x + dx) ≤ y * dx := by
    unfold ammOutput
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (y * dx) (x + dx)
  rw [Nat.mul_sub_left_distrib]
  have h1 : (x + dx) * y = x * y + y * dx := by
    rw [Nat.add_mul, Nat.mul_comm dx y]
  have h2 : (x + dx) * ammOutput x y dx = ammOutput x y dx * (x + dx) := Nat.mul_comm _ _
  omega

/-! ## 2. Token Conservation, Fee Splits & Vault Redemption -/

theorem transfer_conserves_supply (fromBal toBal amt : Nat) (h : amt ≤ fromBal) :
    (fromBal - amt) + (toBal + amt) = fromBal + toBal := by
  omega

theorem fee_split_conserves_gross (gross fee : Nat) (h : fee ≤ gross) :
    fee + (gross - fee) = gross := by
  omega

/-- Redeeming `shares ≤ totalShares` (`totalShares > 0`) never withdraws more than `totalAssets`. -/
theorem redeem_never_exceeds_assets (shares totalShares totalAssets : Nat)
    (ht : 0 < totalShares) (hle : shares ≤ totalShares) :
    (shares * totalAssets) / totalShares ≤ totalAssets := by
  have h1 : shares * totalAssets ≤ totalShares * totalAssets := Nat.mul_le_mul_right totalAssets hle
  have h2 := Nat.div_le_div_right (c := totalShares) h1
  rwa [Nat.mul_div_cancel_left totalAssets ht] at h2

/-! ## 3. Lending Collateralization & Linear Vesting -/

theorem ltv_healthy_covers_debt (collateralVal debt ltvBps : Nat)
    (_hltv_pos : 0 < ltvBps) (hltv_le : ltvBps ≤ 10000)
    (hhealthy : debt * 10000 ≤ collateralVal * ltvBps) :
    debt ≤ collateralVal := by
  have h1 : collateralVal * ltvBps ≤ collateralVal * 10000 := Nat.mul_le_mul_left collateralVal hltv_le
  have h2 : debt * 10000 ≤ collateralVal * 10000 := Nat.le_trans hhealthy h1
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

theorem repay_preserves_solvency (collateralVal debt repay : Nat)
    (hsol : debt ≤ collateralVal) (_hrep : repay ≤ debt) :
    debt - repay ≤ collateralVal := by
  omega

def vestedAmount (total t duration : Nat) : Nat :=
  (total * min t duration) / duration

theorem vested_monotone_and_bounded (total t1 t2 duration : Nat)
    (hd : 0 < duration) (hle : t1 ≤ t2) :
    vestedAmount total t1 duration ≤ vestedAmount total t2 duration ∧
      vestedAmount total t2 duration ≤ total := by
  unfold vestedAmount
  refine ⟨?_, ?_⟩
  · apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    omega
  · have hm : total * min t2 duration ≤ total * duration :=
      Nat.mul_le_mul_left total (Nat.min_le_right t2 duration)
    have hdiv := Nat.div_le_div_right (c := duration) hm
    rwa [Nat.mul_div_cancel total hd] at hdiv

/-! ## 4. Wallet Management: UTXO Change, Batch Payouts & Spending Caps -/

theorem utxo_change_conserves_value (selectedTotal sendAmt fee : Nat)
    (h : sendAmt + fee ≤ selectedTotal) :
    sendAmt + fee + (selectedTotal - (sendAmt + fee)) = selectedTotal := by
  omega

def sumOutputs : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumOutputs xs

theorem batch_payout_conserves_balance (balance fee : Nat) (outputs : List Nat)
    (h : sumOutputs outputs + fee ≤ balance) :
    sumOutputs outputs + fee + (balance - (sumOutputs outputs + fee)) = balance := by
  omega

def stepSpend (limit spent amt : Nat) : Nat :=
  if spent + amt ≤ limit then spent + amt else spent

def runSpends (limit : Nat) : Nat → List Nat → Nat
  | spent, [] => spent
  | spent, amt :: rest => runSpends limit (stepSpend limit spent amt) rest

/-- Inductive spending-cap invariant: across any sequence of withdrawal requests,
    total `spent` never exceeds `limit` as long as `spent ≤ limit` initially. -/
theorem spending_cap_invariant (limit spent : Nat) (amts : List Nat)
    (hinit : spent ≤ limit) :
    runSpends limit spent amts ≤ limit := by
  induction amts generalizing spent with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [runSpends]
    apply ih
    unfold stepSpend
    split <;> omega

/-! ## 5. Wallet Key-Lock Lifecycle & M-of-N Multisig Quorum -/

inductive WalletLockState
  | unlocked
  | locked
  | wiped
  deriving DecidableEq

inductive WalletOp
  | sign
  | lock
  | wipe
  deriving DecidableEq

def stepWallet (s : WalletLockState) (op : WalletOp) : WalletLockState :=
  match s, op with
  | .unlocked, .lock => .locked
  | _, .wipe => .wiped
  | state, _ => state

def runWalletOps : WalletLockState → List WalletOp → WalletLockState
  | s, [] => s
  | s, op :: ops => runWalletOps (stepWallet s op) ops

def canSign : WalletLockState → Bool
  | .unlocked => true
  | _ => false

theorem locked_wallet_cannot_sign (ops : List WalletOp) :
    canSign (runWalletOps .locked ops) = false := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | sign => simpa [runWalletOps, stepWallet] using ih
    | lock => simpa [runWalletOps, stepWallet] using ih
    | wipe =>
      clear ih
      induction rest with
      | nil => rfl
      | cons e es ihe =>
        cases e <;> simpa [runWalletOps, stepWallet] using ihe

theorem wiped_wallet_stays_wiped (ops : List WalletOp) :
    runWalletOps .wiped ops = .wiped := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simpa [runWalletOps, stepWallet] using ih

def dedupSigners : List Nat → List Nat
  | [] => []
  | s :: rest => if s ∈ rest then dedupSigners rest else s :: dedupSigners rest

def multisigApproved (threshold : Nat) (approvals : List Nat) : Bool :=
  threshold ≤ (dedupSigners approvals).length

/-- Duplicate approvals from a single signer `s` always collapse to length `1`,
    so any threshold `m ≥ 2` rejects single-signer replay. -/
theorem multisig_rejects_duplicate_single_signer (s m : Nat) (hm : 2 ≤ m) :
    multisigApproved m [s, s] = false := by
  simp [multisigApproved, dedupSigners]
  omega

end RustCryptoDeFi
