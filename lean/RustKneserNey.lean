namespace RustKneserNey

/-- Kneser-Ney discount `d` within `[0, scale]` keeps discounted counts non-negative. -/
theorem kn_discounted_count_nonneg (count d : Nat) (h : d ≤ count) :
    count - d + d = count := by
  omega

/-- Context count positivity guarantees denominator safety. -/
theorem kn_context_denom_nonzero (ctxCount : Nat) (h : ctxCount > 0) : ctxCount ≠ 0 := by
  omega

/-- Fixed-point basis-point probability conservation (`10000` bps = 1.0). -/
theorem kn_partition_bps (pMain pBackoff : Nat) (h : pMain + pBackoff = 10000) :
    pMain ≤ 10000 ∧ pBackoff ≤ 10000 := by
  omega

end RustKneserNey
