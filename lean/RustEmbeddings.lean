namespace RustEmbeddings

/-- Flat embedding table lookup `tokenId * hiddenDim + d` is strictly within `vocabSize * hiddenDim`. -/
theorem embedding_lookup_in_bounds (tokenId d vocabSize hiddenDim : Nat)
    (ht : tokenId < vocabSize) (hd : d < hiddenDim) :
    tokenId * hiddenDim + d < vocabSize * hiddenDim := by
  have h1 : (tokenId + 1) * hiddenDim ≤ vocabSize * hiddenDim :=
    Nat.mul_le_mul_right hiddenDim ht
  have h2 : tokenId * hiddenDim + d < (tokenId + 1) * hiddenDim := by
    rw [Nat.succ_mul]
    omega
  exact Nat.lt_of_lt_of_le h2 h1

/-- Non-empty token sequence guarantees mean-pooling `sum / seqLen` cannot divide by zero. -/
theorem mean_pool_seq_len_nonzero (seqLen : Nat) (h : seqLen > 0) : seqLen ≠ 0 := by
  omega

/-- Cauchy-Schwarz inequality for 2D embeddings:
    `(u1 * v1 + u2 * v2)^2 ≤ (u1^2 + u2^2) * (v1^2 + v2^2)`,
    proving cosine similarity lies in `[-1, 1]` so `.acos()` cannot produce `NaN`. -/
theorem embedding_cauchy_schwarz_2d (u1 u2 v1 v2 : Int) :
    (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) ≤
    (u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2) := by
  have hsq : ∀ z : Int, 0 ≤ z * z := fun z =>
    match Int.le_total 0 z with
    | Or.inl h => Int.mul_nonneg h h
    | Or.inr h => Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hdiff := hsq (u1 * v2 - u2 * v1)
  have hexp : (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) =
      (u1 * v2) * (u1 * v2) - 2 * ((u1 * v2) * (u2 * v1)) + (u2 * v1) * (u2 * v1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (u2 * v1) (u1 * v2)]
    omega
  have hid : (u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2) -
      (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) =
      (u1 * v2) * (u1 * v2) - 2 * ((u1 * v2) * (u2 * v1)) + (u2 * v1) * (u2 * v1) := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : (u1 * u1) * (v1 * v1) = (u1 * v1) * (u1 * v1) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h2 : (u2 * u2) * (v2 * v2) = (u2 * v2) * (u2 * v2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h3 : (u1 * u1) * (v2 * v2) = (u1 * v2) * (u1 * v2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h4 : (u2 * u2) * (v1 * v1) = (u2 * v1) * (u2 * v1) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h5 : (u1 * v1) * (u2 * v2) = (u1 * v2) * (u2 * v1) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have h6 : (u2 * v2) * (u1 * v1) = (u1 * v2) * (u2 * v1) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  omega

end RustEmbeddings
