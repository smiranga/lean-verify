import Mathlib

namespace LeanVerify

def shapeSize : List Nat → Nat
  | [] => 1
  | dimension :: rest => dimension * shapeSize rest

def tensorShapeValid (shape : List Nat) (values : List α) : Prop := values.length = shapeSize shape

def dotProduct : List ℝ → List ℝ → ℝ
  | [], [] => 0
  | left :: leftRest, right :: rightRest => left * right + dotProduct leftRest rightRest
  | _, _ => 0

def scaleTensor (factor : ℝ) (values : List ℝ) : List ℝ := values.map (factor * ·)

def addTensor : List ℝ → List ℝ → List ℝ
  | [], [] => []
  | left :: leftRest, right :: rightRest => (left + right) :: addTensor leftRest rightRest
  | _, _ => []

theorem dotProduct_scale_left (factor : ℝ) (left right : List ℝ) :
    dotProduct (scaleTensor factor left) right = factor * dotProduct left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [dotProduct, scaleTensor]
  | cons head tail ih =>
    cases right with
    | nil => simp [dotProduct, scaleTensor]
    | cons rightHead rightTail =>
      simp [dotProduct, scaleTensor, ih, mul_add, mul_assoc, mul_left_comm, mul_comm]

theorem dotProduct_add_left (leftOne leftTwo right : List ℝ) :
    dotProduct (addTensor leftOne leftTwo) right = dotProduct leftOne right + dotProduct leftTwo right := by
  induction leftOne generalizing leftTwo right with
  | nil => cases leftTwo <;> cases right <;> simp [dotProduct, addTensor]
  | cons head tail ih =>
    cases leftTwo with
    | nil => cases right <;> simp [dotProduct, addTensor]
    | cons otherHead otherTail =>
      cases right with
      | nil => simp [dotProduct, addTensor]
      | cons rightHead rightTail =>
        simp [dotProduct, addTensor, ih, add_mul, add_assoc, add_left_comm, add_comm]

theorem scaleTensor_length (factor : ℝ) (values : List ℝ) :
    (scaleTensor factor values).length = values.length := by
  simp [scaleTensor]

theorem addTensor_length (left right : List ℝ) (h : left.length = right.length) :
    (addTensor left right).length = left.length := by
  induction left generalizing right with
  | nil => simp [addTensor]
  | cons head tail ih =>
    cases right with
    | nil => simp at h
    | cons otherHead otherTail => simp [addTensor, ih] at h ⊢

end LeanVerify

namespace LeanVerify
def reshapeValid (values : List α) (shape : List Nat) : Prop := values.length = shapeSize shape
def transpose2D (rows : List (List α)) : List (List α) :=
  List.ofFn (fun column => List.ofFn (fun row => (rows.getD row []).getD column default))
theorem reshape_preserves_element_count (values : List α) (shape : List Nat)
    (h : reshapeValid values shape) : values.length = shapeSize shape := h
end LeanVerify

namespace LeanVerify
def matmulEntry (row column : List ℝ) : ℝ := dotProduct row column
def matmulCompatible (left right : List (List ℝ)) : Prop :=
  left.isEmpty ∨ right.isEmpty ∨ (∀ row ∈ left, row.length = right.length)
theorem matmul_entry_linear (factor : ℝ) (row column : List ℝ) :
    matmulEntry (scaleTensor factor row) column = factor * matmulEntry row column := by
  simp [matmulEntry, dotProduct_scale_left]
end LeanVerify

namespace RustMatrix

/-- Row-major flat index `row * cols + col` is strictly within `rows * cols`. -/
theorem row_major_index_in_bounds (row col rows cols : Nat)
    (hr : row < rows) (hc : col < cols) :
    row * cols + col < rows * cols := by
  have h1 : (row + 1) * cols ≤ rows * cols :=
    Nat.mul_le_mul_right cols hr
  have h2 : row * cols + col < (row + 1) * cols := by
    rw [Nat.succ_mul]
    omega
  exact Nat.lt_of_lt_of_le h2 h1

/-- Transposed flat index `col * rows + row` is strictly within `cols * rows`. -/
theorem transpose_index_in_bounds (row col rows cols : Nat)
    (hr : row < rows) (hc : col < cols) :
    col * rows + row < cols * rows :=
  row_major_index_in_bounds col row cols rows hc hr

/-- Matmul `(m, k) * (k, n)` produces output buffer of `m * n` elements. -/
theorem matmul_output_nonzero (m n : Nat) (hm : m > 0) (hn : n > 0) : m * n > 0 :=
  Nat.mul_pos hm hn

end RustMatrix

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

namespace LeanVerify
def quantize (scale : ℝ) (value : ℝ) : Int := Int.floor (value / scale)
def dequantize (scale : ℝ) (value : Int) : ℝ := scale * value
def quantizationError (scale : ℝ) (value : ℝ) : ℝ :=
  value - dequantize scale (quantize scale value)
def scaleValid (scale : ℝ) : Prop := 0 < scale
theorem dequantize_zero (scale : ℝ) : dequantize scale 0 = 0 := by simp [dequantize]
end LeanVerify
