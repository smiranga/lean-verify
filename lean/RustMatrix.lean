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
