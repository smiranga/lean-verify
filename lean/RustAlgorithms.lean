import Mathlib

namespace LeanVerify

def sumValues : List ℝ → ℝ
  | [] => 0
  | value :: rest => value + sumValues rest

def affine (scale bias value : ℝ) : ℝ := scale * value + bias

theorem sumValues_append (left right : List ℝ) :
    sumValues (left ++ right) = sumValues left + sumValues right := by
  induction left with
  | nil => simp [sumValues]
  | cons head tail ih => simp [sumValues, ih, add_assoc]

theorem affine_compose (a b c d value : ℝ) :
    affine a b (affine c d value) = affine (a * c) (a * d + b) value := by
  simp [affine, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]

theorem affine_zero (scale bias : ℝ) : affine scale bias 0 = bias := by
  simp [affine]

theorem sumValues_scale (factor : ℝ) (values : List ℝ) :
    sumValues (values.map (factor * ·)) = factor * sumValues values := by
  induction values with
  | nil => simp [sumValues]
  | cons head tail ih => simp [sumValues, ih, mul_add]

end LeanVerify
