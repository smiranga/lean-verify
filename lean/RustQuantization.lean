import Mathlib
namespace LeanVerify
def quantize (scale : ℝ) (value : ℝ) : Int := Int.floor (value / scale)
def dequantize (scale : ℝ) (value : Int) : ℝ := scale * value
def quantizationError (scale : ℝ) (value : ℝ) : ℝ :=
  value - dequantize scale (quantize scale value)
def scaleValid (scale : ℝ) : Prop := 0 < scale
theorem dequantize_zero (scale : ℝ) : dequantize scale 0 = 0 := by simp [dequantize]
end LeanVerify
