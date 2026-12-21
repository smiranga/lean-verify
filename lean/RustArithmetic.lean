import Mathlib

namespace LeanVerify
theorem add_nonnegative (a b : Int) (ha : 0 <= a) (hb : 0 <= b) : 0 <= a + b := by omega
end LeanVerify

