namespace LeanVerify
structure RustInt where
  value : Int

structure RustIndex where
  value : Int
  length : Int
  valid : 0 <= value ∧ value < length

structure RustSlice (α : Type) where
  values : List α

def RustSlice.length {α : Type} (slice : RustSlice α) : Int := slice.values.length
end LeanVerify

