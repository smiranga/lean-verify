import Mathlib
namespace LeanVerify
def reshapeValid (values : List α) (shape : List Nat) : Prop := values.length = shapeSize shape
def transpose2D (rows : List (List α)) : List (List α) :=
  List.ofFn (fun column => List.ofFn (fun row => (rows.getD row []).getD column default))
theorem reshape_preserves_element_count (values : List α) (shape : List Nat)
    (h : reshapeValid values shape) : values.length = shapeSize shape := h
end LeanVerify
