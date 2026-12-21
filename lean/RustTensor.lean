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
