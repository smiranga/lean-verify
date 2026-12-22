import Mathlib

namespace LeanVerify

abbrev CoreId := Nat

structure CoreTask where
  core : CoreId
  start : Int
  finish : Int
  valid : start <= finish

def taskCovers (task : CoreTask) (index : Int) : Prop :=
  task.start <= index ∧ index < task.finish

def tasksDisjoint (left right : CoreTask) : Prop :=
  left.finish <= right.start ∨ right.finish <= left.start

def scheduleValid (tasks : List CoreTask) : Prop :=
  ∀ left ∈ tasks, ∀ right ∈ tasks, left ≠ right → tasksDisjoint left right

def scheduleCovers (tasks : List CoreTask) (start finish : Int) : Prop :=
  ∀ index, start <= index → index < finish → ∃ task ∈ tasks, taskCovers task index

def independentWrite (leftStart leftWidth rightStart rightWidth : Int) : Prop :=
  leftStart + leftWidth <= rightStart ∨ rightStart + rightWidth <= leftStart

theorem task_disjoint_symmetric (left right : CoreTask)
    (h : tasksDisjoint left right) : tasksDisjoint right left := by
  rcases h with h | h <;> simp_all [tasksDisjoint]

theorem schedule_has_no_overlap (tasks : List CoreTask)
    (hvalid : scheduleValid tasks) :
    ∀ left ∈ tasks, ∀ right ∈ tasks, left ≠ right → tasksDisjoint left right := by
  exact hvalid

theorem independent_write_symmetric (leftStart leftWidth rightStart rightWidth : Int)
    (h : independentWrite leftStart leftWidth rightStart rightWidth) :
    independentWrite rightStart rightWidth leftStart leftWidth := by
  rcases h with h | h <;> simp_all [independentWrite]

theorem partition_safe (tasks : List CoreTask) (start finish : Int)
    (hvalid : scheduleValid tasks) (hcoverage : scheduleCovers tasks start finish) :
    ∀ index, start <= index → index < finish → ∃ task ∈ tasks, taskCovers task index := by
  exact hcoverage

end LeanVerify
