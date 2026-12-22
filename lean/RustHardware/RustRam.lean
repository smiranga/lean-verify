import Mathlib

namespace LeanVerify

structure Region where
  base : Int
  size : Int
  positive : 0 < size

def contains (region : Region) (address : Int) : Prop :=
  region.base <= address ∧ address < region.base + region.size

def disjoint (left right : Region) : Prop :=
  left.base + left.size <= right.base ∨ right.base + right.size <= left.base

def readSafe (region : Region) (offset width : Int) : Prop :=
  0 <= offset ∧ 0 < width ∧ offset + width <= region.size

def writeSafe (region : Region) (offset width : Int) : Prop :=
  readSafe region offset width

def alignedAddress (address alignment : Int) : Prop :=
  0 < alignment ∧ address % alignment = 0

theorem readSafe_implies_contains (region : Region) (offset width : Int)
    (h : readSafe region offset width) :
    contains region (region.base + offset) := by
  rcases h with ⟨offset_nonnegative, width_positive, offset_end⟩
  exact ⟨by omega, by omega⟩

theorem writeSafe_implies_readSafe (region : Region) (offset width : Int)
    (h : writeSafe region offset width) : readSafe region offset width := by
  exact h

theorem disjoint_symmetric (left right : Region)
    (h : disjoint left right) : disjoint right left := by
  rcases h with h | h <;> simp_all [disjoint]

theorem aligned_offset (base offset alignment : Int)
    (hbase : alignedAddress base alignment)
    (hoffset : offset % alignment = 0) :
    alignedAddress (base + offset) alignment := by
  rcases hbase with ⟨positive, remainder⟩
  exact ⟨positive, by omega⟩

theorem no_overlap_reads (left right : Region) (leftOffset rightOffset leftWidth rightWidth : Int)
    (hregions : disjoint left right)
    (hleft : readSafe left leftOffset leftWidth)
    (hright : readSafe right rightOffset rightWidth) :
    left.base + leftOffset ≠ right.base + rightOffset := by
  rcases hregions with h | h <;> rcases hleft with ⟨left_nonnegative, left_positive, left_end⟩
    <;> rcases hright with ⟨right_nonnegative, right_positive, right_end⟩ <;> omega

/-! ## Hardware I/O Ports, MMIO Alignment & DMA Ownership -/

def ioPortValid (base offset : Nat) (len : Nat) : Prop :=
  offset < len ∧ base + len ≤ 65536

theorem ioPort_within_16bit (base offset len : Nat)
    (h : ioPortValid base offset len) :
    base + offset < 65536 := by
  omega

def mmioWriteSafe (bar : Region) (offset width : Int) : Prop :=
  writeSafe bar offset width ∧ alignedAddress (bar.base + offset) width

theorem mmio_disjoint_from_ram (mmio ram : Region) (offset width : Int)
    (hdisj : disjoint mmio ram)
    (hm : mmioWriteSafe mmio offset width) :
    ¬ contains ram (mmio.base + offset) := by
  rcases hm with ⟨hw, _⟩
  have hc := readSafe_implies_contains mmio offset width hw
  rcases hc with ⟨h1, h2⟩
  rcases hdisj with hd | hd <;> intro hr <;> rcases hr with ⟨r1, r2⟩ <;> omega

inductive DmaOwner
  | cpu
  | device
  deriving DecidableEq

def cpuCanMutateDma : DmaOwner → Bool
  | .cpu => true
  | .device => false

theorem dma_device_blocks_cpu_mutation :
    cpuCanMutateDma .device = false := by
  rfl

end LeanVerify
