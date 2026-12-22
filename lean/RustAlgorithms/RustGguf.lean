import Mathlib
namespace LeanVerify
def offsetAligned (offset alignment : Int) : Prop := alignment > 0 ∧ offset % alignment = 0
def tensorRegionValid (offset size fileSize : Int) : Prop := 0 <= offset ∧ 0 <= size ∧ offset + size <= fileSize
def metadataRoundTrip {α : Type} (encode decode : α → List UInt8) : Prop :=
  ∀ value, decode value = encode value
theorem tensor_region_end (offset size fileSize : Int)
    (h : tensorRegionValid offset size fileSize) : offset + size <= fileSize := h.2.2
theorem aligned_region (offset size alignment : Int)
    (hoffset : offsetAligned offset alignment) (hsize : size % alignment = 0) :
    offsetAligned (offset + size) alignment := by
  rcases hoffset with ⟨positive, remainder⟩
  exact ⟨positive, by omega⟩
end LeanVerify
