module

public import PMix.TilePreserve
public import PMix.TileShift

/-! # Both motions preserve the same rectangle area -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


variable [Countable K]

theorem v_area (t : ℝ) : MeasurePreserving (C.V.move t) C.area C.area := by
  refine C.preserve (C.vertical_meas t)
    (countable_range (fun d : K × K ↦ (d.1.val,d.2.val+t))) ?_
  intro p
  obtain ⟨hx,hy⟩ := C.v_jump t p
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Prod.ext rfl (sub_add_cancel _ _)⟩

theorem h_area (t : ℝ) : MeasurePreserving (C.H.move t) C.area C.area := by
  refine C.preserve (C.horizontal_meas t)
    (countable_range (fun d : K × K ↦ (d.1.val+t,d.2.val))) ?_
  intro p
  obtain ⟨hx,hy⟩ := C.h_jump t p
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Prod.ext (sub_add_cancel _ _) rfl⟩

end Rows
end Board
end PMix.Sectors
