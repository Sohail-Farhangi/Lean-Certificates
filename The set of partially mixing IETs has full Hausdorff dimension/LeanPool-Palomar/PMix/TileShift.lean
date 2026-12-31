module

public import PMix.SeamFlows
public import PMix.SuspensionJump

/-! # Displacements in planar coordinates -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem abscissa_jump {p q : C.Points} {s : ℝ}
    (h : q.val.1.val.2 - (p.val.1.val.2 + s) ∈ K) :
    (C.read q).1 - (C.read p).1 - s ∈ K := by
  change B.L q.val.1.val.1 + q.val.1.val.2 - (B.L p.val.1.val.1 + p.val.1.val.2) - s ∈ K
  convert K.add_mem (K.sub_mem (B.kL q.val.1.val.1) (B.kL p.val.1.val.1)) h using 1
  ring

theorem v_jump (t : ℝ) (p : C.Points) :
    (C.read (C.V.move t p)).1 - (C.read p).1 ∈ K ∧
    (C.read (C.V.move t p)).2 - (C.read p).2 - t ∈ K := by
  unfold V
  rw [RoofMap.realize_time]
  constructor
  · have hx := RoofMap.base_jump (R := C.upMap) (f := fun q ↦ q.val.2) C.up_jump t p
    change (C.read (C.upMap.move t p)).1 - (C.read p).1 ∈ K
    simpa only [sub_zero] using C.abscissa_jump (p := p) (q := C.upMap.move t p)
      (s := 0) (by rw [add_zero]; exact hx)
  rw [← sub_add_eq_sub_sub]
  exact RoofMap.time_jump (R := C.upMap) (fun q ↦ B.kr q.val.1) t p

theorem h_jump (t : ℝ) (p : C.Points) :
    (C.read (C.H.move t p)).1 - (C.read p).1 - t ∈ K ∧
    (C.read (C.H.move t p)).2 - (C.read p).2 ∈ K := by
  unfold H
  rw [RoofMap.realize_time]
  constructor
  · apply C.abscissa_jump
    exact RoofMap.time_jump (R := B.acrossMap) (fun q ↦ B.kw q.val.1) t (C.swap.symm p)
  exact RoofMap.base_jump (R := B.acrossMap) (f := fun q ↦ q.val.2) B.across_jump t
    (C.swap.symm p)

end Rows
end Board
end PMix.Sectors
