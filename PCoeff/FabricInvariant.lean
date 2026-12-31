module

public import PCoeff.FabricPlane
public import PCoeff.FabricShifts
public import PMix.SuspensionJump

/-! # The two motions preserve planar area -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

theorem abscissa_jump {p q : B.Points} {s : ℝ}
    (h : q.val.1.val.2 - (p.val.1.val.2 + s) ∈ B.field) :
    (B.read q).1 - (B.read p).1 - s ∈ B.field := by
  change B.L q.val.1.val.1 + q.val.1.val.2 - (B.L p.val.1.val.1 + p.val.1.val.2) - s ∈ B.field
  convert B.field.add_mem (B.field.sub_mem (B.kL q.val.1.val.1) (B.kL p.val.1.val.1)) h using 1
  ring

theorem v_jump (t : ℝ) (p : B.Points) :
    (B.read (B.V.move t p)).1 - (B.read p).1 ∈ B.field ∧
    (B.read (B.V.move t p)).2 - (B.read p).2 - t ∈ B.field := by
  unfold V
  rw [RoofMap.realize_time]
  constructor
  · have hx := RoofMap.base_jump (R := B.upMap) (f := fun q ↦ q.val.2) B.up_jump t p
    change (B.read (B.upMap.move t p)).1 - (B.read p).1 ∈ B.field
    simpa only [sub_zero] using B.abscissa_jump (p := p) (q := B.upMap.move t p)
      (s := 0) (by rw [add_zero]; exact hx)
  rw [← sub_add_eq_sub_sub]
  exact RoofMap.time_jump (R := B.upMap) (fun q ↦ B.kr q.val.1) t p

theorem h_jump (t : ℝ) (p : B.Points) :
    (B.read (B.H.move t p)).1 - (B.read p).1 - t ∈ B.field ∧
    (B.read (B.H.move t p)).2 - (B.read p).2 ∈ B.field := by
  unfold H
  rw [RoofMap.realize_time]
  constructor
  · apply B.abscissa_jump
    exact RoofMap.time_jump (R := B.acrossMap) (fun q ↦ B.kw q.val.1) t (B.swap.symm p)
  exact RoofMap.base_jump (R := B.acrossMap) (f := fun q ↦ q.val.2) B.across_jump t
    (B.swap.symm p)

theorem v_area (t : ℝ) : MeasurePreserving (B.V.move t) B.area B.area := by
  have := B.countable
  refine B.preserve (B.vertical_meas t)
    (countable_range (fun d : B.field × B.field ↦ (d.1.val,d.2.val+t))) ?_
  intro p
  obtain ⟨hx,hy⟩ := B.v_jump t p
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Prod.ext rfl (sub_add_cancel _ _)⟩

theorem h_area (t : ℝ) : MeasurePreserving (B.H.move t) B.area B.area := by
  have := B.countable
  refine B.preserve (B.horizontal_meas t)
    (countable_range (fun d : B.field × B.field ↦ (d.1.val+t,d.2.val))) ?_
  intro p
  obtain ⟨hx,hy⟩ := B.h_jump t p
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Prod.ext (sub_add_cancel _ _) rfl⟩


end Sheet

end Fabric

end PMix.Fixed
