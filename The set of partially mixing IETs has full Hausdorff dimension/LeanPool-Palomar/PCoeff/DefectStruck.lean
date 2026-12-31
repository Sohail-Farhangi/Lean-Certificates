module

public import PCoeff.DefectSeam

/-! # The downward test at every active corner -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d M a b η : ℝ}


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem Seam.struck (S : Seam W d K) {e u : ℝ} (he : e ∈ Ioc 0 d)
    (hu : u ∈ Ico 0 e) (hy : y ∈ Ico 0 e) :
    S.put u y ∈ clash W (-e) (-e) := by
  have ha : y + -e ∈ Ico (-d) 0 :=
    ⟨by linarith only [hy.1,he.2],by linarith only [hy.2]⟩
  intro h
  have hh := congrArg (W.V.move e) h
  rw [← W.V.add,neg_add_cancel,W.V.zero,S.above e he u hu _ ⟨hy.1,hy.2.trans_le he.2⟩,
    S.along,S.below e he u hu _ ha,S.past,show y + -e + e = y by ring] at hh
  exact S.sep _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans he.2⟩ y hh.symm

end Defect

end PMix.Fixed
