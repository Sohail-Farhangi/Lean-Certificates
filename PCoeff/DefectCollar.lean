module

public import PCoeff.DefectBox

/-! # A one-dimensional boundary allowance -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Box
variable {W : Axes μ} (B : Box W)


def collar (a s : ℝ) := Ico (0:ℝ) |s| ∪ Ico (a-|s|) a

theorem inside {a : ℝ} (h : x ∈ Ico 0 a) (h' : x ∉ collar a s) : x+s ∈ Ico 0 a := by
  have h₁ : |s| ≤ x := not_lt.mp fun e ↦ h' (Or.inl ⟨h.1,e⟩)
  have h₂ : x < a-|s| := lt_of_not_ge fun e ↦ h' (Or.inr ⟨e,h.2⟩)
  exact ⟨by linarith [neg_le_abs s],by linarith [le_abs_self s]⟩

theorem collar_bound (a s : ℝ) : volume.real (collar a s) ≤ 2*|s| := by
  refine (measureReal_union_le _ _).trans ?_
  simp only [measureReal_def,Real.volume_Ico,sub_zero,sub_sub_cancel,ENNReal.toReal_ofReal (abs_nonneg _)]
  exact (two_mul _).symm.le

theorem collar_finite (a s : ℝ) : volume (collar a s) ≠ ∞ := by
  unfold collar
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨by simp [Real.volume_Ico],by simp [Real.volume_Ico]⟩) |>.ne

end Box

end Defect

end PMix.Fixed
