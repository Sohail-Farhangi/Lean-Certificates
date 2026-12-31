module

public import PCoeff.DefectFaults

/-! # Translating the exceptional horizontal set into the coordinates of a column -/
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


def excluded (G : Set ℝ) (a c b s : ℝ) :=
  Box.collar b s ∪ ((fun r ↦ r + (c-a)) ⁻¹' (G ∩ Icc (-1:ℝ) 1))

theorem excluded_finite (G : Set ℝ) (a c b s : ℝ) :
    volume (excluded G a c b s) ≠ ∞ := by
  refine (measure_union_lt_top (Box.collar_finite _ _).lt_top ?_).ne
  rw [measure_preimage_add_right]
  exact (measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Icc])

theorem excluded_bound (G : Set ℝ) (a c b s : ℝ) :
    volume.real (excluded G a c b s) ≤ 2*|s| + stripLaw.real G := by
  refine (measureReal_union_le _ _).trans (add_le_add (Box.collar_bound _ _) ?_)
  rw [measureReal_def,measure_preimage_add_right,measureReal_def,
    stripLaw,Measure.restrict_apply' measurableSet_Icc]

theorem outside {G : Set ℝ} {c r : ℝ} (h : r ∉ excluded G a c b s)
    (hr : r ∈ Ico 0 b) (ha : a ∈ Ico 0 1) (hc : c+r ∈ Ico 0 1) :
    r+s ∈ Ico 0 b ∧ c+r-a ∉ G := by
  refine ⟨Box.inside hr (fun e ↦ h (Or.inl e)),fun hg ↦ h (Or.inr ?_)⟩
  change r+(c-a) ∈ G ∩ _
  rw [show r+(c-a) = c+r-a by ring]
  exact ⟨hg,by constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]⟩

end Defect

end PMix.Fixed
