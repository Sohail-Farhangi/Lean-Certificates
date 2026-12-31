module

public import PCoeff.DefectSplit

/-! # Bounding the distance between two successful comparisons -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable (W : Axes μ)


theorem short_difference (s t x y : ℝ) :
    error W (s-x) y ≤ error W s t + error W x (t-y) := by
  have h : W.H.move x ⁻¹' miss W (s-x) y ⊆ miss W s t ∪ miss W x (t-y) := by
    intro p hp
    by_contra hn
    simp only [mem_union,miss,mem_ofPred_eq,not_or,ne_eq,not_not] at hn
    apply hp
    rw [← W.H.add,show x+(s-x) = s by ring,hn.1,hn.2,← W.V.add,sub_add_cancel]
  rw [error,← (W.hor x).measureReal_preimage (measurable W (s-x) y).nullMeasurableSet]
  exact (measureReal_mono h).trans (measureReal_union_le _ _)

end Defect

end PMix.Fixed
