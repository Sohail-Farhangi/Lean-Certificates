module

public import PCoeff.DefectZip
public import PCoeff.DefectRemove

/-! # One point of a prescribed set with few horizontal commutation failures -/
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


omit [MeasurableEq X] in
theorem fubini_pick {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {A : Set (X × Y)} (hA : MeasurableSet A)
    (he : MeasurableSet E) (hu : 0 ≤ u)
    (h : ∀ y, μ.real {p | (p,y) ∈ A} ≤ u)
    (hη : 0 < η) (hl : u * ν.real univ < η * μ.real E) :
    ∃ p ∈ E, ν.real {y | (p,y) ∈ A} < η := by
  have hm : (μ.prod ν) A ≤ ENNReal.ofReal u * ν univ := by
    rw [Measure.prod_apply_symm hA,← lintegral_const]
    apply lintegral_mono
    intro y
    exact (ofReal_measureReal (μ:=μ) (s:={p | (p,y) ∈ A})).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h y))
  by_contra! hn
  have h₁ : ENNReal.ofReal η * μ E ≤ (μ.prod ν) A := by
    rw [Measure.prod_apply hA,← lintegral_indicator_const he]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]
      exact (ENNReal.ofReal_le_ofReal (hn _ hp)).trans_eq ofReal_measureReal
    rw [indicator_of_notMem hp]
    exact bot_le
  apply hl.not_ge
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hη.le,
    ENNReal.toReal_ofReal hu] using ENNReal.toReal_mono (by finiteness) (h₁.trans hm)

end Defect

end PMix.Fixed
