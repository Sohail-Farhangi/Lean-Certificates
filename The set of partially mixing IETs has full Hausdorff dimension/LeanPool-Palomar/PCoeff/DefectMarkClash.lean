module

public import PCoeff.DefectMark

/-! # A commutator supports a diagnostic set -/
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

variable {R L : ℝ}


theorem mark_clash (W : Axes μ) (a b : ℝ) : Mark W (clash W a b) 4 where
  m := clash_meas W a b
  pos := by norm_num
  exits s t := by
    have h : (clash W a b \ (W.V.move t ⁻¹' clash W a b)) ⊆
        clash W a t ∪ W.V.move b ⁻¹' clash W a t := by
      rintro p ⟨hp,he⟩
      by_contra h
      simp only [mem_union,mem_preimage,clash,mem_ofPred_eq,not_or,ne_eq,not_not] at h he
      apply hp
      apply (W.V.move t).injective
      rw [← W.V.add,add_comm b t,W.V.add,h.1,h.2,← W.V.add b t,
        add_comm b t,W.V.add t b,he]
    refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans ?_)
    rw [(W.ver b).measureReal_preimage (clash_meas W a t).nullMeasurableSet]
    linarith only [control W a t s]

end Defect

end PMix.Fixed
