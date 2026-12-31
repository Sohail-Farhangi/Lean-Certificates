module

public import PCoeff.DefectExact

/-! # Failure to commute is controlled by any parallel comparison -/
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


def clash (s t : ℝ) : Set X :=
  {p | W.V.move t (W.H.move s p) ≠ W.H.move s (W.V.move t p)}

omit [IsFiniteMeasure μ] in
theorem clash_meas (s t : ℝ) : MeasurableSet (clash W s t) :=
  (measurableSet_eq_fun ((W.ver t).measurable.comp (W.hor s).measurable)
    ((W.hor s).measurable.comp (W.ver t).measurable)).compl

theorem control (s t : ℝ) (u : ℝ) : μ.real (clash W s t) ≤ 2 * error W u t := by
  have h : clash W s t ⊆ miss W u t ∪ W.H.move s ⁻¹' miss W u t := by
    intro p hp
    by_contra hn
    rw [mem_union,mem_preimage,miss] at hn
    simp only [mem_ofPred_eq,not_or,ne_eq,not_not] at hn
    apply hp
    rw [← hn.2,← hn.1,← W.H.add,← W.H.add,add_comm]
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [(W.hor s).measureReal_preimage (measurable W _ _).nullMeasurableSet,two_mul]
  rfl

theorem control' (s t : ℝ) (u : ℝ) : μ.real (clash W s t) ≤ 2 * error W s u := by
  have h : clash W s t ⊆ miss W s u ∪ W.V.move t ⁻¹' miss W s u := by
    intro p hp
    by_contra hn
    rw [mem_union,mem_preimage,miss] at hn
    simp only [mem_ofPred_eq,not_or,ne_eq,not_not] at hn
    apply hp
    rw [hn.2,hn.1,← W.V.add,← W.V.add,add_comm]
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [(W.ver t).measureReal_preimage (measurable W _ _).nullMeasurableSet,two_mul]
  rfl

end Defect

end PMix.Fixed
