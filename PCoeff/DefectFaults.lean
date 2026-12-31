module

public import PCoeff.DefectPick

/-! # Choose a reliable source in the reference rectangle -/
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


def horizontal (W : Axes μ) := Measurable fun q : X × ℝ ↦ W.H.move q.2 q.1

def faults (W : Axes μ) (t : ℝ) (p : X) := {r : ℝ | p ∈ clash W r t}

abbrev stripLaw := volume.restrict (Icc (-1:ℝ) 1)

omit [IsFiniteMeasure μ] in
theorem faults_meas (h : horizontal W) (t : ℝ) :
    MeasurableSet {q : X × ℝ | q.2 ∈ faults W t q.1} :=
  measurableSet_eq_fun ((W.ver t).measurable.comp h)
    (Measurable.comp h (((W.ver t).measurable.comp measurable_fst).prodMk measurable_snd))
    |>.compl

theorem fault_pick (h : horizontal W) (he : MeasurableSet E)
    (hη : 0 < η) (hl : 4*error W s t < η * μ.real E) :
    ∃ p ∈ E, stripLaw.real (faults W t p) < η := by
  have hh : stripLaw.real univ = 2 := by
    simp only [measureReal_def,stripLaw,Measure.restrict_apply_univ,Real.volume_Icc]
    norm_num
  apply fubini_pick stripLaw (faults_meas h t) he (u:=2*error W s t)
    (mul_nonneg (by norm_num) measureReal_nonneg) (fun r ↦ control W r t s) hη
  rw [hh]
  linarith only [hl]

end Defect

end PMix.Fixed
