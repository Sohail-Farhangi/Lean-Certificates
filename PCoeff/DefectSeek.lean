module

public import PCoeff.DefectCount

/-! # Measuring agreement from the right endpoint -/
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

def seek (s t : ℝ) := W.H.move (-(max s 0)) ⁻¹' (miss W s t)ᶜ

omit [IsFiniteMeasure μ] in
theorem seek_meas (s t : ℝ) : MeasurableSet (seek W s t) :=
  (measurable W s t).compl.preimage (W.hor _).measurable

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem seek_iff {q : X} : q ∈ seek W s t ↔
    W.V.move t (W.H.move (-(max s 0)) q) = W.H.move (-(max (-s) 0)) q := by
  have he : -(max s 0) + s = -(max (-s) 0) := by
    rcases le_total s 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  simp only [seek,miss,Set.mem_preimage,Set.mem_compl_iff,Set.mem_ofPred_eq,not_ne_iff,
    ← W.H.add,he,eq_comm]

theorem seek_mass (h : μ.real Set.univ = 1) (s t : ℝ) :
    μ.real (seek W s t) = 1 - error W s t := by
  rw [seek,(W.hor _).measureReal_preimage (measurable W _ _).compl.nullMeasurableSet,
    measureReal_compl (measurable W _ _),h,error]

end Defect

end PMix.Fixed
