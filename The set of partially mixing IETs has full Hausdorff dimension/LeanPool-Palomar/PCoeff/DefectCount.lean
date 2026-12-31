module

public import PMix.SectorMotion
public import Mathlib.MeasureTheory.Measure.Real

/-! # Counting the errors of two permutation comparisons -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}


omit [MeasurableEq X] in
theorem cover (hf : MeasurableSet F)
    (h : E ∪ F ⊆ G ∪ (E ∩ F)) :
    μ.real E + μ.real F ≤ μ.real G + 2 * μ.real (E ∩ F) := by
  rw [← measureReal_union_add_inter hf]
  have ht := (measureReal_mono (μ:=μ) h).trans (measureReal_union_le _ _)
  linarith only [ht]

structure Axes (μ : Measure X) where
  H : Motion X
  V : Motion X
  hor : ∀ s, MeasurePreserving (H.move s) μ μ
  ver : ∀ t, MeasurePreserving (V.move t) μ μ

variable (W : Axes μ)

def miss (s t : ℝ) : Set X := {p | W.H.move s p ≠ W.V.move t p}

def error (s t : ℝ) := μ.real (miss W s t)

omit [IsFiniteMeasure μ] in
theorem measurable (s t : ℝ) : MeasurableSet (miss W s t) :=
  (measurableSet_eq_fun (W.hor s).measurable (W.ver t).measurable).compl


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem mirror (s t : ℝ) : W.H.move s ⁻¹' miss W (-s) (-t) = miss W s t := by
  ext p
  change (W.H.move (-s) (W.H.move s p) ≠ W.V.move (-t) (W.H.move s p)) ↔ _
  rw [← W.H.add,add_neg_cancel,W.H.zero,W.V.neg,Ne,Equiv.eq_symm_apply]
  exact ne_comm

end Defect

end PMix.Fixed
