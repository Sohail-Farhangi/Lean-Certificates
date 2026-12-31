module

public import PCoeff.BeamChain

/-! # A two-sided exceptional set of linear cost -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Beam
variable {W : Axes μ} {a b d h g : ℝ} {m n : ℕ} {p : X}


def lapse (W : Axes μ) (d h : ℝ) (n : ℕ) := spoiled W d h n ∪ spoiled W (-d) h n

omit [IsFiniteMeasure μ] in
theorem measurable_lapse (W : Axes μ) (d h : ℝ) (n : ℕ) : MeasurableSet (lapse W d h n) :=
  (measurable_spoiled ..).union (measurable_spoiled ..)

theorem rate (W : Axes μ) (s h t : ℝ) (n : ℕ) :
    μ.real (lapse W |s| h n) ≤ 4*n*error W s t := by
  have h₁ := line W s h t n
  have h₂ := line W (-s) h (-t) n
  rw [symmetric] at h₂
  unfold lapse
  refine (measureReal_union_le _ _).trans ?_
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]; linarith only [h₁,h₂]
  rw [abs_of_nonpos hs,neg_neg]; linarith only [h₁,h₂]

end Beam
end Defect
end PMix.Fixed
