module

public import PCoeff.DefectFrame
public import PCoeff.DefectSplit

/-! # Removing the second comparison with no change of threshold -/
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


variable {W} {M : ℝ}

omit [IsFiniteMeasure μ] in
theorem symmetric (s t : ℝ) : error W (-s) (-t) = error W s t := by
  rw [error,← (W.hor s).measureReal_preimage (measurable W (-s) (-t)).nullMeasurableSet,mirror]
  rfl

theorem Frame.no_loss (F : Frame W M) (s t x y : ℝ)
    (hs : |x| ≤ M * error W x (t-y)) (hy : |y| ≤ M * error W (s-x) y)
    (hl : 18*M^3 * error W x (t-y) ≤ 1) :
    error W x (t-y) ≤ error W s t := by
  have hp : |(-x)| ≤ M * error W (-x) (-(t-y)) := by rwa [abs_neg,symmetric]
  have h := F.crossing _ _ (s-x) y hp hy
  rw [symmetric] at h
  have hi := mul_le_mul_of_nonneg_right hl (show 0 ≤ error W (s-x) y from measureReal_nonneg)
  linarith only [hi,h,split W s t x y]

end Defect

end PMix.Fixed
