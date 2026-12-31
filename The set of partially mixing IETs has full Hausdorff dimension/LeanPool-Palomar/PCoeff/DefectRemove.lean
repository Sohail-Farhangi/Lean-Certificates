module

public import PCoeff.DefectShort

/-! # No loss from a small recentering at a singular seam -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d a b M : ℝ} (S : Seam W d K)


theorem remove_auxiliary (F : Frame W M) (S : Seam W d K)
    (hd : 0 < d) (hk : 0 ≤ K) (hM : 2*K/d ≤ M)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hl : 18*M^3*error W x (t-y) ≤ 1) :
    error W x (t-y) ≤ error W s t :=
  F.no_loss s t x y
    ((S.short_h hd hk hx _).trans (mul_le_mul_of_nonneg_right hM measureReal_nonneg))
    ((S.short_v hd hk hy _).trans (mul_le_mul_of_nonneg_right hM measureReal_nonneg)) hl

/-- The weak form needed from centrality is a single close
comparison at this scale. No rate for the displacement is required. -/
def Nearby (W : Axes μ) (d M t : ℝ) :=
  ∃ x y : ℝ, |x| ≤ d ∧ |y| ≤ d ∧ 18*M^3*error W x (t-y) ≤ 1

end Defect

end PMix.Fixed
