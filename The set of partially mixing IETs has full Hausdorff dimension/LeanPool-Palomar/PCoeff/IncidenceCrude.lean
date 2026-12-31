module

public import PCoeff.IncidenceHood
public import PCoeff.IncidenceFluct

/-! # Bounding compactly supported kernel integrals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}


theorem bound_integral {F : Space k → ℝ} (hm : MeasurableSet E)
    (he : volume E ≠ ∞) (h₁ : ∀ y, y ∉ E → F y = 0)
    (h₂ : ∀ y, |F y| ≤ C) :
    |∫ y, F y| ≤ C * volume.real E := by
  have hf : E.indicator F = F := by
    ext y
    by_cases hy : y ∈ E
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy,h₁ y hy]
  have ht : (∫ y, F y) = ∫ y in E, F y := by
    rw [← integral_indicator hm,hf]
  rw [ht,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const he.lt_top
    (fun y _ ↦ by rw [Real.norm_eq_abs]; exact h₂ _)

def correlation (R r : ℝ) (f g : Space k →L[ℝ] ℝ) :=
  ∫ y, hood R y * (fluct r (f y) * fluct r (g y))

theorem product_bound (hr : 0 < r) (a b : ℝ) :
    |fluct r a * fluct r b| ≤ 2/r * (2/r) := by
  rw [abs_mul]
  exact mul_le_mul (fluct_bound hr _) (fluct_bound hr _) (abs_nonneg _) (by positivity)

def crude (k : ℕ) (R M : ℝ) := 12 * R * (2*(R+M))^k

theorem correlation_crude (hr : 0 < r) (hR : 0 ≤ R)
    (hv : f v = 1) (hM : ‖v‖ ≤ M) (g : Space k →L[ℝ] ℝ) :
    |correlation R r f g| ≤ crude k R M / r := by
  refine (bound_integral (F := fun y ↦ hood R y * (fluct r (f y) * fluct r (g y)))
    (C := R*(2/r*(2/r))) (box_meas R f r) (box_fin _ _ _) ?_ ?_).trans ?_
  · intro y hy
    by_cases he : y ∈ closedBall (0 : Space k) R
    · have ha : r ≤ |f y| := le_of_not_ge fun ht ↦ hy ⟨he,ht⟩
      rw [fluct_zero hr ha,zero_mul,mul_zero]
    rw [hood_zero he,zero_mul]
  · intro y
    rw [abs_mul,abs_of_nonneg (hood_nonneg _ _)]
    exact mul_le_mul (hood_le hR _) (product_bound hr _ _) (abs_nonneg _) hR
  refine (mul_le_mul_of_nonneg_left (one_volume hr hv hM hR) (by positivity)).trans_eq ?_
  unfold crude
  field_simp
  ring

end Incidence

end PMix.Fixed
