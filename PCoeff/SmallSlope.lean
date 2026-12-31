module

public import PCoeff.LineCancel

/-! # The small-slope estimate without cancellation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
include hr hs hsr


omit hr hs hsr in
theorem cone_total (d : ℕ) (R : ℝ) : 0 ≤ ∫ z : Space d, cone R z :=
  integral_nonneg (cone_nn _)

omit hsr in
theorem line_crude (R t : ℝ) (a : Space d) :
    |∫ z, cone R z * detail r s (a+t • z)| ≤
      ((s^d * unit d)⁻¹ + (r^d * unit d)⁻¹) * (∫ z : Space d, cone R z) := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (localized t R a).abs
    ((cone_int R).const_mul _) ?_)
  intro z
  dsimp only
  rw [abs_mul,abs_of_nonneg (cone_nn _ _),mul_comm (cone R z)]
  exact mul_le_mul_of_nonneg_right ((detail_abs hr hs _).trans
    (add_le_add (bump_bounds hs _).2 (bump_bounds hr _).2)) (cone_nn _ _)

theorem line_empty {R t : ℝ} {a : Space d} (h : r + |t| * R ≤ ‖a‖) :
    (∫ z, cone R z * detail r s (a+t • z)) = 0 := by
  have hf : ∀ z, cone R z * detail r s (a+t • z) = 0 := by
    intro z
    rcases le_or_gt R ‖z‖ with hz | hz
    · exact mul_eq_zero_of_left (cone_zero hz) _
    have hn := norm_sub_le (a+t • z) (t • z)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hn
    exact mul_eq_zero_of_right _
      (detail_zero hr hs hsr (by linarith only [h,hn,mul_le_mul_of_nonneg_left hz.le (abs_nonneg t)]))
  simp only [hf,integral_zero]

end Radial

end PMix.Fixed
