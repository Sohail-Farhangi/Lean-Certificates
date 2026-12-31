module

public import PCoeff.Detail

/-! # Cancellation along a nonconstant affine line -/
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


theorem line_detail {t : ℝ} (ht : t ≠ 0) (a : Space d) :
    Integrable (fun z ↦ detail r s (a+t • z)) volume :=
  line_int ((detail_cont _ _).comp (by fun_prop)) a r ht
    fun _ hx ↦ detail_zero hr hs hsr hx.le

theorem line_outer {t : ℝ} (ht : t ≠ 0) (a : Space d) :
    Integrable (fun z ↦ outer r s (a+t • z)) volume :=
  line_int ((outer_cont _ _).comp (by fun_prop)) a r ht
    fun _ hx ↦ outer_zero hr hs hsr hx.le

omit hr hs hsr in
theorem localized (t R : ℝ) (a : Space d) :
    Integrable (fun z ↦ cone R z * detail r s (a+t • z)) volume := by
  refine loc_int ((cone_cont _).mul ((detail_cont _ _).comp (by fun_prop))) R ?_
  exact fun z hz ↦ mul_eq_zero_of_left (cone_zero hz.le) _

theorem line_cancel {t : ℝ} (ht : t ≠ 0) (R : ℝ) (a : Space d) :
    |∫ z, cone R z * detail r s (a+t • z)| ≤ r/|t| * ((|t|^d)⁻¹ * 2) := by
  let b := -(t⁻¹ • a)
  have h (z : Space d) : |(cone R z-cone R b) * detail r s (a+t • z)| ≤
      r/|t| * outer r s (a+t • z) := by
    rw [abs_mul]
    by_cases hz : r ≤ ‖a+t • z‖
    · rw [detail_zero hr hs hsr hz,outer_zero hr hs hsr hz,abs_zero,mul_zero,mul_zero]
    have he : t • (z-b) = a+t • z := by
      simp [b,smul_add,smul_inv_smul₀ ht,add_comm]
    have h' : ‖z-b‖ ≤ r/|t| := by
      rw [le_div_iff₀' (abs_pos.mpr ht),← Real.norm_eq_abs,← norm_smul,he]
      exact (not_le.mp hz).le
    exact mul_le_mul ((cone_lip R z b).trans h') (detail_abs hr hs _)
      (abs_nonneg _) (div_nonneg hr.le (abs_nonneg _))
  have hi := (localized (s := s) (r := r) t R a).sub
    ((line_detail hr hs hsr ht a).const_mul (cone R b))
  have hi' : Integrable (fun z ↦ (cone R z-cone R b) * detail r s (a+t • z)) volume := by
    simp only [sub_mul]; exact hi
  have hx := abs_integral_le_integral_abs.trans
    (integral_mono hi'.abs ((line_outer hr hs hsr ht a).const_mul (r/|t|)) h)
  simp only [sub_mul] at hx
  rw [integral_sub (localized t R a) ((line_detail hr hs hsr ht a).const_mul (cone R b)),
    integral_const_mul,integral_affine (detail r s) t a,detail_nil hr hs d,mul_zero,mul_zero,
    sub_zero,integral_const_mul,integral_affine (outer r s) t a,outer_two hr hs d] at hx
  exact hx

end Radial

end PMix.Fixed
