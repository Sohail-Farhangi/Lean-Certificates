module

public import PCoeff.IncidenceMix

/-! # The translated error is supported in an intersection of bands -/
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


theorem change_support (hr : 0 < r) (ht : ‖t • w‖ ≤ M) (f g : Space k →L[ℝ] ℝ)
    (hx : x ∉ box (R+M) f r ∩ band g r) :
    (hood R (x+t • w) - hood R x) * (fluct r (f x) * tent (r/2) (g x)) = 0 := by
  by_cases ha : |f x| ≤ r
  · by_cases hb : |g x| ≤ r
    · have hc : x ∉ closedBall 0 (R+M) := fun h ↦ hx ⟨⟨h,ha⟩,hb⟩
      have hn := (norm_nonneg _).trans ht
      have he : x + t • w ∉ closedBall 0 R := by
        intro he
        apply hc
        rw [mem_closedBall,dist_zero_right]
        rw [mem_closedBall,dist_zero_right] at he
        exact le_trans (by rw [add_sub_cancel_right] :
          ‖x‖ ≤ ‖x+t • w - t • w‖) ((norm_sub_le _ _).trans (add_le_add he ht))
      rw [hood_zero he,hood_zero (fun h ↦ hc (closedBall_subset_closedBall
        (le_add_of_nonneg_right hn) h)),sub_self,zero_mul]
    rw [tent_zero ((half_le_self hr.le).trans (le_of_not_ge hb)),mul_zero,mul_zero]
  rw [fluct_zero hr (le_of_not_ge ha),zero_mul,mul_zero]

theorem change_point (hr : 0 < r) (ht : |t| ≤ r) (f g : Space k →L[ℝ] ℝ)
    (w x : Space k) (R : ℝ) :
    |(hood R (x+t • w) - hood R x) * (fluct r (f x) * tent (r/2) (g x))| ≤
      r * ‖w‖ * (2/r * (2/r)) := by
  have hh := hood_lip R (x+t • w) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
  have he := tent_bound (half_pos hr) (g x)
  rw [show 1/(r/2) = 2/r by ring] at he
  rw [abs_mul,abs_mul,abs_of_nonneg (tent_nn _ _)]
  exact mul_le_mul (hh.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
    (mul_le_mul (fluct_bound hr _) he (tent_nn _ _) (by positivity))
    (mul_nonneg (abs_nonneg _) (tent_nn _ _)) (by positivity)

end Incidence

end PMix.Fixed
