module

public import PCoeff.Detail

/-! # Continuous compact kernels from two successive averages -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


def smooth (r : ℝ) (x : Space d) := ∫ u, bump r u * bump r (x+u)

theorem bump_lip {r : ℝ} (hr : 0 < r) (x y : Space d) :
    |bump r x-bump r y| ≤ (r^d * unit d)⁻¹ * (r⁻¹ * ‖x-y‖) := by
  unfold bump
  have h : 0 < r^d*unit d := mul_pos (pow_pos hr _) (unit_pos d)
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr h)]
  refine mul_le_mul_of_nonneg_left ((cone_lip _ _ _).trans_eq ?_) (inv_pos.mpr h).le
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]

variable {r s : ℝ} (hr : 0 < r)

include hr in
theorem mix_int (s : ℝ) (x : Space d) :
    Integrable (fun u ↦ bump r u*bump s (x+u)) volume := by
  refine loc_int ?_ r ?_
  · unfold bump cone; fun_prop
  exact fun u h ↦ mul_eq_zero_of_left (bump_zero hr h.le) _

include hr in
theorem smooth_pos (x : Space d) : 0 ≤ smooth r x :=
  integral_nonneg fun u ↦ mul_nonneg (bump_bounds hr u).1 (bump_bounds hr _).1

include hr in
theorem smooth_zero {x : Space d} (hx : 2*r ≤ ‖x‖) : smooth r x = 0 := by
  have h : ∀ u, bump r u*bump r (x+u) = 0 := by
    intro u
    rcases le_or_gt r ‖u‖ with hu|hu
    · rw [bump_zero hr hu,zero_mul]
    have h' := norm_sub_le (x+u) u
    rw [add_sub_cancel_right] at h'
    exact mul_eq_zero_of_right _ (bump_zero hr (by linarith))
  simp only [smooth,h,integral_zero]

include hr in
theorem smooth_lip (x y : Space d) :
    |smooth r x-smooth r y| ≤ (r^d * unit d)⁻¹ * (r⁻¹ * ‖x-y‖) := by
  let c := (r^d * unit d)⁻¹ * (r⁻¹ * ‖x-y‖)
  have h (u : Space d) :
      |bump r u*bump r (x+u)-bump r u*bump r (y+u)| ≤ bump r u*c := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (bump_bounds hr _).1]
    have hb := bump_lip hr (x+u) (y+u)
    rw [add_sub_add_right_eq_sub] at hb
    exact mul_le_mul_of_nonneg_left hb (bump_bounds hr _).1
  have hi := (mix_int hr r x).sub (mix_int hr r y)
  unfold smooth
  rw [← integral_sub (mix_int hr r x) (mix_int hr r y)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono hi.abs ((bump_int d hr).mul_const c) h).trans_eq ?_
  rw [integral_mul_const,bump_one d hr,one_mul]

include hr in
theorem smooth_cont (d : ℕ) : Continuous (smooth (d := d) r) := by
  have hC := mul_pos (inv_pos.mpr (mul_pos (pow_pos hr d) (unit_pos d))) (inv_pos.mpr hr)
  suffices h : LipschitzWith ⟨_,hC.le⟩ (smooth (d := d) r) from h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,dist_eq_norm]
  exact (smooth_lip hr x y).trans_eq (mul_assoc _ _ _).symm

end Radial

end PMix.Fixed
