module

public import PCoeff.Cone

/-! # Integrability for compactly supported line averages -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


theorem loc_int {f : Space d → ℝ} (h : Continuous f) (R : ℝ)
    (hz : ∀ x, R < ‖x‖ → f x = 0) : Integrable f volume :=
  h.integrable_of_hasCompactSupport (bounded_support R hz)

theorem line_far (a x : Space d) (R : ℝ) {s : ℝ} (hs : s ≠ 0)
    (h : (R + ‖a‖) / |s| < ‖x‖) : R < ‖a + s • x‖ := by
  have hb := norm_sub_le (a+s • x) a
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hb
  linarith only [hb,(div_lt_iff₀' (abs_pos.mpr hs)).mp h]

theorem line_int {f : Space d → ℝ} (h : Continuous f) (a : Space d) (R : ℝ)
    {s : ℝ} (hs : s ≠ 0)
    (hz : ∀ x, R < ‖a+s • x‖ → f x = 0) : Integrable f volume :=
  loc_int h ((R+‖a‖)/|s|) (fun x hx ↦ hz x (line_far a x R hs hx))

theorem shift_int {f : Space d → ℝ} (h : Continuous f) (a : Space d) (R : ℝ)
    (hz : ∀ x, R < ‖x+a‖ → f x = 0) : Integrable f volume := by
  refine line_int h a R (one_ne_zero (α := ℝ)) (fun x hx ↦ hz x ?_)
  simpa only [one_smul,add_comm] using hx

end Radial

end PMix.Fixed
