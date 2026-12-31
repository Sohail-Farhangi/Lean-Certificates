module

public import PCoeff.Blur

/-! # An explicit bound at the initial smoothing radius -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


theorem smooth_upper (hr : 0 < r) (x : Space d) :
    smooth r x ≤ (r^d * unit d)⁻¹ := by
  unfold smooth
  refine (integral_mono (mix_int hr r x) ((bump_int d hr).mul_const ((r^d * unit d)⁻¹))
    (fun u ↦ mul_le_mul_of_nonneg_left (bump_bounds hr _).2 (bump_bounds hr u).1)).trans_eq ?_
  rw [integral_mul_const,bump_one d hr,one_mul]

theorem blur_zero (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (x z : Space d) :
    (blur P y u 1 x z)^2 ≤ ((unit d)⁻¹)^2 := by
  have h : blur P y u 1 x z ≤ ((1:ℝ)^d * unit d)⁻¹ :=
    P.upper (fun _ ↦ smooth_upper zero_lt_one _)
  rw [one_pow,one_mul] at h
  exact pow_le_pow_left₀ (P.pos (fun _ ↦ smooth_pos zero_lt_one _)) h _

end Radial

end PMix.Fixed
