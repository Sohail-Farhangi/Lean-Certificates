module

public import PMix.Filtered

/-! # A two-lobe filter for localizing spectral mass on the scale of a block -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


theorem core_lower (f g : H) {l : ℕ} (hl : 0 < l)
    (hg : ‖g‖^2 = 2*‖f‖^2)
    (hp : ‖⟪filtered U l f,g⟫_ℂ‖ = l * ‖f‖^2) :
    ‖f‖^2 / 16 ≤ (law U f).real (core l) := by
  have h₀ := norm_inner_le_norm (𝕜:=ℂ) (filtered U l f) g
  rw [hp] at h₀
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [mul_pow,mul_pow,hg] at h₁
  rcases (sq_nonneg ‖f‖).eq_or_lt with he|ht
  · rw [← he,zero_div]; exact measureReal_nonneg
  have h₂ : (l:ℝ)^2 * ‖f‖^2 ≤ 2*‖filtered U l f‖^2 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)^2 by positivity)
  linarith only [h₂,filter_bound U l f,mul_nonneg (sq_nonneg (l:ℝ)) ht.le]

end PMix.Motion
