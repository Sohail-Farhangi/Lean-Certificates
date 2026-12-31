module

public import PCoeff.SubsetGap

/-! # Controlling a conditional probability by a reference density -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Rare
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
  {f g : Z → ℝ} {b a : ℝ} {V : Set Z}


theorem probability_gap (hv : 0 < ν.real Set.univ)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hl : ∀ᵐ z ∂ν, 1 ≤ f z) (hr : ∀ᵐ z ∂ν, 1 ≤ g z)
    (hb : 0 ≤ b) (h : ∀ᵐ z ∂ν, |f z-g z| ≤ b) (V : Set Z) :
    |(∫ z in V, f z ∂ν) - fraction ν g V * (∫ z, f z ∂ν)| ≤
      2*b*(∫ z, f z ∂ν) := by
  have h₀ : 0 ≤ᵐ[ν] g := hr.mono fun _ hz ↦ zero_le_one.trans hz
  have h₁ := mass_floor hf hl
  have hp := hv.trans_le h₁
  have h₂ := ratio_error hv h₁ (mass_floor hg hr)
    (integral_nonneg_of_ae (ae_restrict_of_ae h₀))
    (setIntegral_le_integral hg h₀) (gap_subset hf hg hb h V)
    (by simpa using gap_subset hf hg hb h Set.univ)
  rw [← mul_assoc,mul_div_cancel_right₀ _ hv.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ hp.le
  conv_lhs at h₃ => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at h₃
  exact h₃

end Sector
end PMix.Fixed
