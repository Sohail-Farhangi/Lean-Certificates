module

public import PCoeff.DockBalance

/-! # An inverse square-root cutoff recovers a divergent ratio -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Dock
open Return

theorem recovered {k : ℕ} (hk : 2 ≤ k) {B c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    {f : ℝ → ℝ} (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ R : ℝ, 0 < R →
      c * u^(k-2) ≤ R * f (K*u) + R⁻¹^(2*k) * B) :
    Tendsto (fun u ↦ f u / scale k u) (𝓝[>] 0) atTop := by
  have hl : Tendsto (fun u ↦ f (K*u) / scale k u) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun T ↦ ?_
    filter_upwards [h,unit_small,(small_combination T B).eventually (gt_mem_nhds hc)]
      with u hh hu he
    have hs := Real.sqrt_pos_of_pos hu.1
    have hd := hh _ (inv_pos.mpr hs)
    rw [inv_inv] at hd
    have h₁ := mul_lt_mul_of_pos_left (show T * _ + u^2 * B < c from he)
      (pow_pos hu.1 (k-2))
    rw [← balance hk T B hu.1,mul_comm _ c] at h₁
    exact (le_div_iff₀ (scale_pos k hu)).mpr
      (le_of_lt ((mul_lt_mul_iff_right₀ (inv_pos.mpr hs)).mp
        (lt_of_add_lt_add_right (h₁.trans_le hd))))
  have hx := inv_pos.mpr hK
  have h' := (hl.comp (dilate hx)).atTop_mul_pos (pow_pos hx (k-1)) (regular_scale k hx)
  refine h'.congr' ?_
  filter_upwards [(dilate hx).eventually unit_small] with u hu
  simp only [Function.comp_apply,mul_inv_cancel_left₀ hK.ne']
  rw [div_mul_div_cancel₀ (scale_pos k hu).ne']

end Dock
end PMix.Fixed
