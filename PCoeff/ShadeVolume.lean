module

public import PCoeff.Tilted

/-! # The inverse-power density formula for the volume of a tilted cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable (Z : Space k →ₗ[ℝ] ℝ) {x : Space k}


theorem shade_volume (hk : k ≠ 0) (hS : MeasurableSet S)
    (hf : volume (cut L S 1) ≠ ∞) (hB : 0 < B)
    (hZ : ∀ x ∈ S, 0 < Z x ∧ (Z x)⁻¹ ≤ B) :
    volume (shade L S Z) = ∫⁻ x, ENNReal.ofReal (((Z x)^k)⁻¹) ∂rays L S := by
  rw [← tilted L Z hk hZ,← Measure.restrict_apply ((under_meas Z).preimage (polar_meas L)),
    ← Measure.map_apply (polar_meas L) (under_meas Z),polar_law L hf hB hk,
    Measure.prod_apply (under_meas Z)]
  apply lintegral_congr_ae
  filter_upwards [rays_ae L hS] with x hx
  rw [bar_under Z (hZ x hx).1 (hZ x hx).2,inv_pow]

theorem shade_real (hk : k ≠ 0) (hS : MeasurableSet S)
    (hf : volume (cut L S 1) ≠ ∞) (hB : 0 < B)
    (hZ : ∀ x ∈ S, 0 < Z x ∧ (Z x)⁻¹ ≤ B) :
    volume.real (shade L S Z) = ∫ x, ((Z x)^k)⁻¹ ∂rays L S := by
  rw [measureReal_def,shade_volume L Z hk hS hf hB hZ,
    integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)]
  filter_upwards [rays_ae L hS] with x hx
  exact (inv_pos.mpr (pow_pos (hZ x hx).1 k)).le

theorem rays_sub (h : U ⊆ S) (hu : MeasurableSet U) :
    (rays L S).restrict U = rays L U := by
  ext V hv
  rw [Measure.restrict_apply hv,rays_apply L S (hv.inter hu),rays_apply L U hv,
    Set.inter_assoc,Set.inter_eq_self_of_subset_left h]

end Sector
end PMix.Fixed
