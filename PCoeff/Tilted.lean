module

public import PCoeff.PolarLaw
public import PCoeff.Shade

/-! # Rewriting a tilted cut as a subgraph in polar coordinates -/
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


theorem rays_ae (hs : MeasurableSet S) : ∀ᵐ x ∂rays L S, x ∈ S := by
  rw [ae_iff]
  change rays L S Sᶜ = 0
  rw [rays_apply L S hs.compl,Set.compl_inter_self]
  simp [cut]

theorem tilted (hk : k ≠ 0) (hZ : ∀ x ∈ S, 0 < Z x ∧ (Z x)⁻¹ ≤ B) :
    polar L ⁻¹' under Z ∩ cut L S B = shade L S Z := by
  ext x
  constructor
  · rintro ⟨hx,hs,hp,_⟩
    exact ⟨hs,hp,(slice_iff L Z hk hp (hZ _ hs).1).mpr hx⟩
  rintro ⟨hs,hp,hz⟩
  obtain ⟨h₁,h₂⟩ := hZ _ hs
  refine ⟨(slice_iff L Z hk hp h₁).mp hz,hs,hp,le_trans ?_ h₂⟩
  rw [← one_div,le_div_iff₀ h₁,z_identity L Z hp.ne']
  exact hz

theorem bar_under {z : Space k} (hZ : 0 < Z z) (h : (Z z)⁻¹ ≤ B) :
    bar (B^k) (Prod.mk z ⁻¹' under Z) = ENNReal.ofReal ((Z z)⁻¹^k) := by
  rw [show Prod.mk z ⁻¹' under Z = Set.Iic ((Z z)⁻¹^k) by ext x; rfl]
  have he : Set.Iic ((Z z)⁻¹^k) ∩ Set.Ioc (0:ℝ) (B^k) = Set.Ioc 0 ((Z z)⁻¹^k) := by
    ext x
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun hx ↦ ⟨hx.2,hx.1,hx.2.trans
      (pow_le_pow_left₀ (inv_pos.mpr hZ).le h k)⟩⟩
  rw [bar,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Ioc,sub_zero]

end Sector
end PMix.Fixed
