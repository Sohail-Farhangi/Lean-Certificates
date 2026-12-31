module

public import PCoeff.RadialLaw

/-! # Polar disintegration without a choice of affine chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}


theorem cut_mono (h : U ⊆ S) (B : ℝ) : cut L U B ⊆ cut L S B :=
  fun _ hx ↦ ⟨h hx.1,hx.2⟩

theorem rays_finite (hS : volume (cut L S 1) ≠ ∞) : IsFiniteMeasure (rays L S) := by
  constructor
  rw [rays_univ]
  exact lt_top_iff_ne_top.mpr hS

theorem polar_law (hS : volume (cut L S 1) ≠ ∞) (hB : 0 < B) (hk : k ≠ 0) :
    (volume.restrict (cut L S B)).map (polar L) = (rays L S).prod (bar (B^k)) := by
  let _ := cut_finite L hS hB
  apply Measure.ext_prod
  intro U V hu hv
  have hh := radial_law L (measure_ne_top_of_subset
    (cut_mono L (Set.inter_subset_right (s:=U) (t:=S)) 1) hS) hB hk
  have ht := congrArg (fun μ : Measure ℝ ↦ μ V) hh
  rw [Measure.map_apply (power_meas L) hv,Measure.restrict_apply (hv.preimage (power_meas L)),
    Measure.smul_apply] at ht
  rw [Measure.map_apply (polar_meas L) (hu.prod hv),
    Measure.restrict_apply ((hu.prod hv).preimage (polar_meas L)),Measure.prod_prod,
    rays_apply L S hu]
  refine Eq.trans ?_ ht
  congr 1
  ext x
  change ((dir L x ∈ U ∧ power L x ∈ V) ∧ dir L x ∈ S ∧ L x ∈ Set.Ioc 0 B) ↔
      (power L x ∈ V ∧ (dir L x ∈ U ∧ dir L x ∈ S) ∧ L x ∈ Set.Ioc 0 B)
  tauto

end Sector
end PMix.Fixed
