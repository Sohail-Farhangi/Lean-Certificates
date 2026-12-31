module

public import PCoeff.MassEast

/-! # The joint section measure as a bounded change of density -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable {L} {M : Space k →ₗ[ℝ] ℝ} {X Y V : Set (Space k)}
  {m : ℝ} {T N H : Space k →ₗ[ℝ] Space k}


def joint (L M : Space k →ₗ[ℝ] ℝ) (H : Space k →ₗ[ℝ] Space k)
    (X Y : Set (Space k)) :=
  ((rays L X).prod (rays M Y)).withDensity
    fun z ↦ ENNReal.ofReal (weight H z.1 z.2)

variable (P : Patch L X) (Q : Patch M Y) (G : Positive X Y H m)

include P Q G in
theorem joint_real (h : U ⊆ X) (hu : MeasurableSet U)
    (g : V ⊆ Y) (hv : MeasurableSet V) :
    (joint L M H X Y).real (U ×ˢ V) = fullMass L M H U V := by
  let _ := P.small
  let _ := Q.small
  let _ := (P.sub h hu).small
  let _ := (Q.sub g hv).small
  have hi := weight_int (H:=H) (P.sub h hu) (Q.sub g hv) G.pos (G.sub h g).bound
  rw [measureReal_def,joint,withDensity_apply _ (hu.prod hv),← Measure.prod_restrict,
    rays_sub L h hu,rays_sub M g hv]
  refine Eq.trans ?_ (integral_prod _ hi)
  rw [integral_eq_lintegral_of_nonneg_ae _ hi.aestronglyMeasurable]
  · rfl
  filter_upwards [product_ae (P.sub h hu) (Q.sub g hv)] with z hz
  exact (weight_bound G.pos (G.bound _ (h hz.1) _ (g hz.2))).1.le

end Sector
end PMix.Fixed
