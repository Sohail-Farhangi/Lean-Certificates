module

public import PCoeff.ShellFibre

/-! # Horizontal integral of vertical prices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


theorem integrated (Q : Patch M Y) (hg : MeasurableSet G) :
    joint L M H X Y G = ∫⁻ x, price M H Y G x ∂rays L X := by
  let _ := Q.small
  have hw : Measurable (fun z : Space k × Space k ↦ ENNReal.ofReal (weight H z.1 z.2)) :=
    (pairing_cont.measurable.pow_const k).inv.ennreal_ofReal
  rw [joint,withDensity_apply _ hg,← lintegral_indicator hg,
    lintegral_prod _ (hw.indicator hg).aemeasurable]
  exact lintegral_congr fun x ↦ (price_eq Q hg x).symm

end Shell
end PMix.Fixed
