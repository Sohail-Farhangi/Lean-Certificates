module

public import PCoeff.ShellOver

/-! # Ordinary volume expressed as an iterated integral -/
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


theorem product (hX : MeasurableSet X) (hY : MeasurableSet Y) (hg : MeasurableSet G) :
    volume (over L M H X Y G) =
      ∫⁻ x in Sector.cut L X 2, volume (Prod.mk x ⁻¹' over L M H X Y G) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (over_meas hX hY hg),
    ← lintegral_indicator (cut_meas L hX _)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Sector.cut L X 2
  · rw [indicator_of_mem hx]
  have he : Prod.mk x ⁻¹' over L M H X Y G = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hx (over_cut (x:=x) (y:=y) hy)
  rw [indicator_of_notMem hx,he,measure_empty]

end Shell
end PMix.Fixed
