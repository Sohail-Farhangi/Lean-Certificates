module

public import PCoeff.ShellPolar

/-! # The vertical density of a measurable event -/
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


def sliceAt (G : Set (Space k × Space k)) (x : Space k) :=
  Prod.mk x ⁻¹' G

def price (M : Space k →ₗ[ℝ] ℝ) (H : Space k →ₗ[ℝ] Space k)
    (Y : Set (Space k)) (G : Set (Space k × Space k)) (x : Space k) :=
  ∫⁻ y, ENNReal.ofReal (weight H x y) ∂rays M (sliceAt G x ∩ Y)

theorem slice_meas (hg : MeasurableSet G) (x : Space k) : MeasurableSet (sliceAt G x) :=
  hg.preimage (measurable_const.prodMk measurable_id)

theorem price_eq (Q : Patch M Y) (hg : MeasurableSet G) (x : Space k) :
    price M H Y G x = ∫⁻ y, G.indicator
      (fun z ↦ ENNReal.ofReal (weight H z.1 z.2)) (x,y) ∂rays M Y := by
  rw [price,← rays_sub M inter_subset_right ((slice_meas hg x).inter Q.meas),
    ← lintegral_indicator ((slice_meas hg x).inter Q.meas)]
  apply lintegral_congr_ae
  filter_upwards [rays_ae M Q.meas] with y hy
  by_cases he : (x,y) ∈ G
  · rw [indicator_of_mem (show y ∈ sliceAt G x ∩ Y from ⟨he,hy⟩),indicator_of_mem he]
  rw [indicator_of_notMem (show y ∉ sliceAt G x ∩ Y from fun h ↦ he h.1),indicator_of_notMem he]

theorem show_price (Q : Patch M Y) (hg : MeasurableSet G) :
    Measurable (price M H Y G) := by
  let _ := Q.small
  rw [show price M H Y G = _ from funext (price_eq (H:=H) Q hg)]
  exact Measurable.lintegral_prod_right'
    (((pairing_cont.measurable.pow_const k).inv.ennreal_ofReal).indicator hg)

end Shell
end PMix.Fixed
