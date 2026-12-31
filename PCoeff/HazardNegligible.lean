module

public import PCoeff.HazardBand

/-! # The discarded alarm events have zero leading coefficient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Hinge Hinge.Strand
variable {Q : ℝ}

theorem alarm_negligible (L : Fan p i j w) (hk : 3 ≤ k)
    (ho : (interior (Suspend.cone p)).Nonempty) (hQ : 0 < Q) :
    Tendsto (fun u ↦ volume.real (alarmed p i j w Q u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (alarmed_regular L hk ho hQ).enlarged
  rw [zero_div] at ht
  have hg := fan_sandwich L hk ho zero_lt_one (globe_meas p i j w) (lamp_le p i j w 1)
    (fun _ ↦ Subset.rfl)
  refine ht.congr' ?_
  filter_upwards [unit_small] with u hu
  exact (diced_sum (i:=i) (alarmed p i j w Q) (alarmed_meas ..)
    (fun a ha ↦ measure_ne_top_of_subset
      (show diced i (alarmed p i j w Q) a u ⊆ diced i (globe p i j w) a u from
        fun _ h ↦ ⟨h.1.1,h.2⟩)
      (hg.finite_diced L (by omega) ho hu.1 ha)) hu
    (fun y hy ↦ hg.span _ hu.1 y hy.1)).symm

end Hazard
end Prism
end PMix.Fixed
