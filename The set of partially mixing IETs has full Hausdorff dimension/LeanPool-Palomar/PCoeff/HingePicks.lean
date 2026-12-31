module

public import PCoeff.HingeFiber
public import PCoeff.DockExpTail

/-! # A count for large runs in terms of detection probability -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}


variable {σ T : ℝ}

theorem picks_bound (C : Return.Cut r A J) (hs : Standard r) (L : Loop p i w)
    (H : Picks r A J p i w R F G) (hG : MeasurableSet G) (hσ : 0 < σ)
    (Hσ : Exponential r A J σ) (hT : 0 < T) (hR : 0 < R) :
    (∑' D : Port r A J p, pairedLaw r A J (D.event F)) ≤
      ENNReal.ofReal (((T+R)*(pairedLaw r A J).real G + Real.exp (-(σ*T)) * expMass r A J σ) / R) := by
  have := law_one C hs
  refine le_of_tendsto (ENNReal.summable.hasSum) (Eventually.of_forall fun E ↦ ?_)
  let μ := pairedLaw r A J
  let B := E.image Port.block
  have h : ∀ D ∈ E, Port.block D ∈ B := fun D hD ↦ Finset.mem_image_of_mem _ hD
  have hx : (∑ D ∈ E, μ.real (D.event F)) * R ≤
      (T+R)*μ.real G + Real.exp (-(σ*T)) * expMass r A J σ := by
    rw [← Finset.sum_fiberwise_of_maps_to h,Finset.sum_mul]
    exact (Finset.sum_le_sum fun w _ ↦ long_fiber C hs L hR H w _
      (fun _ hD ↦ (Finset.mem_filter.mp hD).2)).trans (exp_weight C hs hG B hσ Hσ hT hR)
  have hy := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hR).mpr hx)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)] at hy
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hy

end Dock
end PMix.Fixed
