module

public import PCoeff.DockPiece

/-! # Uniform control of the mean visit count by detection -/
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


theorem detect_bound (C : Return.Cut r A J) (hs : Standard r) (hd : 0 < d)
    (H : Detect r A J p d F G) (hG : MeasurableSet G) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (∑' D : Port r A J p, pairedLaw r A J (D.event F)) ≤
      ENNReal.ofReal ((R*(pairedLaw r A J).real G + R⁻¹^n * moment r A J (n+1)) / toll A d) := by
  have := law_one C hs
  refine le_of_tendsto (ENNReal.summable.hasSum) (Eventually.of_forall fun E ↦ ?_)
  let μ := pairedLaw r A J
  let B := E.image Port.block
  have h : ∀ D ∈ E, Port.block D ∈ B := fun D hD ↦ Finset.mem_image_of_mem _ hD
  have hx : (∑ D ∈ E, μ.real (D.event F)) * toll A d ≤
      R*μ.real G + R⁻¹^n * moment r A J (n+1) := by
    rw [← Finset.sum_fiberwise_of_maps_to h,Finset.sum_mul]
    exact (Finset.sum_le_sum fun w _ ↦ charge_fiber C hs hd H w _
      (fun _ hD ↦ (Finset.mem_filter.mp hD).2)).trans (weight_le C hs hG B n hR)
  have hy := ENNReal.ofReal_le_ofReal ((le_div_iff₀ (toll_pos C hd)).mpr hx)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)] at hy
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hy

end Dock
end PMix.Fixed
