module

public import PCoeff.RayHigh

/-! # Splitting the full countable series into the injective part and the tail -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}

variable {ρ T : ℝ}
open Real


theorem series (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k)
    (hu : u ∈ Ioo (0:ℝ) 1) (hρ : 0 < ρ)
    (hM : Exponential p E J ρ) (hT : 1 ≤ Q * Hinge.size u)
    (hδ : exp 1 * δ ≤ collar k * (Speed.length E)⁻¹) :
    (∑' D : Port p E J h.chart.val, pairedLaw p E J (D.event (h.lower δ Q u))) ≤
      pairedLaw p E J (h.pool E J δ Q u) +
        ENNReal.ofReal (2 * exp (-(ρ*(Q * Hinge.size u))) * expMass p E J ρ) := by
  have := law_one K hs
  refine le_of_tendsto ENNReal.summable.hasSum (Eventually.of_forall fun W ↦ ?_)
  let μ := pairedLaw p E J
  let f (D : Port p E J h.chart.val) := μ (D.event (h.lower δ Q u))
  let H (D : Port p E J h.chart.val) := Q * Hinge.size u < roof 1 D.block
  rw [← Finset.sum_filter_add_sum_filter_not W H f,add_comm]
  apply add_le_add
  · rw [h.pool_exact K hs hk hu]
    refine le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum (W.filter (fun D ↦ ¬H D)))
    intro D hD
    exact (h.modest_eq K hs D (le_of_not_gt (Finset.mem_filter.mp hD).2) δ).le
  have he := ENNReal.ofReal_le_ofReal (h.high_weight K hs hρ hM hT hδ (W.filter H)
    (fun _ hD ↦ (Finset.mem_filter.mp hD).2))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)] at he
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using he

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
