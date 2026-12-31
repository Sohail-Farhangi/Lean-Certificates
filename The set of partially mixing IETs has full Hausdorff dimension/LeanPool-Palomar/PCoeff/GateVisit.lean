module

public import PCoeff.GateLimit
public import PCoeff.RayBroad

/-! # Upper bound by the expected number of terminal visits -/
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

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

namespace Site
variable (h : Site p)


def cost (u : ℝ) := volume (Axis.strip h.chart.val h.w h.zone u)

def coeff := limUnder (𝓝[>] (0:ℝ)) (fun u ↦ (h.cost u).toReal / scale k u)

theorem cost_limit (hs : Standard p) (hk : 3 ≤ k) (hf : Solitary p) :
    Tendsto (fun u ↦ (h.cost u).toReal / scale k u) (𝓝[>] 0) (𝓝 h.coeff) := by
  obtain ⟨c,hc⟩ := (h.limit hk hs hf).tends
  unfold coeff cost
  rw [show limUnder (𝓝[>] (0:ℝ)) (fun u ↦ (volume (Axis.strip h.chart.val h.w h.zone u)).toReal / scale k u) = c from hc.limUnder_eq]
  exact hc

def seen (E J : List (Arrow (Fin k))) (u : ℝ) :=
  ⋃ D : Port p E J h.chart.val, D.event (h.zone u)

theorem seen_meas (K : Return.Cut p E J) (u : ℝ) :
    MeasurableSet (h.seen E J u) :=
  MeasurableSet.iUnion fun D ↦ D.event_meas K (h.zone_event _)

theorem charged (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (hu : u ∈ Ioo (0:ℝ) 1) :
    (pairedLaw p E J).real (h.seen E J u) ≤
      (h.cost u).toReal / (normalizer p E J).toReal := by
  have hn := ENNReal.toReal_pos_iff.mpr (norm_good K hs)
  have h₀ : normalizer p E J * pairedLaw p E J (h.seen E J u) ≤ h.cost u := by
    rw [cost,Axis.strip,kac K hs hc h.chart.property (h.zone_event u) (read_gauge ..)]
    exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le
  have he := ENNReal.toReal_mono ((h.limit hk hs hf).finite u hu) h₀
  rw [ENNReal.toReal_mul,mul_comm] at he
  exact (le_div_iff₀ hn).mpr he

end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
