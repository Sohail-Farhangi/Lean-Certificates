module

public import PCoeff.GlowFading
public import PCoeff.GulfLimit

/-! # An exceptional visit has vanishing normalized probability -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


def visit (h : Site p) (E J : List (Arrow (Fin k))) (N₀ : ℕ) (u : ℝ) :=
  ⋃ D : Port p E J h.chart.val, D.event (reorient h.side ⁻¹'
    shadow h.chart.val (face h.side h.chart.val) h.w h.after N₀ u)

theorem visit_limit (h : Site p) (K : Return.Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hk : 3 ≤ k) (hf : Solitary p) (N₀ : ℕ) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (visit h E J N₀ u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  have hv := fading h.chart.val hk (h.solitary hf) (h.available hs) h.layout N₀
  have ht := hv.tends.div_const (normalizer p E J).toReal
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  rw [div_right_comm _ (scale k u) (normalizer p E J).toReal]
  refine div_le_div_of_nonneg_right ?_ (scale_pos k hu).le
  have hn := ENNReal.toReal_pos_iff.mpr (norm_good K hs)
  have h₀ : normalizer p E J * pairedLaw p E J (visit h E J N₀ u) ≤
      volume (bad h.chart.val (face h.side h.chart.val) h.w h.after N₀ u) := by
    rw [bad,Axis.strip,← rotated_region h.side h.chart.val h.w (shadow_event _ h.layout N₀ u),
      kac K hs hc h.chart.property (event_oriented h.side (shadow_event _ h.layout N₀ u))
        (read_gauge ..)]
    exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le
  have he := ENNReal.toReal_mono (hv.finite u hu) h₀
  rw [ENNReal.toReal_mul,mul_comm] at he
  exact (le_div_iff₀ hn).mpr he

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
