module

public import PCoeff.GateFading
public import PCoeff.GateConvergence

/-! # Regularity cuts preserve every terminal coefficient under solitude -/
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



theorem Site.full_signal (h : Site p) (hs : Standard p) (hk : 3 ≤ k) (hf : Solitary p) :
    h.FullSignal := by
  intro δ Q hδ hQ
  have hg := h.solitary hf
  have ho := h.available hs
  have ht := (h.cost_limit hs hk hf).sub
    (fading h.chart.val hk hg ho h.layout hδ hQ).tends
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [unit_small] with u hu
  have hsub : Axis.strip (face h.side h.chart.val) h.w
      (regular h.chart.val (face h.side h.chart.val) h.w h.after δ Q) u ⊆
      Axis.strip (face h.side h.chart.val) h.w
        (Axis.key (face h.side h.chart.val) h.w h.after) u :=
    fun _ ha ↦ ⟨ha.1,⟨⟨ha.2.1.1.1,ha.2.1.2⟩,ha.2.2⟩⟩
  rw [excluded,measureReal_sdiff hsub
    (region_meas _ _ (regular_event h.chart.val h.layout δ Q u))
    ((Axis.key_limit hk hg ho h.layout).finite u hu)]
  simp only [Measure.real,Site.cost,Site.lowerVol,Axis.strip,Site.zone,Site.lower,
    rotated_region _ _ _ (Axis.key_event h.layout _),
    rotated_region _ _ _ (regular_event h.chart.val h.layout δ Q u)]
  ring

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
