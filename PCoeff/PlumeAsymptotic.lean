module

public import PCoeff.PlumeFinite

/-! # The logarithmic limit for every stabilizing normalized event -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}
namespace Plan
variable {F : ℝ → Set (Joint k)} {K : ℝ} {W : Set (Joint k)}

def Stable (P : Plan k) (K : ℝ) (F : ℝ → Set (Joint k)) (W : Set (Joint k)) :=
  ∀ a u : ℕ → ℝ, Corner atTop a u →
    ∀ᵐ y ∂volume, ∀ᶠ n in atTop, y ∈ P.pull F K (a n) (u n) ↔ y ∈ W

theorem Envelope.per (h : P.Envelope p K F) (he : P.Stable K F W) :
    PerBand (bill k (diced P.main F)) (2*K^(k-1)*content W) := by
  constructor
  · have hk := h.positive
    have hn := ceiling_nn k
    exact ⟨2*K^(k-1)*ceiling k + |2*K^(k-1)*content W|,by positivity,fun _ _ ha hu ↦
      (abs_sub _ _).trans (add_le_add_left (h.uniform ha hu) _)⟩
  intro a u hc
  have hl := Plume.limit P h.valid h.openSet (fun n ↦ P.pull F K (a n) (u n)) W
    (fun n ↦ h.measurable (a n) (u n)) (Eventually.of_forall fun n ↦
      h.applies (hc.pos n) (hc.small n)) (he a u hc)
  exact (tendsto_const_nhds.mul hl).congr fun n ↦ (P.price F h.positive (hc.pos n) (hc.small n)).symm

theorem Envelope.asymptotic (h : P.Envelope p K F) (he : P.Stable K F W) :
    Tendsto (fun u ↦ volume.real (F u) / scale k u) (𝓝[>] 0)
      (𝓝 (2*K^(k-1)*content W / Real.log 2)) := by
  refine (h.per he).enlarged.congr' ?_
  filter_upwards [unit_small] with u hu
  exact (diced_sum (i:=P.main) F (h.meas u) (fun _ ha ↦ h.finite ha hu.1) hu
    (fun y hy ↦ (h.wide u hu.1 y hy).1)).symm

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
