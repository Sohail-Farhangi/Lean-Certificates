module

public import PCoeff.RayWindow
public import PCoeff.GleamExclude
public import PCoeff.RayAlarm

/-! # Signals in either orientation -/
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


theorem signal (hk : 3 ≤ k) (hx : ∀ m, 0 < x m)
    (hz : z ∈ interior (cone h.chart.val)) (hu : u ∈ Ioo (0:ℝ) 1)
    (ha : (x,z) ∈ h.lower δ Q u) : Signal h.chart.val h.w h.j u Q x := by
  have hs := signal_of h.fan hk hx (face_inside h.side hz) hu ha
  cases he : h.side
  · rw [he] at hs
    exact hs
  rw [he] at hs
  exact signal_turn hs

theorem initial (hl : Walk q l h.chart.val) (hp : q.Valid) (hz : product ℝ l *ᵥ z ∈ cone q)
    (ha : (x,z) ∈ h.lower δ Q u) : Initial l h.w :=
  initial_back (excludes_walk h.fan.toLoop (face_walk _ hl) (face_valid _ hp)
    (face_rear _ hz) ha.1.2.1)

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
