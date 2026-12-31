module

public import PCoeff.RayBetween

/-! # Signals at the internal coordinates of a marked return -/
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


theorem entrance (K : Return.Cut p E J) (hs : Standard p) (hz : z ∈ inlet p E) :
    z ∈ interior (cone p) := by
  obtain ⟨m,hm,rfl⟩ := hz
  exact ((strict_branch hs.1 K.left).into hm).1

theorem raw_signal (D : Port p E J h.chart.val)
    (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ inlet p E) (ha : (x,z) ∈ D.event (h.lower δ Q u)) :
    Signal h.chart.val h.w h.j u Q (undo D.start x) :=
  h.signal hk (D.left.width_iff.mp (D.widths K ha.1)).1
    (undo_inside D.left hs.1 (entrance K hs hz)) hu ha.2

theorem winner_eq (g : Anchor p) (hx : Signal h.chart.val h.w h.j u Q x)
    (hy : Signal g.chart.val g.w g.j u Q x) : h.w = g.w := by
  by_contra he
  exact (hx.wide _ (Ne.symm he)).not_ge (hy.wide _ he).le

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
