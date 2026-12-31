module

public import PCoeff.MistExclude
public import PCoeff.MistSlice

/-! # Exactly the clipped part of the adjacent piece is lost -/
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


theorem lower_edge (h : Cuts p r e x Y) (a d : ℝ) :
    a < position (p.winning e.side) x e.winner + d ↔
    a + stepShift p e x < position (r.losing e.side) Y e.loser + (d-Y e.winner) := by
  rw [stepShift,h.moved]
  constructor <;> intro ha <;> linarith

def reflectedCut (p : Rows (Fin k)) (e : Arrow (Fin k)) (x : Fin k → ℝ) (d : ℝ) :=
  frontPart (p.losing e.side) x e.loser (d-x e.winner)

def Copies (p : Rows (Fin k)) (e : Arrow (Fin k)) (x Y : Fin k → ℝ) (d : ℝ) (G : Set ℝ) :=
  ∀ a ∈ off e x Y, a ∈ G ↔
    position (p.winning e.side) x e.winner + d ≤ a ∧ a + stepShift p e x ∈ G

theorem copies (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w) :
    Copies p e x Y d (good p x (pole (e::l) w) (-d)) := by
  intro a ha
  have hh (hb : position (p.winning e.side) x e.winner + d ≤ a) :=
    switched_after hp (he.cuts hp hs) hs ha (s:=-d) (v:=pole (e::l) w)
      (by rwa [abs_neg,abs_of_pos hd])
  constructor
  · intro hg
    have hb := le_of_not_gt fun h' ↦ excluded he h hp hf hs hw hj hd hl ha h' hg
    exact ⟨hb,(hh hb).mp hg⟩
  exact fun h ↦ (hh h.1).mpr h.2

end Strand

end Hinge

end Prism
end PMix.Fixed
