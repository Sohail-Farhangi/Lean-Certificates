module

public import PCoeff.WardRule

/-! # Endpoints for a single reverse move -/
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


theorem win_pre (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    tip (p.winning e.side) x e.winner = ∑ m, x m := by
  have h := he.cuts hp hs
  rw [tip,h.length]
  linarith only [h.win_tail,hs.2.2.1]

theorem win_post (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    tip (q.winning e.side) Y e.winner = ∑ m, Y m := by
  have h := he.cuts hp hs
  rw [tip,h.win,h.win_tail]

theorem lose_pre (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    tip (p.losing e.side) x e.loser = ∑ m, x m := by
  have h := he.cuts hp hs
  rw [tip,h.lose_tail,h.length]

theorem linked (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    tip (q.losing e.side) Y e.winner = position (q.losing e.side) Y e.loser := by
  have h := he.cuts hp hs
  rw [tip,h.lose _ he.1,h.moved]

theorem grow (hs : WidthStep e x Y) : Y e.loser ≤ x e.winner := by
  rw [hs.2.2.2 _ (fun he ↦ hs.2.1.ne (congrArg x he))]
  exact hs.2.1.le

end Strand

end Hinge

end Prism
end PMix.Fixed
