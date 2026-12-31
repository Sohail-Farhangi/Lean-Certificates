module

public import PCoeff.PierBeaten

/-! # Every marked win advances or yields a comparison with controlled stock -/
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

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

namespace Cruise
variable (c₀ : Cruise T H x z f d R R' a K u)
include c₀

theorem winning (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 12*d ≤ y i)
    (hk : (K+3*(2*(k:ℝ)+1))*d ≤ y i)
    (he : Ends q i m) (hm : i ≠ m) (hm' : y m < y i) :
    (widthMap H x,z) ∈ rare T (floorAt R') (fare R') u ∨ Saved q y (undo M z) i d R := by
  have h₀ := h.valid T.standard.1
  have hp := c₀.main.check.pos
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends h₀ he
  rcases le_or_gt (|q.jump y i| + d) (y i) with hc|hc
  · exact .inl (c₀.lap h hw (Cliff.terminal hq) hi hk hc)
  rw [Helm.gap h₀ hq (h.width_iff.mp hw).1] at hc
  obtain ⟨C,j,V,rfl,hne,_,hj,ht,hV⟩ := c₀.find h hw hi
    (by linarith only [hp,hl]) (U:=[]) (C:=W) hq (by linarith only [hp,hl,hc])
  right
  rcases lt_or_ge (y j + spanLen V y) (y i) with hh|hh
  · exact c₀.clears hb h hw hi hl hq hne hj ht hV hc hh
  exact c₀.beaten h hw hi hl hq hne hj ht hV he hm hm' hh

end Cruise

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
