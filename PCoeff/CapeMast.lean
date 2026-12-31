module

public import PCoeff.CapeEnds
public import PCoeff.CapeCalm

/-! # A large terminal column with short return at a prescribed width scale -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}


def Mast (T : Shining π) (x z : Space k) (D t : ℝ) :=
  ∃ q M y i j, Walk T.row M q ∧ Widths M x y ∧ Ends q i j ∧ D < y i ∧
    |q.jump y i| ≤ k*D ∧ height q (undo M z) i ≤ t ∧
    Bank.cap k D t < (y i-D)*height q (undo M z) i

theorem mast (he : Entrance T x z) (hs : Solitary T.row) (hc : Calm T x z D t)
    (hd : 0 < D) (ht : 1 ≤ t) (hb : 0 ≤ b) (h : Walk T.row M q) (hw : Widths M x y)
    (he' : ∀ m, height q (undo M z) m * (y m-D) ≤ b)
    (ha : Bank.costFactor k * D * t + k*b < (Speed.length T.L)⁻¹) : Mast T x z D t := by
  have ha' := beginning he hd ht
  have ht' := zero_lt_one.trans_le ht
  have hh := ending (hc h hw) hd.le ht'.le hb he'
  rw [Bank.price_identity] at ha
  obtain ⟨r,l,Y,i,j,hl,hY,hi,h₀⟩ := find_high he hs hc hd ht' h hw
    (by linarith only [ha,ha',hh,mul_pos hd ht'])
  obtain ⟨hg,hg'⟩ := h₀.traits (hl.valid T.standard.1) hd ht' (hc hl hY)
  exact ⟨r,l,Y,i,j,hl,hY,hi,h₀.1,hg.le.trans
    (Bank.end_bound (hl.valid T.standard.1) hd h₀.1 hi),
    (hc hl hY).2 i h₀.1,h₀.2.trans_eq hg'⟩

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
