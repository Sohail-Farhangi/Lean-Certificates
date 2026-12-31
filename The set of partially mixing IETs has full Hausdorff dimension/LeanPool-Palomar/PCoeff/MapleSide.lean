module

public import PCoeff.WillowCarry
public import PCoeff.WrenTotal
public import PCoeff.WrenWider

/-! # A strictly increasing wing identifies the winning side -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

theorem paid_side (h : Walk p (e::l) q) (hp : p.Valid) (hs : Wren.fixed e.side (e::l))
    (hv : z ∈ cone p)
    (hm : wing σ p z m < wing σ q (undo (e::l) z) m) :
    e.side = σ ∧ wing σ q (undo (e::l) z) m - wing σ p z m ≤
      height q (undo (e::l) z) m - height p z m := by
  constructor
  · by_contra hne
    have he := Wren.quiet (z:=undo (e::l) z) h hp hs hne
    rw [cancel h] at he
    exact hm.ne (congrFun he.symm m)
  have hb := Deck.record (z:=undo (e::l) z) h hp (by rwa [cancel h])
  rw [cancel h] at hb
  rw [Cliff.parts σ q,Cliff.parts σ p]
  linarith only [hb.1 (Mirror.side σ) m]

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
