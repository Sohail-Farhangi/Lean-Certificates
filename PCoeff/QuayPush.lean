module

public import PCoeff.BayPost

/-! # The exact data needed from a single win -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


structure Push (p q : Rows (Fin k)) (i j : Fin k) (x z y v : Space k) (d : ℝ) : Prop where
  different : i ≠ j
  first : d ≤ y i
  same : ∀ m, m ≠ i → y m = x m
  high : Suspend.up q v j = Suspend.up p z j
  low : dn q v i = dn p z i
  gain : height q v j = height p z j + height p z i
  constant : height q v i = height p z i
  increased : ∀ m, height p z m ≤ height q v m

theorem push (hp : p.Valid) (hs : Step p ⟨.top,i,j⟩ q)
    (hw : d ≤ y i) (hh : ∀ m, m ≠ i → y m = x m)
    (hz : z ∈ cone p) (he : (⟨.top,i,j⟩ : Arrow (Fin k)).matrix ℝ *ᵥ v = z) :
    Push p q i j x z y v d := by
  subst z
  have hi : i ≠ j := hs.1
  have hc := signed hs hp v
  refine ⟨hi,hw,hh,?_,?_,?_,?_,Deck.step_height hs hp hz⟩
  · simp [flag_step hc]
  · simp [flag_step hc,hi]
  · simp [height_step hc,Pairs.apply_row,Pairs.move]
  simp [height_step hc,Pairs.apply_row,Pairs.move,hi]

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
