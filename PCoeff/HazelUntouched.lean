module

public import PCoeff.MapleScreen

/-! # Jump and height are invariant while a label keeps winning -/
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
namespace Hazel
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Traverse.Bank.Trove

theorem different (h : Walk p l q) (e : Arrow (Fin k)) (he : e ∈ l) :
    e.winner ≠ e.loser := by
  induction h with
  | nil => simp at he
  | cons hh _ ih =>
    rcases List.mem_cons.mp he with rfl|hm
    · exact hh.1
    exact ih hm

theorem untouched (h : Walk p l q) (hp : p.Valid)
    (hi : ∀ e ∈ l, e.winner = i) (hw : Widths l x y) (z : Space k) :
    height q (undo l z) i = height p z i ∧ q.jump y i = p.jump x i := by
  have hl (e) (he : e ∈ l) : i ≠ e.loser := by
    rw [← hi e he]
    exact different h e he
  have ht := Wren.untouched (z:=undo l z) h hp hl
  rw [cancel h] at ht
  have hx := Wren.untouched (z:=y) h hp hl
  rw [← (h.width_iff.mp hw).2,height_jump,height_jump,Pi.neg_apply,Pi.neg_apply] at hx
  exact ⟨ht,neg_injective hx⟩

end Hazel

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
