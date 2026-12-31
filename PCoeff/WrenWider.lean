module

public import PCoeff.WrenQuiet
public import PCoeff.WrenSame

/-! # Every additional payment comes from a wider winner -/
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
namespace Wren
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

theorem paid (h : Walk p l q) (hw : Widths l x y) (ha : e ∈ l) :
    y e.loser ≤ x e.winner := by
  induction h generalizing x with
  | nil => simp at ha
  | @cons p r q a l he h ih =>
    obtain ⟨u,hu,hy⟩ := hw
    rcases List.mem_cons.mp ha with rfl|ha
    · have hh := width_mono hy e.loser
      rw [hu.2.2.2 _ he.1.symm] at hh
      exact hh.trans hu.2.1.le
    exact (ih hy ha).trans
      (width_mono (l:=[a]) (x:=x) (y:=u) ⟨u,hu,(he.width_iff.mp hu).1,rfl⟩ _)

theorem wider (h : Walk p (e::l) q) (hp : p.Valid)
    (hw : Widths (e::l) x y) (hs : fixed e.side (e::l))
    (hm : height p z m < height q (undo (e::l) z) m) :
    y m ≤ x e.winner := by
  have h₁ : ∃ a ∈ e::l, m = a.loser := by
    by_contra! hv
    have ht := untouched (z:=undo (e::l) z) h hp hv
    rw [cancel h] at ht
    exact hm.ne ht.symm
  obtain ⟨a,ha,rfl⟩ := h₁
  have hh := paid h hw ha
  have h' := h
  cases h' with
  | cons he _ =>
    obtain ⟨_,_,_,_,hb,_,ht,_⟩ := he
    rwa [((same h hs ht hb).1 _ ha).1] at hh

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
