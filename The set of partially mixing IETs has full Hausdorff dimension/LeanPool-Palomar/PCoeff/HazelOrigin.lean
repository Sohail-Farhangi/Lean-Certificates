module

public import PCoeff.HazelTrim
public import PCoeff.HazelUntouched

/-! # Transfer to the start of the last sweep -/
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

theorem origin (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (he : Ends q i j) (z : Space k) :
    ∃ r N Y o, N <+: M ∧ Clean N i ∧ Walk p N r ∧ Widths N x Y ∧ Ends r i o ∧
      y i ≤ Y i ∧ height r (undo N z) i = height q (undo M z) i ∧
      r.jump Y i = q.jump y i := by
  obtain ⟨N,l,rfl,hc,hi⟩ := trim M i
  obtain ⟨r,Y,h₁,h₂,h₃,h₄⟩ := Maple.slice_path h hw
  have he' : ∃ o, Ends r i o := by
    cases h₃ with
    | nil => exact ⟨j,he⟩
    | @cons _ _ _ a _ ha _ =>
      rw [← hi a List.mem_cons_self]
      exact ⟨a.loser,ha.ends⟩
  obtain ⟨o,ho⟩ := he'
  obtain ⟨hh,hg⟩ := Hazel.untouched h₃ (h₁.valid hp) hi h₄ (undo N z)
  rw [← undo_append h₁ h₃] at hh
  exact ⟨r,N,Y,o,⟨l,rfl⟩,hc,h₁,h₂,ho,width_mono h₄ _,hh.symm,hg.symm⟩

end Hazel

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
