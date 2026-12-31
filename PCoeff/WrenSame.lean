module

public import PCoeff.WrenOrder

/-! # An uninterrupted run preserves the winner and rotates the same labels -/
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

theorem same (h : Walk p l q)
    (hs : fixed σ l) (ht : p = orient σ (A++[i]) (B++i::W)) (hb : i ∉ B) :
    (∀ e ∈ l, e.winner = i ∧ e.loser ∈ W) ∧
      ∃ U, W.Perm U ∧ q = orient σ (A++[i]) (B++i::U) := by
  induction h generalizing W with
  | nil => exact ⟨by simp,W,List.Perm.refl _,ht⟩
  | @cons p r q e l he h ih =>
    obtain ⟨hi,U,rfl,hr⟩ := Wren.rotate he (hs e List.mem_cons_self) ht hb
    obtain ⟨ha,V,hu,hv⟩ := ih (fun m hm ↦ hs m (List.mem_cons_of_mem _ hm)) hr
    have hh : (U++[e.loser]).Perm (e.loser::U) :=
      List.perm_append_comm (l₁:=U) (l₂:=[e.loser])
    refine ⟨?_,V,hh.trans hu,hv⟩
    intro a h'
    rcases List.mem_cons.mp h' with rfl|h'
    · exact ⟨hi,by simp⟩
    exact ⟨(ha a h').1,hh.mem_iff.mpr (ha a h').2⟩

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
