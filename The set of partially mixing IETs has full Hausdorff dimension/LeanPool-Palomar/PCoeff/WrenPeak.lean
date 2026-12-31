module

public import PCoeff.WrenSame

/-! # The first loser receives the largest total payment -/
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

theorem peak (hp : ordered (W++[j]) v z t) (ht : 0 ≤ t) (hm : m ∈ W++[j]) :
    z m - v m ≤ z j - v j ∧ z j - v j ≤ z m - v m + t := by
  rcases List.mem_append.mp hm with hm|hm
  · exact (List.pairwise_append.mp hp).2.2 m hm j (by simp)
  rw [List.mem_singleton.mp hm]
  exact ⟨le_rfl,le_add_of_nonneg_right ht⟩

theorem switch (h : Walk p (e::l) q) (hs : fixed e.side (e::l))
    (h' : Step q e' r) (hn : e'.side ≠ e.side) : e'.loser = e.winner := by
  cases h with
  | @cons _ r' _ _ _ he hl =>
    have h₀ := he
    obtain ⟨_,A,B,U,hb,_,ht,_⟩ := h₀
    obtain ⟨_,V,_,hv⟩ := Wren.same (.cons he hl) hs ht hb
    obtain ⟨C,D,hq⟩ := h'.present
    have hh := hq.symm.trans hv
    cases he₁ : e.side <;> cases he₂ : e'.side <;>
      simp only [he₁,he₂,orient,Rows.mk.injEq,ne_eq,not_true_eq_false] at hh hn
    · exact last_eq hh.1
    · exact last_eq hh.2

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
