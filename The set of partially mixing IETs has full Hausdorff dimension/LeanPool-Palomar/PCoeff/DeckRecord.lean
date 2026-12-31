module

public import PCoeff.DeckWing

/-! # Every recorded loser retains the original winner height -/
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

namespace Deck
open RankBand Tide


theorem step_height (hs : Step p e q) (hp : p.Valid) (hc : e.matrix ℝ *ᵥ z ∈ cone p)
    (i : Fin k) : height p (e.matrix ℝ *ᵥ z) i ≤ height q z i := by
  rw [height_step (signed hs hp z),Pairs.apply_row,Pairs.move]
  split
  · exact le_add_of_nonneg_right (height_nn hc _)
  exact le_rfl

theorem record (h : Walk p l q) (hp : p.Valid) (hc : product ℝ l *ᵥ z ∈ cone p) :
    (∀ σ i, wing σ p (product ℝ l *ᵥ z) i ≤ wing σ q z i) ∧
    ∀ e ∈ l, height p (product ℝ l *ᵥ z) e.winner ≤ wing e.side q z e.loser := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he h ih =>
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hc ⊢
    obtain ⟨h₁,h₂⟩ := ih (he.valid hp) (cone_step (signed he hp _) hc)
    refine ⟨fun σ i ↦ (step_up he hp hc σ i).trans (h₁ _ _),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · refine le_trans ?_ (h₁ _ _)
      rw [add_wing he hp,ite_eq_left rfl]
      exact le_add_of_nonneg_left (wing_nn hc _ _)
    exact (step_height he hp hc _).trans (h₂ b hm)

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
