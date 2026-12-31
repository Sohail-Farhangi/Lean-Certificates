module

public import PCoeff.WrenOrder

/-! # Unchanged coordinates away from winners and losers -/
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

theorem uniform_width (hw : Widths l x y) (he : ∀ e ∈ l, e.winner = i) (hm : m ≠ i) :
    y m = x m := by
  induction l generalizing x with
  | nil => rw [hw.2]
  | cons e l ih =>
    obtain ⟨v,h,hv⟩ := hw
    have h' := he e List.mem_cons_self
    exact (ih hv (fun _ h₁ ↦ he _ (List.mem_cons_of_mem _ h₁))).trans
      (h.2.2.2 _ (by rwa [h']))

theorem untouched (h : Walk p l q) (hp : p.Valid)
    (hm : ∀ e ∈ l, m ≠ e.loser) :
    height q z m = height p (product ℝ l *ᵥ z) m := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he h ih =>
    rw [ih (he.valid hp) (fun _ h₁ ↦ hm _ (List.mem_cons_of_mem _ h₁)),
      show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec,
      height_step (signed he hp _),Pairs.apply_row,Pairs.move,ite_eq_right (hm e List.mem_cons_self)]

theorem quiet (h : Walk p l q) (hp : p.Valid) (hs : fixed ρ l) (hne : ρ ≠ σ) :
    wing σ q z = wing σ p (product ℝ l *ᵥ z) := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he h ih =>
    rw [ih (he.valid hp) (fun _ h₁ ↦ hs _ (List.mem_cons_of_mem _ h₁)),
      show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec]
    funext i
    have hh := flag_step (signed he hp (product ℝ l *ᵥ z)) i
    have h₁ := hs e List.mem_cons_self
    cases σ <;> cases ρ <;> simp_all [wing]

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
