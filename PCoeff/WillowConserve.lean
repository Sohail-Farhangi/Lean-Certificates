module

public import PCoeff.WillowStage

/-! # Preservation when neither cardinality drops -/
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
namespace Willow
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

structure Holds (D t : ℝ) (x y v z : Space k) : Prop where
  width : ∀ i, D < x i → D < y i
  short : ∀ i, v i ≤ t → z i ≤ t

theorem conserve (hw : y ≤ x) (hv : v ≤ z) (D t : ℝ) :
    count D t y z < count D t x v ∨ count D t y z = count D t x v ∧ Holds D t x y v z := by
  have h₁ : broad D y ⊆ broad D x := by
    intro i hi
    simp only [broad,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi.trans_le (hw i)
  have h₂ : low t z ⊆ low t v := by
    intro i hi
    simp only [low,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact (hv i).trans hi
  by_cases h : count D t y z < count D t x v
  · exact .inl h
  have ha := Finset.card_le_card h₁
  have hb := Finset.card_le_card h₂
  unfold count at h
  have he := Finset.eq_of_subset_of_card_le h₁ (by omega)
  have hf := Finset.eq_of_subset_of_card_le h₂ (by omega)
  right
  refine ⟨by unfold count; rw [he,hf],?_⟩
  constructor
  · intro i hi
    exact (Finset.mem_filter.mp (show i ∈ broad D y by rw [he]; simp [broad,hi])).2
  intro i hi
  exact (Finset.mem_filter.mp (show i ∈ low t z by rw [hf]; simp [low,hi])).2

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
