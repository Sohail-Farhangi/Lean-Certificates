module

public import PCoeff.PierLevel

/-! # Which properties are retained while the three integer counts stay fixed -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


structure Stable (y Y v z : Space k) (d R : ℝ) : Prop where
  broad : ∀ i, d ≤ y i → d ≤ Y i
  wide : ∀ i, 6*d ≤ y i → 6*d ≤ Y i
  mark : ∀ i, lit z i d R → lit v i d R

theorem keep (hw : Widths l y Y) (hd : 0 ≤ d) (hR : 0 ≤ R) (hh : v ≤ z)
    (hle : count y v d R ≤ count Y z d R) : Stable y Y v z d R := by
  have ha := Finset.card_le_card (live_le d hw)
  have hb := Finset.card_le_card (live_le (6*d) hw)
  have hc := Finset.card_le_card (low_le hd hR hh)
  unfold count at hle
  have h₁ := Finset.eq_of_subset_of_card_le (live_le d hw) (by omega)
  have h₂ := Finset.eq_of_subset_of_card_le (live_le (6*d) hw) (by omega)
  have h₃ := Finset.eq_of_subset_of_card_le (low_le hd hR hh) (by omega)
  constructor
  · intro i hi
    have ht : i ∈ live d Y := h₁.symm ▸ (show i ∈ live d y by simp [live,hi])
    exact (Finset.mem_filter.mp ht).2
  · intro i hi
    have ht : i ∈ live (6*d) Y := h₂.symm ▸ (show i ∈ live (6*d) y by simp [live,hi])
    exact (Finset.mem_filter.mp ht).2
  intro i hi
  by_contra hn
  have ht : i ∈ low z d R := h₃.symm ▸ (show i ∈ low v d R by simp [low,hn])
  exact (Finset.mem_filter.mp ht).2 hi

theorem dwindles (hw : Widths l y Y) (hd : 0 ≤ d) (hR : 0 ≤ R) (hh : v ≤ z) :
    count Y z d R ≤ count y v d R :=
  Nat.add_le_add (Nat.add_le_add (Finset.card_le_card (live_le d hw))
    (Finset.card_le_card (live_le (6*d) hw))) (Finset.card_le_card (low_le hd hR hh))

theorem lower_level (hc : count Y z d R < count y v d R) :
    level r Y z j d R < level q y v i d R := by
  unfold level
  split_ifs <;> omega

theorem contact (hc : count Y z d R ≤ count y v d R) (ha : ¬ nearby q y v d R)
    (hb : nearby r Y z d R) : level r Y z j d R < level q y v i d R := by
  rw [level,level,ite_eq_left hb,ite_eq_right ha]
  split_ifs <;> omega

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
