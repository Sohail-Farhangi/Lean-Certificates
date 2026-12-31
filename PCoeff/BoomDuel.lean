module

public import PCoeff.BoomSpend

/-! # The wider-than-threshold tower survives a contest between broad terminals -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


theorem apart (hy : Independent y) (hne : i ≠ j) : y i ≠ y j := by
  intro he
  have hv := Riding.read_grid hy (vector_grid [i]) (vector_grid [j])
    (by rwa [vector_one,vector_one,dotProduct_single,dotProduct_single,mul_one,mul_one])
  rw [vector_one,vector_one] at hv
  have h₁ := congrFun hv i
  rw [Pi.single_eq_same,Pi.single_eq_of_ne hne] at h₁
  exact one_ne_zero h₁

theorem duel (hq : q.Valid) (hy : ∀ m, 0 < y m) (hy' : Independent y)
    (hv : v ∈ cone q) (hh : Ends q i j) (hne : i ≠ j) (hi : b ≤ y i) (hj : b ≤ y j) :
    ∃ e r Y, Walk q [e] r ∧ Widths [e] y Y ∧ b ≤ Y e.loser ∧
      (∑ m, Y m) + b ≤ ∑ m, y m ∧ height q v i ≤ height r (undo [e] v) e.loser := by
  rcases lt_or_gt_of_ne (apart hy' hne) with ht|ht
  · obtain ⟨e,r,h,hw,hl⟩ := hh.swap.move hq hne.symm
    rw [← hl,← hw] at ht
    obtain ⟨Y,hY,he,hs,hh'⟩ := advance_at h hq hy ht v
    refine ⟨e,r,Y,.cons h (.nil _),hY,?_,?_,?_⟩
    · rwa [he,hl]
    · rw [hl] at hs; exact (add_le_add_right hi _).trans hs
    rw [hh',hl]
    exact le_add_of_nonneg_right (height_nn hv _)
  obtain ⟨e,r,h,hw,hl⟩ := hh.move hq hne
  rw [← hl,← hw] at ht
  obtain ⟨Y,hY,he,hs,hh'⟩ := advance_at h hq hy ht v
  refine ⟨e,r,Y,.cons h (.nil _),hY,?_,?_,?_⟩
  · rwa [he,hl]
  · rw [hl] at hs; exact (add_le_add_right hj _).trans hs
  rw [hh',hw]
  exact le_add_of_nonneg_left (height_nn hv _)

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
