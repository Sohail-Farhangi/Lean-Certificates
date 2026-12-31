module

public import PCoeff.MoorFacing

/-! # A long remainder supplies a one-letter relation -/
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


theorem Facing.letter (hq : q.Valid) (hc : v ∈ cone q)
    (hd : 0 < d)
    (hf : Facing q y v i j d R u) (hm : m ∈ Basin.outer i j)
    (hw : d ≤ 2*k*y m) :
    |v m| * d ≤ 2*k*R*u := by
  have h₁ := interior_bound hq hc hf.top hf.bottom hm
  have ht := mul_le_mul_of_nonneg_left (hf.cost m hm) (show 0 ≤ 2*(k:ℝ) by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ hd.le,
    mul_le_mul_of_nonneg_left hw (height_nn hc m)]

theorem large_letter (hij : i ≠ j) (hd : 0 < d)
    (hh : d < 2*Cove.rest y i j) : ∃ m ∈ Basin.outer i j, d ≤ 2*k*y m := by
  by_contra! he
  have hi := Finset.sum_erase_add _ y (Finset.mem_univ i)
  have hj := Finset.sum_erase_add _ y
    (show j ∈ Finset.univ.erase i by simp [hij.symm])
  have hv : Cove.rest y i j = ∑ m ∈ Basin.outer i j, y m := by
    unfold Cove.rest Basin.outer
    linarith
  have hc : ((Basin.outer i j).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_univ (Basin.outer i j)).trans_eq (Fintype.card_fin _)
  have h : ∑ m ∈ Basin.outer i j, 2*(k:ℝ)*y m ≤ ∑ _m ∈ Basin.outer i j, d :=
    Finset.sum_le_sum fun m hm ↦ (he m hm).le
  rw [← Finset.mul_sum,← hv,Finset.sum_const,nsmul_eq_mul] at h
  have hk : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  linarith only [h,mul_le_mul_of_nonneg_right hc hd.le,mul_lt_mul_of_pos_left hh hk]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
