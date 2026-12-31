module

public import PCoeff.BasinBrief

/-! # Two wide intervals, small remainder, and a bounded suspension vector -/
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


structure Slender (y v : Space k) (i j : Fin k) (d R u : ℝ) : Prop where
  different : i ≠ j
  left : d ≤ y i
  right : d ≤ y j
  cap : ∀ m, y m ≤ R*d
  narrow : ∀ m, m ≠ i → m ≠ j → y m ≤ R*u*d
  post : ∀ m, |v m| * d ≤ R

theorem Slender.remainder (hh : Slender y v i j d R u) (hd : 0 ≤ d)
    (hr : 0 ≤ R) (hu : 0 ≤ u) (hs : 2*k*R*u ≤ 1) :
    2*Cove.rest y i j ≤ d := by
  have hi := Finset.sum_erase_add _ y (Finset.mem_univ i)
  have hj := Finset.sum_erase_add _ y
    (show j ∈ Finset.univ.erase i by simp [hh.different.symm])
  have he : Cove.rest y i j = ∑ m ∈ Basin.outer i j, y m := by
    unfold Cove.rest Basin.outer
    linarith
  have h : ∑ m ∈ Basin.outer i j, y m ≤ ∑ _m ∈ Basin.outer i j, R*u*d := by
    refine Finset.sum_le_sum fun m hm ↦ hh.narrow m ?_ ?_ <;> simp [Basin.outer] at hm <;> tauto
  have hc : ((Basin.outer i j).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_univ (Basin.outer i j)).trans_eq (Fintype.card_fin _)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  rw [he]
  linarith only [h,mul_le_mul_of_nonneg_right hc (show 0 ≤ R*u*d by positivity),
    mul_le_mul_of_nonneg_right hs hd]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
