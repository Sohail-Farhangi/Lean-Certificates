module

public import PCoeff.BayPosted
public import PCoeff.BayWindow

/-! # Data needed for the one-sided volume bound -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

namespace Posted
variable (h : Posted T p i j A B C D₁ x z y v s R u)
include h


theorem echo : Echo p i j C.toFinset x z y v (margin T (levy T R)) s u := by
  have hj : |s| ≤ y j := by
    rw [h.rise.same j h.rolls.rows.different.symm]
    exact h.rolls.broad
  have he := h.rise.strong h.cone h.nonzero h.rate h.rolls.high
  have h₂ : 2*R ≤ margin T (levy T R) :=
    (mul_le_mul_of_nonneg_left (show R ≤ levy T R from le_max_left ..)
      zero_le_two).trans (paired ..)
  have aux (m) (hm : 1 ≤ R*(height p v m * |s|)) :
      2 ≤ margin T (levy T R) * (height p v m * |s|) := by
    refine le_trans (b:=2*R*(height p v m * |s|)) ?_ (mul_le_mul_of_nonneg_right h₂
      (mul_nonneg (height_nn h.after _) h.nonzero.le))
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hm zero_le_two
  exact ⟨h.probe,h.after,h.rise.first,hj,aux i he.1,aux j he.2,h.rise.same,h.rise.same',
    fun _ hm ↦ h.rise.stable hm⟩

theorem flags : |position p.top z j| * |s| ≤ wallRate T*u ∧
    |position p.bottom z i| * |s| ≤ wallRate T*u := by
  have hb := mul_nonneg (zero_le_two.trans (wallRate_large T).le) h.positive.le
  refine h.rise.flags h.cone h.nonzero h.rolls.broad h.costs ?_ hb
  by_contra! hh
  linarith only [h.small,h.rolls.high,mul_le_mul_of_nonneg_left hh h.rate]

theorem board : Board T p i j A B C D₁ x z (levy T R) s u := by
  have he := (one_width h.cone h.pos h.nonzero.le h.unit h.rolls.high h.rate).trans
    (mul_le_mul_of_nonneg_right (show R ≤ levy T R from le_max_left ..) h.nonzero.le)
  have hl := h.rolls.cover h.pos h.nonzero
  have hb := mul_nonneg (zero_le_two.trans (wallRate_large T).le) h.positive.le
  obtain ⟨t,ht⟩ := h.bill
  have ha (m) (hm : m ∈ Basin.outer i j) :=
    h.rise.bill h.cone h.after h.pos' h.nonzero h.rolls.broad h.costs h.rate h.rolls.high
      (by rw [← mul_assoc]; exact h.small) hb ht hm
  have h₁ : tariff R*(wallRate T*u) ≤ levy T R*u := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) h.positive.le
  exact ⟨h.rolls.rows,h.cone,h.pos,h.tall,h.base,h.unit,h.nonzero,h.rolls.broad.trans hl,
    h.rolls.broad,he,hl.trans he,fun m hm ↦ (ha m hm).1.trans h₁,
    fun m hm hn ↦ ((ha m hm).2 hn).trans (mul_le_mul_of_nonneg_right h₁ h.nonzero.le),
    h.flags.1,h.flags.2⟩

end Posted

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
