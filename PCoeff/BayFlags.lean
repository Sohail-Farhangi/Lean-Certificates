module

public import PCoeff.BayFixed

/-! # Two inexpensive prefixes forced by the rotation -/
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

namespace Rise
variable (h : Rise p i j A B C D₁ x z y v d)
include h


theorem flags (hc : z ∈ cone p) (hd : 0 < d) (hj : d ≤ x j)
    (hh : RowCosts p y v d b) (ht : 2*b < height p z i*d) (hb : 0 ≤ b) :
    |position p.top z j| * d ≤ b ∧ |position p.bottom z i| * d ≤ b := by
  have hj' : d ≤ y j := by rwa [h.same j h.rows.different.symm]
  have h₁ := hh i j h.rows.different
  rw [min_eq_right h.first,min_eq_right hj',add_sub_cancel_right,PairCost,
    min_mul_of_nonneg _ _ hd.le,min_mul_of_nonneg _ _ hd.le,h.low,h.high] at h₁
  simp only [min_le_iff] at h₁
  have he : height p z i ≤ dn p v j := by
    have hx := h.gain
    rw [height_eq,height_eq p z j,h.high] at hx
    linarith only [hc.2 j,hx]
  have h₂ := h₁.2.resolve_right (by
    linarith only [mul_le_mul_of_nonneg_right he hd.le,ht,hb])
  have h₃ := h.constant
  rw [height_eq,h.low] at h₃
  have h₄ := h₁.1.resolve_left (by linarith only [h₂,ht,congrArg (· * d) h₃])
  change |Suspend.up p z j| * d ≤ b ∧ _
  rw [abs_of_nonneg (hc.1 j),← abs_neg (position p.bottom z i)]
  change _ ∧ |dn p z i| * d ≤ b
  rw [abs_of_nonneg (hc.2 i)]
  exact ⟨h₄,h₂⟩

theorem strong (hc : z ∈ cone p) (hd : 0 < d) (hR : 0 ≤ R)
    (hi : 1 ≤ R * (height p z i * d)) :
    1 ≤ R * (height p v i * d) ∧ 1 ≤ R * (height p v j * d) := by
  rw [h.constant,h.gain]
  exact ⟨hi,hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (height_nn hc j)) hd.le) hR)⟩

theorem third (hc : z ∈ cone p) (hv : v ∈ cone p) (hy : ∀ m, 0 < y m) (hd : 0 < d)
    (hj : d ≤ x j) (hh : RowCosts p y v d b) (hR : 0 ≤ R)
    (hi : 1 ≤ R * (height p z i * d)) (hb : 2*R*b < 1)
    (hm : m ∈ Basin.outer i j) (hl : 2*R*b*d < x m) :
    height p v m * min (x m) d ≤ 2*b := by
  have he := h.strong hc hd hR hi
  simp [Basin.outer] at hm
  have hj' : d ≤ y j := by rwa [h.same j h.rows.different.symm]
  have ht := hh.third hv hy hd hR he.1 he.2 h.rows.different h.first hj' hm.2 hm.1 hb
  rw [h.same m hm.2] at ht
  exact ht hl

end Rise

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
