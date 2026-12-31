module

public import PCoeff.MoorResult
public import PCoeff.BasinBanded

/-! # Charging a third interval with no lower height bound -/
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

theorem RowCosts.third (hh : RowCosts p y z d b) (hc : z ∈ cone p)
    (hy : ∀ m, 0 < y m) (hd : 0 < d) (hR : 0 ≤ R)
    (hl : 1 ≤ R*(height p z i*d)) (hl' : 1 ≤ R*(height p z j*d))
    (hij : i ≠ j) (hi : d ≤ y i) (hj : d ≤ y j)
    (hm : m ≠ i) (hm' : m ≠ j) (hb : 2*R*b < 1) : 2*R*b*d < y m → height p z m * min (y m) d ≤ 2*b := by
  intro ht
  let a := min (y m) d
  have ha : 0 < a := lt_min (hy m) hd
  have h' : 2*R*b*d < a := lt_min ht (by simpa using mul_lt_mul_of_pos_right hb hd)
  have hg (o) (h₀ : 1 ≤ R*(height p z o*d)) : 2*b < height p z o*a := by
    by_contra! h
    linarith only [h',mul_le_mul_of_nonneg_right h₀ ha.le,
      mul_le_mul_of_nonneg_right h (mul_nonneg hR hd.le)]
  have h₁ := hh i j hij
  have h₂ := hh m i hm
  have h₃ := hh m j hm'
  rw [min_eq_right hi,min_eq_right hj,add_sub_cancel_right] at h₁
  rw [min_eq_right hi,add_sub_cancel_right] at h₂
  rw [min_eq_right hj,add_sub_cancel_right] at h₃
  exact h₁.three h₂ h₃ (min_le_right ..) hc ha.le (hg _ hl) (hg _ hl')


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
