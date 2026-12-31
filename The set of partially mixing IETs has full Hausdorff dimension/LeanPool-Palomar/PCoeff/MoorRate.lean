module

public import PCoeff.MoorRoller

/-! # One rate for the terminal heights and the column areas -/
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


theorem Facing.enlarged (hf : Facing q y v i j d R u)
    (hy : ∀ m, 0 < y m) (hc : v ∈ cone q) (hd : 0 < d)
    (hb : (Speed.length T.L)⁻¹ ≤ height q v ⬝ᵥ y) (hA : height q v ⬝ᵥ y ≤ 1)
    (ht : |t| ≤ height q v i + height q v j) :
    |t| * y i ≤ envelope T (roller k R) * (height q v ⬝ᵥ y) := by
  have he := roller_two k R
  have hl := hf.cap₁.trans (mul_le_mul_of_nonneg_right (roller_self k R) hd.le)
  have h₁ := (mul_le_mul_of_nonneg_right ht hd.le).trans (hf.ends hy hc hA)
  simpa using envelope_charge (T:=T) (zero_le_two.trans he) (abs_nonneg _) hl zero_le_one
    (h₁.trans (by rw [mul_one]; exact he.trans (le_max_left ..))) hb

theorem lift_cost (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : a ≤ R*u)
    (hc : (Speed.length T.L)⁻¹ ≤ b) : a ≤ envelope T (roller k R) * u * b := by
  have he := roller_two k R
  have hh : (1:ℝ) ≤ roller k R * 1 := by rw [mul_one]; exact one_le_two.trans he
  simpa using envelope_charge (T:=T) (zero_le_two.trans he) ha hh hu
    (by rw [mul_one]; exact hb.trans (mul_le_mul_of_nonneg_right ((roller_self k R).trans (le_max_left ..)) hu)) hc

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
