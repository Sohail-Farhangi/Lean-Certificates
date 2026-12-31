module

public import PCoeff.MoorThird

/-! # From the pin inequalities to the full cost of a third column -/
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


def tariff (R : ℝ) := 2+2*R^2+3*R

theorem tariff_nn (hR : 0 ≤ R) : 0 ≤ tariff R := by
  unfold tariff; positivity

theorem third_cost (hR : 0 ≤ R) (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : t*d ≤ R)
    (h₁ : (c-t)*a ≤ b) (h₂ : c*(a-R*d) ≤ R*b)
    (h₃ : 2*R*b*d < a → c*min a d ≤ 2*b) : c*a ≤ tariff R*b := by
  unfold tariff
  have hp : 0 ≤ R*b := by positivity
  have he : 0 ≤ R^2*b := by positivity
  rcases le_or_gt a (2*R*b*d) with h|h
  · linarith only [hb,hp,h₁,mul_le_mul_of_nonneg_left h ht,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*R*b by positivity)]
  have hu := h₃ h
  rcases le_total a d with hh|hh
  · rw [min_eq_left hh] at hu
    linarith only [he,hp,hu]
  rw [min_eq_right hh] at hu
  linarith only [hb,he,h₂,mul_le_mul_of_nonneg_left hu hR]

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
