module

public import PCoeff.BasinCapture

/-! # Uniform enlargement to allow for the return chart's area -/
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


def envelope (T : Shining π) (R : ℝ) := max R (R * max R (wallRate T) * Speed.length T.L)

theorem envelope_charge {a b c D : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ a)
    (hb : b ≤ R*d) (hc : 0 ≤ c) (hs : a*d ≤ max R (wallRate T)*c)
    (hd : (Speed.length T.L)⁻¹ ≤ D) :
    a*b ≤ envelope T R*c*D := by
  have : NeZero k := T.cut.ne
  have hv := Speed.length_pos T.L
  have hh := (inv_le_iff_one_le_mul₀ hv).mp hd
  have hD := (inv_pos.mpr hv).le.trans hd
  have hm := hr.trans (le_max_left R (wallRate T))
  refine (mul_le_mul_of_nonneg_left hb ha).trans ?_
  calc
    _ = R*(a*d) := by ring
    _ ≤ R * (max R (wallRate T)*c) := mul_le_mul_of_nonneg_left hs hr
    _ ≤ R * (max R (wallRate T)*c) * (D*Speed.length T.L) :=
      le_mul_of_one_le_right (by positivity) hh
    _ = R * max R (wallRate T) * Speed.length T.L * c * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hc) hD

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
