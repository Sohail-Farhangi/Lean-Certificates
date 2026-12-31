module

public import PCoeff.HelmTimes

/-! # A uniform extraction price for any overlapping column with bounded scaled height from below -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


def roundsAt (R : ℝ) := ⌈R⌉₊ * (1+turns R)
def fare (R : ℝ) := Riding.Keel.price (turns R) (roundsAt R)
theorem fare_pos (R : ℝ) : 0 < fare R := by unfold fare Riding.Keel.price; positivity

theorem span_bounds (hR : 0 < R) (hd : 0 < d) (hg : 0 ≤ g)
    (hh : 1 ≤ R * (b*d)) (ht : t*d ≤ R)
    (hl : d*b ≤ t*g) (hu : g*b ≤ 1) :
    t ≤ turns R * b ∧ g + turns R * g ≤ roundsAt R*d ∧ floorAt R < g*b ∧ g ≤ R*d := by
  have hb : 0 < b :=
    pos_of_mul_pos_left (pos_of_mul_pos_right (zero_lt_one.trans_le hh) hR.le) hd.le
  have h₁ : d ≤ R*R*g := by
    linarith only [mul_le_mul_of_nonneg_right hh hd.le,
      mul_le_mul_of_nonneg_left hl (mul_nonneg hR.le hd.le),
      mul_le_mul_of_nonneg_right ht (mul_nonneg hR.le hg)]
  have h₂ : g ≤ R*d := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [hu,hh]
  refine ⟨?_,?_,?_,h₂⟩

  · apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc (turns R:ℝ)]
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (R*R))
      (mul_nonneg hb.le hd.le)))
    linarith only [mul_le_mul_of_nonneg_left hh hR.le]
  · have hlim := h₂.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil R) hd.le)
    unfold roundsAt
    push_cast
    linarith only [hlim,mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg (α:=ℝ) (turns R))]
  unfold floorAt
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hR.le hb.le)]

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
