module

public import PCoeff.BayMargin

/-! # Scale and area at the entrance to a comparison -/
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

namespace Board
variable (h : Board T p i j A B C D₁ x z R s u)
include h


theorem positive : 0 < height p z ⬝ᵥ x := by
  have : NeZero k := T.cut.ne
  exact (inv_pos.mpr (Speed.length_pos T.L)).trans_le h.base

theorem frame : FrameSize p i x z (margin T R) s := by
  have : NeZero k := T.cut.ne
  have ht := Speed.length_pos T.L
  have he := (inv_le_iff_one_le_mul₀ ht).mp h.base
  rw [mul_comm] at he
  refine ⟨h.nonzero,h.short,?_,h.cap.trans (mul_le_mul_of_nonneg_right
    (outset ..) h.nonzero.le),he.trans (mul_le_mul_of_nonneg_right (fast ..) h.positive.le),
    h.unit,room ..⟩
  calc
    _ ≤ 2*k*(R*|s|) := mul_le_mul_of_nonneg_left h.cap (by positivity)
    _ = 2*k*R*|s| := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (show 2*k*R ≤ roller k R from
      (le_max_right _ _).trans (le_max_right ..)) (middle ..)) h.nonzero.le

theorem terminal (ht : |t| ≤ height p z i + height p z j) :
    |t| * x i ≤ margin T R * (height p z ⬝ᵥ x) := by
  have he := roller_two k R
  have hl := h.cap.trans (mul_le_mul_of_nonneg_right (roller_self k R) h.nonzero.le)
  have h₁ := (mul_le_mul_of_nonneg_right ht h.nonzero.le).trans
    (Wharf.row_height h.pos h.cone h.nonzero h.short h.other h.unit)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (charge ..) h.positive.le)
  simpa using envelope_charge (T:=T) (zero_le_two.trans he) (abs_nonneg _) hl zero_le_one
    (h₁.trans (by rw [mul_one]; exact he.trans (le_max_left ..))) h.base

end Board

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
