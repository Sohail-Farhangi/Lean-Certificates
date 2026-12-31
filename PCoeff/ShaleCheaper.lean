module

public import PCoeff.ShaleStable

/-! # The width upper bounds survive cheap intervening losses -/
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

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem cheaper (he : Entrance T x z) (h : Walk T.row l q) (h' : Walk q (arrows σ i W.reverse) r)
    (hi : i ∉ W) (hw : Y i ≤ y i) (hY : ∀ m, m ≠ i → Y m = y m)
    (hW : ∀ m ∈ W, y m ≤ R*d) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hc : WindowCost q y (undo l z) d t R b) (m : Fin k) :
    height r (undo (l++arrows σ i W.reverse) z) m * (Y m - R*d) ≤ R*b := by
  by_cases hm : m ∈ W
  · have h₀ := hY m (by rintro rfl; contradiction)
    rw [h₀]
    exact (mul_nonpos_of_nonneg_of_nonpos (he.ahead (h.append h') _).le
      (sub_nonpos.mpr (hW m hm))).trans (mul_nonneg hR hb)
  rw [stable T.standard.1 h hi hm h' z]
  have h₁ : Y m ≤ y m := by
    rcases eq_or_ne m i with rfl|hn
    · exact hw
    exact (hY m hn).le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub h₁ le_rfl) (he.ahead h _).le).trans
    (hc.before m)

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
