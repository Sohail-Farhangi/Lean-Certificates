module

public import PCoeff.ShaleCompanion

/-! # A high terminal prefix pays for the entire corresponding row -/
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


open Gate.Deck

theorem parts (σ : Side) (p : Rows (Fin k)) (z : Space k) (i : Fin k) :
    height p z i = wing σ p z i + wing (Mirror.side σ) p z i := by
  rw [height_eq]
  cases σ <;> simp [wing,Mirror.side,add_comm]

theorem by_piece (hh : RowCosts p y z d b) (hm : i ≠ m) (hw : d ≤ y i) (σ : Side) :
    min (wing σ p z i) (wing σ p z m) * min (y m) d ≤ b := by
  have he := hh i m hm
  rw [min_eq_right hw,add_sub_cancel_left] at he
  cases σ
  · exact he.2
  exact he.1

theorem upper (hc : 0 ≤ c) (h : c ≤ g)
    (hR : 0 ≤ R) (hb : 0 ≤ b) (hw : g*(a-R*d) ≤ R*b) :
    c*(a-R*d) ≤ R*b := by
  rcases le_total 0 (a-R*d) with hs|hs
  · exact (mul_le_mul_of_nonneg_right h hs).trans hw
  exact (mul_nonpos_of_nonneg_of_nonpos hc hs).trans (mul_nonneg hR hb)

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
