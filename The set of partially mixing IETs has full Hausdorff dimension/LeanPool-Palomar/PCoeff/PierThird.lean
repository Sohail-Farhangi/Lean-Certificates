module

public import PCoeff.PierLevel

/-! # No third broad column can share the high status -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

namespace Cruise
variable (c₀ : Cruise T H x z f d R R' a K u)
include c₀

theorem third (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R) (hj : Pier.lit (height q (undo M z)) j d R)
    (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j)
    (hi' : d ≤ y i) (hj' : d ≤ y j) (hm' : d ≤ y m) :
    ¬ Pier.lit (height q (undo M z)) m d R := by
  have he := c₀.main
  have hx := he.check.entrance
  have hd := he.check.pos
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard hx.tall).1
  have hR := zero_le_one.trans c₀.large
  have ht : RowCosts q y (undo M z) d (wallRate T*u) := by
    have he' := he.check.shift
    rw [he'] at hd ⊢
    exact row_costs he.size he.solitary hx he.rate he.win.2 h hw rfl hd
  have hp := ht.third hv (h.width_iff.mp hw).1 hd hR hi hj hij hi' hj' hmi hmj hb
    ((by simpa using mul_lt_mul_of_pos_right hb hd : 2*R*(wallRate T*u)*d < d).trans_le hm')
  rw [min_eq_right hm'] at hp
  intro hl
  unfold Pier.lit at hl
  linarith only [hl,hb,mul_le_mul_of_nonneg_left hp hR]

end Cruise

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
