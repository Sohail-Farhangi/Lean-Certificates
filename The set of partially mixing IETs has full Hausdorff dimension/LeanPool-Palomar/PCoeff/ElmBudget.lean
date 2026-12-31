module

public import PCoeff.ElmPivot

/-! # Tests at and beyond the last active cut -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}


namespace Pivot
variable (P₀ : Pivot T H x z f d R u wn q M y i)
include P₀


theorem wide : 12*d ≤ y i := P₀.active.width P₀.ladder P₀.survey.pos.le

theorem valid : q.Valid := P₀.path.valid T.standard.1

theorem pos (m) : 0 < y m := (P₀.path.width_iff.mp P₀.widths).1 m

theorem cone : undo M z ∈ Suspend.cone q := undo_cone P₀.path T.standard.1
  (source_base T.cut T.standard P₀.survey.entrance.tall).1

theorem budget (h : Walk q l r) (hw : Widths l y Y) (hn : l ≠ [])
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (hl : level r Y (height r (undo l (undo M z))) j d R ≤
      level q y (height q (undo M z)) i d R) :
    Y j < cost q y (undo M z) i d R wn*d := by
  exact lt_of_not_ge fun he ↦ P₀.last h hw hn ⟨hj,(mul_le_mul_of_nonneg_right
    (P₀.ladder.mono hl) P₀.survey.pos.le).trans he⟩

end Pivot

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
