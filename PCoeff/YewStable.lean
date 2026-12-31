module

public import PCoeff.YewTip

/-! # Stable flags along a descendant -/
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
namespace Yew
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm


namespace Tip
variable (P₀ : Tip T H x z f d R u wn q M y i)
include P₀

theorem stable (h : Walk q l r) (hw : Widths l y Y) (hn : l ≠ []) (hit : i ∈ itinerary l j)
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (hy : prior wn (level q y (height q (undo M z)) i d R)*d ≤ Y j) :
    Stable y Y (height q (undo M z)) (height r (undo l (undo M z))) d R := by
  exact keep hw P₀.survey.pos.le P₀.survey.large (height_mono h P₀.valid P₀.cone)
    (le_of_not_gt fun hl ↦ (P₀.hold h hw hn hit hj hy).not_gt (lower_level hl))

theorem remains (h : Walk q l r) (hw : Widths l y Y) (hn : l ≠ []) (hit : i ∈ itinerary l j)
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (hy : prior wn (level q y (height q (undo M z)) i d R)*d ≤ Y j) :
    6*d ≤ Y i :=
  (P₀.stable h hw hn hit hj hy).wide _ (by linarith only [P₀.wide,P₀.survey.pos])

theorem ascend (h : Walk q l r) :
    Pier.lit (height r (undo l (undo M z))) i d R :=
  brighter P₀.survey.pos.le P₀.survey.large (height_mono h P₀.valid P₀.cone i) P₀.active.1

end Tip

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
