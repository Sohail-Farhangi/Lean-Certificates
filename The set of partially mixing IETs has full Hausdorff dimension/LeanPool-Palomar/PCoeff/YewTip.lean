module

public import PCoeff.YewWinning

/-! # The last active descendant of a fixed earlier column -/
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

structure Tip (T : Shining π) (H : Block T.row T.L T.R 1) (x z f : Space k)
    (d R u : ℝ) (wn : ℕ → ℝ) (q : Rows (Fin k)) (M : List (Arrow (Fin k)))
    (y : Space k) (i : Fin k) : Prop where
  survey : Survey T H x z f d R u
  ladder : Scale wn
  path : Walk T.row M q
  widths : Widths M (widthMap H x) y
  active : Active q y (undo M z) i d R wn
  last : ∀ {r l Y j}, Walk q l r → Widths l y Y → l ≠ [] → i ∈ itinerary l j →
    ¬ Active r Y (undo l (undo M z)) j d R wn

namespace Tip
variable (P₀ : Tip T H x z f d R u wn q M y i)
include P₀

theorem wide : 12*d ≤ y i := P₀.active.width P₀.ladder P₀.survey.pos.le

theorem valid : q.Valid := P₀.path.valid T.standard.1

theorem pos (m) : 0 < y m := (P₀.path.width_iff.mp P₀.widths).1 m

theorem cone : undo M z ∈ Suspend.cone q := undo_cone P₀.path T.standard.1
  (source_base T.cut T.standard P₀.survey.entrance.tall).1

theorem budget (h : Walk q l r) (hw : Widths l y Y) (hn : l ≠ []) (hit : i ∈ itinerary l j)
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (hl : level r Y (height r (undo l (undo M z))) j d R ≤
      level q y (height q (undo M z)) i d R) :
    Y j < Elm.cost q y (undo M z) i d R wn*d := by
  exact lt_of_not_ge fun he ↦ P₀.last h hw hn hit ⟨hj,(mul_le_mul_of_nonneg_right
    (P₀.ladder.mono hl) P₀.survey.pos.le).trans he⟩

theorem hold (h : Walk q l r) (hw : Widths l y Y) (hn : l ≠ []) (hit : i ∈ itinerary l j)
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (hy : prior wn (level q y (height q (undo M z)) i d R)*d ≤ Y j) :
    level q y (height q (undo M z)) i d R ≤
      level r Y (height r (undo l (undo M z))) j d R := by
  exact le_of_not_gt fun he ↦ P₀.last h hw hn hit ⟨hj,(mul_le_mul_of_nonneg_right
    (P₀.ladder.previous he) P₀.survey.pos.le).trans hy⟩

theorem saved : ¬ Gain q y (undo M z) i d R := by
  rintro ⟨r,l,Y,j,h,hw,hn,hl,hy,hj,hit⟩
  apply P₀.last h hw hn hit (j:=j)
  refine ⟨hj,?_⟩
  have h₀ := mul_le_mul_of_nonneg_right (P₀.ladder.grows _ _ hl) P₀.survey.pos.le
  have h₁ := P₀.active.2
  unfold Elm.cost at h₁ ⊢
  linarith only [h₀,h₁,hy]

end Tip

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
