module

public import PCoeff.YewSwitch
public import PCoeff.YewContestLevel

/-! # Going in the opposite direction in the descendant argument -/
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

theorem reverse (h : Walk q l q) (hw : Widths l y Y) (hl : l ≠ []) (hit : i ∈ itinerary l j)
    (hj : Pier.lit (height q (undo l (undo M z))) j d R)
    (hy : 4*(prior wn (level q y (height q (undo M z)) i d R)*d) ≤ Y j)
    (he : Ends q i j) (hn : i ≠ j) (hk : Y i < Y j+d) :
    Pier.lit (height q (undo M z)) j d R ∧ 6*d ≤ Y i ∧
      |q.jump Y j| + 4*d ≤ Y j ∧ Y j < Elm.cost q y (undo M z) i d R wn*d := by
  have hc := P₀.survey
  have ha := (h.width_iff.mp hw).1 j
  have h₀ : prior wn (level q y (height q (undo M z)) i d R)*d ≤ Y j :=
    by linarith only [hy,ha]
  have h₁ := P₀.switch h hw hit hj h₀ he hn hk
  have h₂ := P₀.contest h hw hl hit hj h₀ he hn
  refine ⟨(P₀.stable h hw hl hit hj h₀).mark j hj,P₀.remains h hw hl hit hj h₀,?_,
    P₀.budget h hw hl hit hj h₂⟩
  have h₃ := (mul_le_mul_of_nonneg_right (P₀.ladder.floor _) hc.pos.le).trans h₀
  have h₄ := P₀.cannot h hw hl hit hj hy he hn
  rw [← undo_append P₀.path h] at hj h₄
  exact (Yew.winning hc hc.budget (P₀.path.append h) (widen P₀.path P₀.widths h hw) hj
    h₃ he.swap hn.symm h₁).resolve_right h₄

end Tip

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
