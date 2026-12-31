module

public import PCoeff.BayStandard
public import PCoeff.BayProbe

/-! # Removing the sign and orientation of a successful comparison -/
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


def amount (T : Shining π) (R : ℝ) := Loch.Point.cost (margin T (levy T R))

theorem amount_pos (T : Shining π) (R : ℝ) : 0 < amount T R := by
  have h := (roller_two k (levy T R)).trans (middle T _)
  exact (zero_lt_two.trans_le h).trans_le (cost_self (one_le_two.trans h))

theorem read (hp : ¬ Order.split p) (hu : u ≤ 1)
    (hh : Posted T (face β p) i j A B C D₁ x (direct β z) y v s R u) :
    (∃ i j, Facing p x z i j |s| (levy T R) u) ∨
    (i ≠ j ∧ ∃ X, Loch.Window p i j x z X (amount T R) u) := by
  by_cases h : A ≠ [] ∨ C ≠ []
  · have hl := hh.board.window ⟨hh.positive,hu⟩ (unsplit β hp) h hh.echo
    refine .inr ⟨hh.rolls.rows.different,grade (face β p) i j C.toFinset x (direct β z)
      (margin T (levy T R)),?_⟩
    cases β
    · exact hl
    exact reflectWindow hl
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  exact .inl (standard_board hh.board)

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
