module

public import PCoeff.ElmBudget

/-! # The preceding scale cannot be reached at any lower level -/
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

def prior (wn : ℕ → ℝ) (n : ℕ) := if n = 0 then (12:ℝ) else wn (n-1)

theorem Scale.floor (hw : Scale wn) (n : ℕ) : 12 ≤ prior wn n := by
  unfold prior
  split
  · exact le_rfl
  exact hw.base _

theorem Scale.previous (hw : Scale wn) {n m} (h : n < m) : wn n ≤ prior wn m := by
  rw [prior,ite_eq_right (by omega : m ≠ 0)]
  exact hw.mono (by omega)

namespace Pivot
variable (P₀ : Pivot T H x z f d R u wn q M y i)
include P₀

theorem hold (h : Walk q l r) (hw : Widths l y Y) (hn : l ≠ [])
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (hy : prior wn (level q y (height q (undo M z)) i d R)*d ≤ Y j) :
    level q y (height q (undo M z)) i d R ≤
      level r Y (height r (undo l (undo M z))) j d R := by
  exact le_of_not_gt fun he ↦ P₀.last h hw hn ⟨hj,(mul_le_mul_of_nonneg_right
    (P₀.ladder.previous he) P₀.survey.pos.le).trans hy⟩

theorem saved : ¬ Saved q y (undo M z) i d R := by
  rintro ⟨r,l,Y,j,h,hw,hn,hl,hy,hj⟩
  apply P₀.last h hw hn (j:=j)
  refine ⟨hj,?_⟩
  have h₀ := mul_le_mul_of_nonneg_right (P₀.ladder.grows _ _ hl) P₀.survey.pos.le
  have h₁ := P₀.active.2
  unfold cost at h₁ ⊢
  linarith only [h₀,h₁,hy]

end Pivot

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
