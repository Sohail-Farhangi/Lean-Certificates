module

public import PCoeff.BoomApproach

/-! # Cost in total width of the merger of two broad terminal labels -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


theorem spend (hw : WidthStep e y Y) :
    (∑ m, Y m) + y e.loser ≤ ∑ m, y m := by
  have hm (m) : 0 ≤ y m - Y m := by
    by_cases he : m = e.winner
    · subst m
      rw [hw.2.2.1,sub_sub_cancel]
      exact (hw.1 _).le
    rw [hw.2.2.2 m he,sub_self]
  have ht := Finset.single_le_sum (f:=fun m ↦ y m-Y m) (s:=Finset.univ)
    (fun m _ ↦ hm m) (Finset.mem_univ e.winner)
  rw [hw.2.2.1,sub_sub_cancel,Finset.sum_sub_distrib] at ht
  linarith only [ht]

theorem total (hw : Widths l x y) : (∑ m, y m) ≤ ∑ m, x m :=
  Finset.sum_le_sum fun m _ ↦ Edge.width_mono hw m

theorem advance_at (h : Step q e r) (hq : q.Valid) (hy : ∀ m, 0 < y m)
    (hh : y e.loser < y e.winner) (v : Space k) :
    ∃ Y, Widths [e] y Y ∧ Y e.loser = y e.loser ∧
      (∑ m, Y m) + y e.loser ≤ ∑ m, y m ∧
      height r (undo [e] v) e.loser = height q v e.loser + height q v e.winner := by
  obtain ⟨Y,hw,he⟩ := advance h hy hh
  refine ⟨Y,hw,he,?_,rise h hq v⟩
  obtain ⟨_,hw',_,rfl⟩ := hw
  exact spend hw'

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
