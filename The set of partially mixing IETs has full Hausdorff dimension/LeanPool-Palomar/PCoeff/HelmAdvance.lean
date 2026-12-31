module

public import PCoeff.HelmBroad
public import PCoeff.ShaleUseful

/-! # Exact period addition at a single induction step -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


theorem advance (h : Step q e r) (hy : ∀ i, 0 < y i) (he : y e.loser < y e.winner) :
    ∃ Y, Widths [e] y Y ∧ Y e.loser = y e.loser := by
  let Y := fun i ↦ if i = e.winner then y e.winner-y e.loser else y i
  have hw : WidthStep e y Y :=
    ⟨hy,he,ite_eq_left rfl,fun _ hn ↦ ite_eq_right hn⟩
  exact ⟨Y,⟨Y,hw,(h.width_iff.mp hw).1,rfl⟩,hw.2.2.2 _ h.1.symm⟩

theorem rise (h : Step q e r) (hq : q.Valid) (v : Space k) :
    height r (undo [e] v) e.loser = height q v e.loser + height q v e.winner := by
  have hm : Walk q [e] r := .cons h (.nil _)
  simp [undo_height hm hq,product,Pairs.apply_row,Pairs.move]

theorem jump_sum (h : Step q e r) (hq : q.Valid) (hw : Widths [e] y Y) :
    r.jump Y e.loser = q.jump y e.loser + q.jump y e.winner := by
  have hm : Walk q [e] r := .cons h (.nil _)
  have hu := (hm.width_iff.mp hw).2
  have he := rise h hq y
  have hh : undo [e] y = Y := by rw [hu,cancel' hm]
  rw [hh,height_jump,height_jump,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply] at he
  linarith only [he]

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
