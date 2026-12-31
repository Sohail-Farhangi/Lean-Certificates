module

public import PCoeff.BankControl

/-! # Transporting the loss and time through induction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem increase (l : List (Arrow (Fin k))) (h : Fin k → ℝ) (hp : ∀ i, 0 < h i) :
    h ≤ h ᵥ* product ℝ l := by
  induction l generalizing h with
  | nil => simp [product]
  | cons e l ih =>
    have hh : h ≤ h ᵥ* e.matrix ℝ := by
      intro i
      rw [Pairs.apply_row,Pairs.move]
      split
      · exact le_add_of_nonneg_right (hp _).le
      exact le_rfl
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l from rfl,← vecMul_vecMul]
    exact hh.trans (ih _ (fun i ↦ (hp i).trans_le (hh i)))

theorem Control.after (c : Control D T p x z f s) (hl : Walk p l r)
    (hw : Widths l x y) :
    Control D T r y (undo l z) (undo l f) s := by
  refine ⟨hl.valid c.valid,(hl.width_iff.mp hw).1,?_,?_,
    (add_le_add (loss_drop hl c.valid hw f s) le_rfl).trans c.loss⟩
  · rw [undo_height hl c.valid]
    exact fun i ↦ (c.positive i).trans_le (increase l _ c.positive i)
  rw [undo_height hl c.valid,← dotProduct_mulVec,cancel hl]
  exact c.short

end Bank

end Traverse
end PMix.Fixed
