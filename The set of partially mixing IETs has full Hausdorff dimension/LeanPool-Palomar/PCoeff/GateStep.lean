module

public import PCoeff.GateRound
public import PMix.GridBox

/-! # Rounding is deterministic on each good edge -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


theorem deviation (hs : Stretch B M) (x : Row k) :
    ‖snap (x ᵥ* M) - snap x ᵥ* M‖ ≤ ‖snap (x ᵥ* M) - x ᵥ* M‖ + B * ‖snap x - x‖ := by
  have he := norm_sub_le_norm_sub_add_norm_sub (snap (x ᵥ* M)) (x ᵥ* M) (snap x ᵥ* M)
  rw [norm_sub_rev (x ᵥ* M),← Matrix.sub_vecMul] at he
  exact he.trans (add_le_add le_rfl (hs.upper _))

theorem exact_step (hs : Stretch B M) (hg : LatticeAction M) (ha : a + B*a < 1)
    (hx : ¬ away a x) (hy : ¬ away a (x ᵥ* M)) :
    snap (x ᵥ* M) = snap x ᵥ* M := by
  by_contra h
  exact ha.not_ge (((grid _).sep ((hg _).mpr (grid _)) h).trans
    ((deviation hs _).trans (add_le_add (near hy)
      (mul_le_mul_of_nonneg_left (near hx) hs.pos.le))))

theorem box_step (hs : Stretch B M) (hg : LatticeAction M) (x : Row k) :
    snap (x ᵥ* M) ∈ gridBox (snap x ᵥ* M) (1+B) := by
  apply mem_gridBox ((grid _).sub ((hg _).mpr (grid _)))
  exact (deviation hs _).trans (add_le_add (err _) (mul_le_of_le_one_right hs.pos.le (err _)))

end PMix.Window.Gate
