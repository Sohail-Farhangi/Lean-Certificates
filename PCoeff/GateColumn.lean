module

public import PMix.Stretch
public import PMix.RowCollapse

/-! # Column inverse estimates from the row stretch bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


theorem inverse_col (hu : IsUnit M) (hs : Stretch B M) (v : Row k) :
    ‖v‖ ≤ k * B * ‖M *ᵥ v‖ := by
  have hp := hs.pos
  apply bound_row (by positivity)
  intro i
  let y := axis i ᵥ* M⁻¹
  have hy : y ᵥ* M = axis i := redo_vec _ hu
  have he : y ⬝ᵥ (M *ᵥ v) = v i := by rw [Matrix.dotProduct_mulVec,hy,axis_dot]
  have hn : ‖y‖ ≤ B := by
    have ht := hs.lower y
    rw [hy] at ht
    exact ht.trans (mul_le_of_le_one_right hp.le
      ((norm_total (axis_simple _).1).trans_eq (axis_simple _).2))
  rw [← he,mul_assoc,dotProduct]
  apply bound_sum
  intro j
  rw [abs_mul]
  exact mul_le_mul ((abs_entry _ _).trans hn) (abs_entry _ _) (abs_nonneg _) hp.le

end PMix.Window.Gate
