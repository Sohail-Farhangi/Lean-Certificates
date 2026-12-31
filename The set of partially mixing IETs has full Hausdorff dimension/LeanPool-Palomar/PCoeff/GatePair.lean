module

public import PMix.SignGap

/-! # Quantitative strict-sign pairing for real normals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


theorem real_gap [NeZero k] (hd : 0 < δ) (hx : Direction δ x) (hv : Signed v) :
    δ * total x * ‖v‖ ≤ |x ⬝ᵥ v| := by
  obtain ⟨t,ht⟩ := hv
  have hp := abs_pos.mpr (left_ne_zero_of_mul (ht 0).ne')
  have hn : ‖v‖ ≤ ∑ i, |v i| := by
    apply bound_row (sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact fun i ↦ single_le_sum (fun j _ ↦ abs_nonneg (v j)) (mem_univ i)
  apply (mul_le_mul_of_nonneg_left hn (mul_pos hd hx.pos).le).trans
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_mul]
  apply le_trans _ (le_abs_self _)
  rw [dotProduct,mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm |t|,← abs_mul,abs_of_pos (ht i),mul_left_comm t]
  exact mul_le_mul_of_nonneg_right (hx.spread i) (ht i).le

end PMix.Window.Gate
