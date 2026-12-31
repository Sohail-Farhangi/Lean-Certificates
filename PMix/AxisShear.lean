module

public import PMix.Bend

/-! # The missing shear directions are conjugates of coordinate shears -/
@[expose] public section
noncomputable section
open Matrix PMix.Reversal
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {J S : Square k}

theorem bend_conjugate (h : Sᵀ * J * S = J) (u : Row k) (t : ℝ) :
    S * bend J u t = bend J (S *ᵥ u) t * S := by
  have he : ((S *ᵥ u) ᵥ* J) ᵥ* S = u ᵥ* J := by
    rw [← vecMul_transpose,vecMul_vecMul,vecMul_vecMul,← Matrix.mul_assoc,h]
  rw [bend,bend,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,he]

theorem bend_axis (i : Fin k) (t : ℝ) :
    bend (form ℝ k) (axis i) t = shear ℝ i t := by
  have he : vecMulVec (axis i) (axis i ᵥ* form ℝ k) = generator ℝ i := by
    rw [generator,axis,single_vecMul,one_smul]
    ext a b
    simp [vecMulVec_apply,Pi.single_apply,Matrix.mul_apply,Matrix.single_apply,eq_comm]
    split_ifs <;> simp_all
  rw [bend,he,shear]

theorem shear_axis {i j : Fin k} (h : i ≠ j) :
    shear ℝ i (form ℝ k i j) *ᵥ axis j = axis i + axis j := by
  have hs : form ℝ k i j * form ℝ k i j = 1 := by
    rcases lt_or_gt_of_ne h with ha|ha
    · rw [form_above ℝ ha,one_mul]
    · rw [form_below ℝ ha,neg_mul_neg,one_mul]
  rw [shear,add_mulVec,one_mulVec,smul_mulVec,generator,axis,axis,← mulVec_mulVec,
    mulVec_single_one,single_mulVec]
  funext a
  simp [Pi.single_apply]
  split_ifs <;> simp_all

theorem shear_sum_axis {i j : Fin k} (h : i ≠ j) (t : ℝ) :
    bend (form ℝ k) (axis i + axis j) t =
      shear ℝ i (form ℝ k i j) * shear ℝ j t * shear ℝ i (-(form ℝ k i j)) := by
  rw [← bend_axis j, bend_conjugate (shear_symplectic ℝ i (form ℝ k i j)),
    shear_axis h,Matrix.mul_assoc,shear_add,add_neg_cancel,shear_zero,Matrix.mul_one]

end PMix.Wedge
