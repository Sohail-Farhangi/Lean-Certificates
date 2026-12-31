module

public import PMix.Spokes

/-! # Parameter addition, inverse and conjugation for rank-one shears -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {J : Square k}

theorem bend_zero (J : Square k) (u : Row k) : bend J u 0 = 1 := by simp [bend]

theorem bend_add (h : Jᵀ = -J) (u : Row k) (t s : ℝ) :
    bend J u t * bend J u s = bend J u (t+s) := by
  have hz : (u ᵥ* J) ⬝ᵥ u = 0 := pair_diag h u
  have hz' : vecMulVec u (0 : Row k) = 0 := by ext; simp
  simp only [bend,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,vecMulVec_mul_vecMulVec,hz,zero_smul,hz',
    smul_zero,add_zero,add_smul]
  ac_rfl

theorem bend_unit (h : Jᵀ = -J) (u : Row k) (t : ℝ) : IsUnit (bend J u t) :=
  ⟨⟨bend J u t,bend J u (-t),by rw [bend_add h,add_neg_cancel,bend_zero],
    by rw [bend_add h,neg_add_cancel,bend_zero]⟩,rfl⟩

theorem bend_inv (h : Jᵀ = -J) (u : Row k) (t : ℝ) :
    (bend J u t)⁻¹ = bend J u (-t) :=
  Matrix.inv_eq_right_inv (by rw [bend_add h,add_neg_cancel,bend_zero])

theorem bend_pow (h : Jᵀ = -J) (u : Row k) (t : ℝ) (n : ℕ) :
    (bend J u t)^n = bend J u (n*t) := by
  induction n with
  | zero => simp [bend_zero]
  | succ n ih => rw [pow_succ,ih,bend_add h,Nat.cast_succ,add_mul,one_mul]

end PMix.Wedge
