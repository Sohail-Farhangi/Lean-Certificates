module

public import PMix.Blade
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The linear action on alternating arrays and decomposable tests -/
@[expose] public section
noncomputable section
open Matrix Module
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {M N : Square k}

def push (M : Square k) : Blade k →ₗ[ℝ] Blade k where
  toFun z := fun i j ↦ (Mᵀ * Matrix.of z * M) i j
  map_add' x y := by
    change (Mᵀ * (Matrix.of x + Matrix.of y) * M : Square k) =
      Mᵀ * Matrix.of x * M + Mᵀ * Matrix.of y * M
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a z := by
    change (Mᵀ * (a • Matrix.of z) * M : Square k) = a • (Mᵀ * Matrix.of z * M)
    rw [Matrix.mul_smul,Matrix.smul_mul]

theorem push_cross (M : Square k) (x y : Row k) :
    push M (cross x y) = cross (x ᵥ* M) (y ᵥ* M) := by
  have hxy (a b : Row k) : Matrix.of (cross a b) = vecMulVec a b - vecMulVec b a := by
    ext i j
    simp only [cross,Matrix.of_apply,Matrix.sub_apply,vecMulVec_apply]
    ring
  change Mᵀ * Matrix.of (cross x y) * M = Matrix.of (cross (x ᵥ* M) (y ᵥ* M))
  rw [hxy,hxy,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,mul_vecMulVec,
    mulVec_transpose,mulVec_transpose,vecMulVec_mul,vecMulVec_mul]

theorem push_mul (M N : Square k) (z : Blade k) :
    push (M*N) z = push N (push M z) := by
  change (M*N)ᵀ * Matrix.of z * (M*N) = Nᵀ * (Mᵀ * Matrix.of z * M) * N
  simp only [Matrix.transpose_mul,Matrix.mul_assoc]

theorem push_one (z : Blade k) : push 1 z = z := by
  change (1 : Square k)ᵀ * Matrix.of z * 1 = Matrix.of z
  rw [transpose_one,Matrix.one_mul,Matrix.mul_one]

theorem push_inverse (h : IsUnit M) (z : Blade k) :
    push M⁻¹ (push M z) = z := by
  rw [← push_mul,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),push_one]

theorem push_inverse' (h : IsUnit M) (z : Blade k) :
    push M (push M⁻¹ z) = z := by
  rw [← push_mul,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),push_one]

def pushEquiv (h : IsUnit M) : Blade k ≃ₗ[ℝ] Blade k where
  toLinearMap := push M
  invFun := push M⁻¹
  left_inv := push_inverse h
  right_inv := push_inverse' h

def pull (M : Square k) (V : Submodule ℝ (Blade k)) := V.comap (push M)

theorem pull_mul (M N : Square k) (V : Submodule ℝ (Blade k)) :
    pull (M*N) V = pull M (pull N V) := by
  ext z
  change push (M*N) z ∈ V ↔ push N (push M z) ∈ V
  rw [push_mul]

theorem pull_one (V : Submodule ℝ (Blade k)) : pull 1 V = V := by
  ext z
  change push 1 z ∈ V ↔ z ∈ V
  rw [push_one]

end PMix.Wedge
