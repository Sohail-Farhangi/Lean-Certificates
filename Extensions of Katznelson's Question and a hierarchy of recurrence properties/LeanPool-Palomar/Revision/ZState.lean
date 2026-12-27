module
public import Revision.AJModel
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! A faithful expectation on a real function algebra, and the rank bound over that algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
structure State (R : Type) [CommRing R] [Algebra ℝ R] where
  m : R →ₗ[ℝ] ℝ
  one : m 1 = 1
  pos : ∀ f : R, f ≠ 0 → 0 < m (f*f)

variable {R : Type} [CommRing R] [Algebra ℝ R]
namespace State
variable (φ : State R)

theorem nonneg (x : R) : 0 ≤ φ.m (x*x) := by
  by_cases h : x = 0
  · simp [h]
  exact (φ.pos x h).le

theorem separate {x : R} (h : φ.m (x*x) = 0) : x = 0 := by
  by_contra hx
  exact (φ.pos _ hx).ne' h

@[simp] theorem scalar (x : ℝ) : φ.m (algebraMap ℝ R x) = x := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,φ.one,smul_eq_mul,mul_one]

theorem nat (n : ℕ) : φ.m (n : R) = n := by
  simpa using φ.scalar (n:ℝ)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem diagonal (A : Matrix ι κ R) : 0 ≤ φ.m (Aᵀ * A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,map_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => φ.nonneg _

include φ in
theorem card [DecidableEq ι] (A : Matrix ι κ R) (h : A * Aᵀ = 1) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  have he : (1-Aᵀ*A)ᵀ * (1-Aᵀ*A) = 1 - Aᵀ*A := by
    rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose,
      sub_mul,one_mul,mul_sub,mul_one,Matrix.mul_assoc Aᵀ A (Aᵀ*A),
      ← Matrix.mul_assoc A Aᵀ A,h,Matrix.one_mul,sub_self,sub_zero]
  have hh := φ.diagonal (1-Aᵀ*A)
  rw [he,trace_sub,trace_one,trace_mul_comm,h,trace_one,map_sub,φ.nat,φ.nat,sub_nonneg] at hh
  exact_mod_cast hh

end State

end Katznelson.Lifting.Averaging.ZeroMean
end
