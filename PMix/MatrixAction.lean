module

public import PMix.SectionMap

/-! # Composition of projective inverse branches -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.SectionMap
variable {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}

structure PositiveColumns (A : Matrix (Fin k) (Fin k) ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  col : ∀ j, 0 < ∑ i, A i j
  det : |A.det| = 1

namespace PositiveColumns

theorem one : PositiveColumns (1 : Matrix (Fin k) (Fin k) ℝ) := by
  refine ⟨fun i j ↦ ?_,fun j ↦ ?_,by simp⟩
  · simp only [Matrix.one_apply]
    split <;> norm_num
  · simp [Matrix.one_apply]

theorem mul (hA : PositiveColumns A) (hB : PositiveColumns B) : PositiveColumns (A*B) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun t _ ↦ mul_nonneg (hA.nonneg i t) (hB.nonneg t j)
  · intro j
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul]
    obtain ⟨t, ht⟩ : ∃ t, 0 < B t j := by
      by_contra! h
      exact (hB.col j).not_ge (sum_nonpos fun t _ ↦ h t)
    exact sum_pos' (fun i _ ↦ mul_nonneg (hA.col i).le (hB.nonneg i j))
      ⟨t, mem_univ _, mul_pos (hA.col t) ht⟩
  · rw [Matrix.det_mul,abs_mul,hA.det,hB.det,mul_one]

theorem compose (hB : PositiveColumns B) {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    project A (project B x) = project (A*B) x := by
  have hp := mass_pos hB.col hx
  have he : mass A (project B x) = (mass B x)⁻¹ * mass (A*B) x := by
    simp only [project,mass,Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Pi.smul_apply, smul_eq_mul, ← mul_sum]
  rw [project,he,project,Matrix.mulVec_smul, Matrix.mulVec_mulVec,smul_smul,
    _root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  rfl

end PositiveColumns
end PMix.SectionMap
