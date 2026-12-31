module

public import PMix.CleanSection

/-! # Common cone of the pulled-back roofs -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Roof
variable {n : ℕ}

theorem ratio (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : Fin (n+1) → ℝ, (∀ i, 0 < r i) →
      ∀ i, (r ᵥ* product ℝ (positiveWord n)) i ≤ K * (r ᵥ* product ℝ (positiveWord n)) 0 := by
  let M := product ℝ (positiveWord n)
  let f (a : Fin (n+1) × Fin (n+1)) := M a.1 a.2 / M a.1 0
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  have hk (i j : Fin (n+1)) : M i j ≤ K * M i 0 :=
    (div_le_iff₀ (positiveWord_pos n i 0)).mp (hK (Set.mem_range_self (f := f) (i,j)))
  refine ⟨K,lt_of_lt_of_le (div_pos (positiveWord_pos n 0 0) (positiveWord_pos n 0 0))
      (hK (Set.mem_range_self (f := f) (0,0))),?_⟩
  intro r hr i
  simp only [vecMul,dotProduct,Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  simpa only [M,mul_left_comm] using mul_le_mul_of_nonneg_left (hk j i) (hr j).le

theorem pull {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hA : SectionMap.PositiveColumns A)
    {r : Fin (n+1) → ℝ} (hr : ∀ i, 0 < r i) (i) :
    0 < (r ᵥ* A) i := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < A j i := by
    by_contra! h
    exact (hA.col i).not_ge (sum_nonpos fun j _ ↦ h j)
  exact sum_pos' (fun j _ ↦ mul_nonneg (hr j).le (hA.nonneg j i))
    ⟨j,mem_univ _,mul_pos (hr j) hj⟩

end Roof
end PMix.Reversal
