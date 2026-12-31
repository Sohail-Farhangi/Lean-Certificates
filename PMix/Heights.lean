module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Comparing projective and archimedean heights in Section 3 -/
@[expose] public section
noncomputable section
open NumberField Height
namespace PMix.Arithmetic

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def arch (x : Fin n → K) : ℝ :=
  ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult

def enlarged (x : Fin n → K) : ℝ :=
  ∏ v : InfinitePlace K, (max 1 (⨆ i, v (x i))) ^ v.mult

theorem finite_le (v : FinitePlace K) (x : 𝓞 K) : v (x : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal x

theorem finite_product_le [NeZero n] (x : Fin n → K)
    (hi : ∀ i, IsIntegral ℤ (x i)) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ 1 := by
  suffices h : (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1) (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) from h.2
  apply finprod_induction (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1) ⟨zero_le_one, le_rfl⟩
  · intro a b ha hb
    exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  · intro v
    exact ⟨Real.iSup_nonneg_of_nonnegHomClass .., ciSup_le fun i ↦
      finite_le v (⟨x i, hi i⟩ : 𝓞 K)⟩

theorem height_le_arch [NeZero n] {x : Fin n → K} (hx : x ≠ 0)
    (hi : ∀ i, IsIntegral ℤ (x i)) : mulHeight x ≤ arch x := by
  rw [NumberField.mulHeight_eq hx]
  exact mul_le_of_le_one_right
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass ..) _)
    (finite_product_le x hi)

theorem arch_le_enlarged (x : Fin n → K) : arch x ≤ enlarged x := by
  refine Finset.prod_le_prod₀
    (fun _ _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass ..) _) (fun _ _ ↦ ?_)
  exact pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass ..) (le_max_right _ _) _

end PMix.Arithmetic
