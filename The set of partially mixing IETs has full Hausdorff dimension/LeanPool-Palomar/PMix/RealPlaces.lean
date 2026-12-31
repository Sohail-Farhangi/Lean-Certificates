module

public import PMix.ArchSubspace
public import PMix.IntegralTrace
public import PMix.Separated

/-! # Totally real embeddings and the elementary one-coordinate case -/
@[expose] public section
noncomputable section
open NumberField Height Finset Filter PMix.Rounding
namespace PMix.Arithmetic

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def realPlace (w : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)

omit [NumberField K] in
theorem place_eq_abs (w : InfinitePlace K) (x : K) : w x = |realPlace w x| := by
  rw [← Real.norm_eq_abs]
  exact (InfinitePlace.norm_embedding_of_isReal _ _).symm

theorem arch_integral_one_le {z : K} (hz : z ≠ 0) (hi : IsIntegral ℤ z) :
    1 ≤ ∏ w : InfinitePlace K, w z := by
  let x : Fin 1 → K := fun _ ↦ z
  have hx : x ≠ 0 := fun he ↦ hz (congrFun he 0)
  simpa [arch, x, IsTotallyReal.mult_eq] using
    (one_le_mulHeight x).trans (height_le_arch hx (fun _ ↦ hi))

theorem arch_unit {z : K} (hz : z ≠ 0) (hi : IsIntegral ℤ z)
    (hj : IsIntegral ℤ z⁻¹) : ∏ w : InfinitePlace K, w z = 1 := by
  have hm := arch_integral_one_le hz hi
  have h := arch_integral_one_le (inv_ne_zero hz) hj
  simp only [map_inv₀, Finset.prod_inv_distrib] at h
  exact le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le hm)).mp h) hm

theorem enlarged_eq {n : ℕ} (x : Fin n → K) :
    enlarged x = ∏ w : InfinitePlace K, max 1 (⨆ i, |realPlace w (x i)|) := by
  simp only [enlarged, IsTotallyReal.mult_eq, pow_one, place_eq_abs]

theorem enlarged_ge_one {n : ℕ} (x : Fin n → K) : 1 ≤ enlarged x := by
  rw [enlarged_eq]
  exact Finset.one_le_prod₀ (fun _ _ ↦ le_max_left _ _)

end PMix.Arithmetic
