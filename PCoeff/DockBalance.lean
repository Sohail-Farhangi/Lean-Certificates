module

public import PCoeff.BulkScale

/-! # Polynomial truncation and the scale of the dimension drop -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Dock

theorem small_sqrt_log :
    Tendsto (fun u : ℝ ↦ Real.sqrt u * Real.log (1/u)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).neg
  rw [neg_zero] at h
  refine h.congr fun u ↦ ?_
  rw [Real.sqrt_eq_rpow,one_div u,Real.log_inv]
  ring

theorem small_combination (T B : ℝ) :
    Tendsto (fun u : ℝ ↦ T*(Real.sqrt u * Real.log (1/u)) + u^2 * B)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  simpa using (small_sqrt_log.const_mul T).add ((h.pow 2).mul_const B)

theorem balance {k : ℕ} (hk : 2 ≤ k) (T B : ℝ) {u : ℝ} (hu : 0 < u) :
    (Real.sqrt u)⁻¹ * (T * scale k u) + (Real.sqrt u)^(2*k) * B =
      u^(k-2) * (T*(Real.sqrt u * Real.log (1/u)) + u^2 * B) := by
  have hs := Real.sqrt_pos_of_pos hu
  rw [scale,show k-1 = k-2+1 by omega,pow_succ,pow_mul,Real.sq_sqrt hu.le,
    show u^k = u^(k-2)*u^2 by rw [← pow_add,Nat.sub_add_cancel hk]]
  field_simp
  linear_combination -T * Real.log (1/u) * (Real.sq_sqrt hu.le)

end Dock
end PMix.Fixed
