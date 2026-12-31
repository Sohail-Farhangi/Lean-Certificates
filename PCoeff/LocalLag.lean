module

public import PCoeff.LocalCollapse

/-! # Choosing the length of the preparation interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace LocalTest

theorem lag {B c η : ℝ} (hb : 1 ≤ B) (hc : 0 < c) (hl : c < 1)
    (he : 0 < η) {K : ℝ} (hk : 0 ≤ K) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, l+1 = r*n →
      B^n * (c^l * K) ≤ η := by
  have hp := zero_lt_one.trans_le hb
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hl).eventually
    (gt_mem_nhds (inv_pos.mpr hp))).exists
  have hh : B*c^r < 1 := by
    rw [← lt_inv_mul_iff₀ hp, mul_one]
    exact hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hh).mul_const K
  rw [zero_mul] at ht
  refine ⟨r+1,by omega,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn hn' l he'
  rw [Nat.succ_mul] at he'
  apply le_trans _ hn.le
  rw [mul_pow,← pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hl.le (by omega)) hk) (by positivity)

end PMix.Fixed.LocalTest
