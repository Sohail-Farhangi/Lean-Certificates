module

public import PCoeff.Ratio

/-! # Uniform inverse-power estimate on a compact return section -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare


theorem pow_diff {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (k : ℕ) :
    |a^k - b^k| ≤ k*|a-b| := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    rw [show a^n*a-b^n*b = (a^n-b^n)*a + b^n*(a-b) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha.2).trans ih
    rw [abs_mul,abs_of_nonneg (pow_nonneg hb.1 n)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hb.1 hb.2)

theorem kernel_gap {a b m e : ℝ} (hm : 0 < m) (ha : a ∈ Icc m 1)
    (hb : b ∈ Icc m 1) (k : ℕ) (h : |a-b| ≤ e) :
    |(a^k)⁻¹-(b^k)⁻¹| ≤ k*e/(m^k*m^k) := by
  have ha' := pow_pos (hm.trans_le ha.1) k
  have hb' := pow_pos (hm.trans_le hb.1) k
  have hh := pow_pos hm k
  rw [inv_sub_inv ha'.ne' hb'.ne',abs_div,abs_sub_comm,
    abs_of_pos (mul_pos ha' hb')]
  refine div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h)) ?_
    (mul_pos hh hh)
    (mul_le_mul (pow_le_pow_left₀ hm.le ha.1 _) (pow_le_pow_left₀ hm.le hb.1 _) hh.le ha'.le)
  exact (pow_diff ⟨hm.le.trans ha.1,ha.2⟩ ⟨hm.le.trans hb.1,hb.2⟩ k).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

end Rare
end PMix.Fixed
