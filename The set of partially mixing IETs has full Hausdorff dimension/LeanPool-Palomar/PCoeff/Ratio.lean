module

public import PCoeff.Gauge

/-! # Sensitivity of a normalized positive density -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

theorem ratio_error {a b c d e m : ℝ}
    (hm : 0 < m) (hmb : m ≤ b) (hmd : m ≤ d)
    (hc : 0 ≤ c) (hc' : c ≤ d)
    (ha : |a-c| ≤ e) (hb : |b-d| ≤ e) :
    |a/b-c/d| ≤ 2*e/m := by
  have hd := hm.trans_le hmd
  have h₁ : |c/d| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hc hd.le)]
    exact (div_le_one hd).mpr hc'
  have h₂ : |c/d*(b-d)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans hb
  have h₃ : |(a/b-c/d)*b| ≤ 2*e := by
    rw [sub_mul,div_mul_cancel₀ _ (hm.trans_le hmb).ne',
      show a-c/d*b = (a-c)-c/d*(b-d) by rw [mul_sub,div_mul_cancel₀ _ hd.ne']; ring,
      two_mul]
    exact (abs_sub _ _).trans (add_le_add ha h₂)
  rw [abs_mul,abs_of_pos (hm.trans_le hmb)] at h₃
  exact (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left hmb (abs_nonneg _)).trans h₃)

end Rare
end PMix.Fixed
