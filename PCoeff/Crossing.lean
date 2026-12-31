module

public import PCoeff.Steps

/-! # An observation time producing a strict inequality -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare


open Real
variable {A D κ t χ : ℝ}

theorem large_time (hA : 0 < A) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ 1 < A * exp (D*B) := by
  refine ⟨(|log A|+1)/D,by positivity,?_⟩
  rw [mul_div_cancel₀ _ hD.ne',← exp_log hA,log_exp,← exp_add,one_lt_exp_iff]
  linarith [neg_le_abs (log A)]

theorem small_time (hA : 0 < A) (hD : D < 0) :
    ∃ B : ℝ, 0 < B ∧ A * exp (D*B) < 1 := by
  have hD' := neg_pos.mpr hD
  refine ⟨(|log A|+1)/(-D),by positivity,?_⟩
  rw [← exp_log hA,log_exp,← exp_add,exp_lt_one_iff]
  have h := mul_div_cancel₀ (|log A|+1) hD'.ne'
  linarith only [h, le_abs_self (log A)]

theorem excess (ht : 0 < t) (hk : 2*t*χ < κ) :
    ∃ c : ℝ, χ < c ∧ 2*t*c - κ < 0 := by
  have hp : 0 < 2*t := by positivity
  obtain ⟨c,hc,hc'⟩ := exists_between ((lt_div_iff₀' hp).mpr hk)
  exact ⟨c,hc,sub_neg.mpr ((lt_div_iff₀' hp).mp hc')⟩

theorem deficit (ht : 0 < t) (hk : κ < 2*t*χ) :
    ∃ c : ℝ, c < χ ∧ 0 < 2*t*c - κ := by
  have hp : 0 < 2*t := by positivity
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_iff₀' hp).mpr hk)
  exact ⟨c,hc',sub_pos.mpr ((div_lt_iff₀' hp).mp hc)⟩

end Rare
end PMix.Fixed
