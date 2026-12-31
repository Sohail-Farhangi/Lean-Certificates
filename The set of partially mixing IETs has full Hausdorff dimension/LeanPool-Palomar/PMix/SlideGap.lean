module

public import PMix.SlideTile

/-! # A common lower bound on every transition forces contraction -/
@[expose] public section
noncomputable section
namespace PMix.Slicing
open Finset

variable {ι : Type*} [Fintype ι] {p q z : ι → ℝ} {b ε : ℝ}

def Gap (p q : ι → ℝ) (b : ℝ) : Prop :=
  ∀ S : Finset ι, (∑ i ∈ S, p i) - (∑ i ∈ S, q i) ≤ b

theorem Gap.contract (h : Gap p q b) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (he : ε ≤ 1) (hz : ∀ i, ε ≤ z i) (hu : ∀ i, z i ≤ 1) :
    (∑ i, z i * p i) - (∑ i, z i * q i) ≤ (1-ε) * b := by
  classical
  let S := univ.filter fun i ↦ q i ≤ p i
  have ht := mul_le_mul_of_nonneg_left (h S) (sub_nonneg.mpr he)
  rw [← sum_sub_distrib,mul_sum] at ht
  apply le_trans _ ht
  unfold S
  rw [sum_filter,← sum_sub_distrib]
  have hzero : ∑ i, ε * (p i-q i) = 0 := by
    rw [← mul_sum,sum_sub_distrib,hp,hq,sub_self,mul_zero]
  conv_lhs => rw [← sub_zero (∑ i, (z i * p i - z i * q i)),← hzero,← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  split
  next hle => nlinarith only [mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr hle)]
  next hlt => nlinarith only [mul_nonneg (sub_nonneg.mpr (hz i)) (sub_nonneg.mpr (le_of_not_ge hlt))]

end PMix.Slicing
