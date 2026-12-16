module
public import Katznelson.BiasMoment

/-! Finite Markov bound stated over natural numbers so all later size comparisons are exact. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G]

theorem outliers {ψ : Dual G} (hp : ψ ≠ 0) (k t : ℕ) (ht : 0 < t)
    (A : Finset (I → G)) (bad : ∀ z ∈ A, 1/(t:ℝ) ≤ ‖eigen z ψ‖) :
    A.card * (Fintype.card I)^k ≤ (t*k)^(2*k) * Fintype.card (I → G) := by
  have hl : (A.card:ℝ)*(Fintype.card I:ℝ)^(2*k) ≤
      (t:ℝ)^(2*k)* ∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ z ∈ A, (t:ℝ)^(2*k) * ‖∑ i, ψ (z i)‖^(2*k))
    · apply sum_le_sum
      intro z hz
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hu := bad z hz
      rw [eigen,mean,norm_div,Complex.norm_natCast,div_le_div_iff₀ (by positivity)
        (by positivity),one_mul,mul_comm] at hu
      exact hu
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have hb := hl.trans (mul_le_mul_of_nonneg_left (moments hp k) (by positivity))
  have hn : A.card * (Fintype.card I)^(2*k) ≤
      t^(2*k)*(((Fintype.card I)^k * k^(2*k)) * Fintype.card (I → G)) := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card I)^k by positivity)
  rw [mul_pow]
  rw [show 2*k = k+k by omega,pow_add] at hn
  convert hn using 1 <;> ring

end Katznelson.Channels
end
