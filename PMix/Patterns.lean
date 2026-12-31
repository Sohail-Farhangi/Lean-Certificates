module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Sparse bad-checkpoint patterns in §5
A weighted powerset bound avoids any rounding convention in the
binomial entropy estimate. No independence between failures is used. -/
@[expose] public section
noncomputable section
open Finset Real
namespace PMix.Window

def patterns (c : ℝ) (n : ℕ) :=
  (range n).powerset.filter (fun J ↦ (J.card : ℝ) ≤ c * n)

theorem partition (n : ℕ) (z : ℝ) :
    ∑ J ∈ (range n).powerset, z^J.card = (1+z)^n := by
  simpa using (prod_one_add (range n) (f := fun _ ↦ z)).symm

theorem count_le {z : ℝ} (hz : 0 < z) (hz₁ : z < 1) (c : ℝ) (n : ℕ) :
    ((patterns c n).card : ℝ) ≤ exp ((z - c*log z)*n) := by
  have h₁ : ∑ J ∈ patterns c n, z^J.card ≤ (1+z)^n := by
    rw [← partition]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
  have h₂ : ((patterns c n).card : ℝ) * exp (c*n * log z) ≤ (1+z)^n := by
    refine le_trans ?_ h₁
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro J hJ
    rw [← exp_log hz, ← exp_nat_mul,log_exp,exp_le_exp]
    exact mul_le_mul_of_nonpos_right (mem_filter.mp hJ).2 (log_neg hz hz₁).le
  have h₃ : (1+z)^n ≤ exp (z*n) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp z]) _
  have h₄ := (le_div_iff₀ (exp_pos _)).mpr (h₂.trans h₃)
  rw [← exp_sub,show z*n-c*n*log z = (z-c*log z)*n by ring] at h₄
  exact h₄

theorem rare_patterns {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ n : ℕ, ∀ F : Finset ℕ → ℝ, ∀ K : ℝ, 0 ≤ K →
      (∀ J ∈ patterns c n, F J ≤ K * exp ((-q+C*c)*n)) →
      ∑ J ∈ patterns c n, F J ≤ K * exp (-(q/2)*n) := by
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min zero_lt_one
    (show 0 < q/4 by positivity))
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz'
  have hd : 0 < C - log z := sub_pos.mpr ((log_neg hz hz₁).trans_le hC)
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (show (0:ℝ) < 1/2 by norm_num)
    (div_pos (show 0 < q/4 by positivity) hd))
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hc'
  refine ⟨c,hc,hc₁,?_⟩
  intro n F K hK hF
  have h := sum_le_sum hF
  rw [sum_const,nsmul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (count_le hz hz₁ c n) (by positivity)).trans ?_)
  rw [mul_left_comm,← exp_add,← add_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith [(lt_div_iff₀ hd).mp hc₂]) (Nat.cast_nonneg _)

end PMix.Window
