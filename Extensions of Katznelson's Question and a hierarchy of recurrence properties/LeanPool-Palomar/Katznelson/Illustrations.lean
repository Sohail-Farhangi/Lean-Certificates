module
public import Katznelson.Interpolate

/-! The numerical choices illustrated in Sections 12 and C. They are not needed in the alternative proofs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- The index in the paragraph on the W and C states in Section 18.
The integer positions in the paper start at 1. -/
theorem frontier_index {i k : ℕ} (h : i ≤ k) :
    0 < k-i+1 ∧ i+(k-i+1)-1 = k ∧
      ∀ u : ℕ, 0 < u → i+u-1 = k → u = k-i+1 := by
  refine ⟨by omega, by omega, ?_⟩
  intro u hu he
  omega

/-- The example of how large one can choose R in the argument
preceding the rarity estimates in Appendix C. -/
theorem probe_number {l S : ℝ} (hl : 0 < l) (hs : 0 < S) (d R₀ : ℕ) :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      10*((d:ℝ)+1)+15 < l/(8*S)*((R:ℝ)/5 - 3*((R₀:ℝ)+1)) := by
  have hp : 0 < l/(8*S) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (5*((10*((d:ℝ)+1)+15)/(l/(8*S)) + 3*((R₀:ℝ)+1)))
  refine ⟨N,fun R hR => ?_⟩
  rw [← div_lt_iff₀' hp]
  have hn : (N:ℝ) ≤ R := by exact_mod_cast hR
  linarith

/-- The local-lemma condition once the bad-event and dependency
bounds have been established. Here x stands for N^L. -/
theorem symmetric_bound {x : ℝ} (h : 1 ≤ x) (hl : 2 * Real.exp 1 < x) :
    Real.exp 1 * (x^15)⁻¹ * (1 + x^12) < 1 := by
  have hp : 0 < x := by linarith
  have h₁ : 1 ≤ x^12 := one_le_pow₀ h
  have h₂ : x ≤ x^3 := by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ (3:ℕ))
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul,
    show x^15 = x^3*x^12 by ring]
  calc
    _ ≤ 2 * Real.exp 1 * x^12 := by nlinarith [Real.exp_pos (1:ℝ)]
    _ < _ := mul_lt_mul_of_pos_right (hl.trans_le h₂) (by positivity)

end Katznelson.Paper
end
