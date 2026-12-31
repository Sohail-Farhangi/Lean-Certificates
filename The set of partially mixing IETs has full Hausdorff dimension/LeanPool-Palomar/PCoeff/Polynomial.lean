module

public import PCoeff.CorrelationDim

/-! # Polynomial overhead in correlation estimates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Correlation
open Real Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {d t C r : ℝ}


omit [SecondCountableTopology E] [BorelSpace E] in
theorem rate_eventual (K : ℝ) (hd : 0 ≤ d)
    (h : ∀ᶠ n : ℕ in atTop, collisions μ (exp (-(n:ℝ))) ≤ K * exp (-d*n)) :
    rate μ d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max K (exp (d*N)),(exp_pos _).trans_le (le_max_right _ _),fun n ↦ ?_⟩
  rcases le_total N n with hn|hn
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  rw [← exp_add]
  have hm : (n:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ := Real.one_le_exp_iff.mpr (show 0 ≤ d*N + -d*n by
    linarith only [mul_le_mul_of_nonneg_left hm hd])
  apply le_trans _ h₁
  unfold collisions Measure.real
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (subset_univ _))).trans_eq (by rw [measure_univ,ENNReal.toReal_one])

theorem poly_dimension (hs : 0 < μ s) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ᶠ n : ℕ in atTop,
      collisions μ (exp (-(n:ℝ))) ≤ K * n * exp (-d*n)) :
    ENNReal.ofReal d ≤ dimH s := by
  refine dimension hs fun t ht ht0 ↦ rate_eventual (K/(d-t)) ht0.le ?_
  filter_upwards [h] with n hn
  have h0 := sub_pos.mpr ht
  have hh : (d-t)*n ≤ exp ((d-t)*n) := by linarith [Real.add_one_le_exp ((d-t)*n)]
  refine hn.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' h0).mpr hh) hK) (exp_pos _).le).trans_eq ?_)
  rw [mul_div_assoc',div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  rw [mul_assoc,← exp_add]
  ring_nf

end Correlation

end PMix.Fixed
