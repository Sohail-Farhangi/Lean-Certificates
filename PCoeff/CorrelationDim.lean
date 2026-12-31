module

public import PCoeff.AllRadii

/-! # Hausdorff dimension from exponential correlation bounds -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Correlation
open Real Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {d t C r : ℝ}


theorem dimension (hs : 0 < μ s) (h : ∀ t : ℝ, t < d → 0 < t → rate μ t) :
    ENNReal.ofReal d ≤ dimH s := by
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousWithinAt
    (x := d) (s := Iio d)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < d at ht
  rcases le_or_gt t 0 with ht0|ht0
  · rw [ENNReal.ofReal_of_nonpos ht0]
    exact bot_le
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  obtain ⟨N,hN⟩ := good_mass (h u hu' (ht0.trans hu)) hu hs
  exact PMix.dimH_of_ball_bound (hN.trans_le (Measure.le_restrict_apply _ _))
    (exp_pos _) (half_pos (exp_pos (-(N:ℝ)))) (fun x r ↦ good_ball μ N ht0.le x)

theorem dimension_of_rate (hs : 0 < μ s) (h : rate μ d) :
    ENNReal.ofReal d ≤ dimH s := by
  obtain ⟨C,hC,h⟩ := h
  refine dimension hs (fun t ht _ ↦ ⟨C,hC,fun n ↦ (h n).trans ?_⟩)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ht.le) (Nat.cast_nonneg n))) hC.le

end Correlation

end PMix.Fixed
