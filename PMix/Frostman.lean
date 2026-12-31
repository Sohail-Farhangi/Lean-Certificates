module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # From uniform ball estimates to dimension

We allow a positive multiplicative constant, a bound valid only below a
fixed radius, and an arbitrary set of positive outer mass. The second
result absorbs the loss at the first integer depth finer than a given
scale as in §6.4.
-/

@[expose] public section

open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology
open scoped ENNReal

namespace PMix

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {s : Set E} {C r₀ d : ℝ}

/-- A mass distribution lower bound. The limiting argument from above also
handles sets of zero diameter, so no separate atomlessness input is needed. -/
theorem dimH_of_ball_bound (hs : 0 < μ s) (hC : 0 < C) (hr₀ : 0 < r₀)
    (h : ∀ x : E, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (ball x r) ≤ ENNReal.ofReal (C * r ^ d)) :
    ENNReal.ofReal d ≤ dimH s := by
  rcases le_or_gt 0 d with hd | hd
  swap
  · rw [ENNReal.ofReal_of_nonpos hd.le]
    exact bot_le
  let c := ENNReal.ofReal C
  have hc : 0 < c := ENNReal.ofReal_pos.mpr hC
  have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hdom : c⁻¹ • μ ≤ μH[d] := by
    have hhalf : 0 < r₀ / 2 := half_pos hr₀
    refine le_hausdorffMeasure _ _ _ (ENNReal.ofReal_pos.mpr hhalf) ?_
    intro t ht
    rcases t.eq_empty_or_nonempty with hzero | ⟨x, hx⟩
    · rw [hzero, measure_empty]
      exact bot_le
    have ht' : ediam t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
    have ht₀ : diam t < r₀ :=
      (ENNReal.toReal_le_of_le_ofReal hhalf.le ht).trans_lt (half_lt_self hr₀)
    have hμ : μ t ≤ ENNReal.ofReal (C * diam t ^ d) := by
      have hcont : Continuous fun r : ℝ => ENNReal.ofReal (C * r ^ d) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hd))
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (hcont.continuousWithinAt (x := diam t) (s := Ioi (diam t))) ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀] with r hr
      have hsub : t ⊆ ball x r := fun _ hy =>
        (dist_le_diam_of_mem' ht' hy hx).trans_lt hr.1
      exact (measure_mono hsub).trans (h x r (diam_nonneg.trans_lt hr.1) hr.2)
    rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg diam_nonneg hd,
      diam, ENNReal.ofReal_toReal ht'] at hμ
    rw [Measure.smul_apply, smul_eq_mul]
    exact (mul_le_mul_right hμ c⁻¹).trans_eq (ENNReal.inv_mul_cancel_left hc.ne' hc')
  rw [ENNReal.ofReal_eq_coe_nnreal hd]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  have hpos : 0 < (c⁻¹ • μ) s := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hc') hs.ne'
  exact (hpos.trans_le (hdom s)).ne'

/-- The mass estimate at depth `⌈log (M/r)/a⌉` costs `b/a` in the exponent.
Here `a` is the lower rate of contraction and `b` is the penalty per step. -/
theorem dimH_of_exponential_ball_bound {M a b : ℝ}
    (hs : 0 < μ s) (hC : 0 < C) (hr₀ : 0 < r₀) (hM : 0 < M) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x : E, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (ball x r) ≤ ENNReal.ofReal
        (C * r ^ d * Real.exp (b * ↑⌈Real.log (M / r) / a⌉₊))) :
    ENNReal.ofReal (d - b / a) ≤ dimH s := by
  refine dimH_of_ball_bound hs (mul_pos hC (Real.exp_pos (b * (Real.log M / a + 1))))
    (lt_min hr₀ hM) ?_
  intro x r hr hr'
  refine (h x r hr (lt_min_iff.mp hr').1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog : 0 ≤ Real.log (M / r) / a :=
    div_nonneg (Real.log_nonneg ((one_le_div hr).mpr (lt_min_iff.mp hr').2.le)) ha.le
  have hceil := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hlog).le hb
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hceil)
    (mul_nonneg hC.le (Real.rpow_nonneg hr.le d))).trans_eq ?_
  rw [Real.log_div hM.ne' hr.ne', Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr,
    mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end PMix
