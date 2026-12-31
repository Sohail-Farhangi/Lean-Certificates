module

public import PCoeff.GoodCenters

/-! # Extending discrete-scale bounds to arbitrary balls -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Correlation
open Real Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {d t C r : ℝ}


theorem choose_level {N : ℕ} (ht : 0 ≤ t) (hr : 0 < r)
    (h : r < exp (-(N:ℝ))/2) :
    ∃ n ≥ N, 2*r ≤ exp (-(n:ℝ)) ∧ exp (-t*n) ≤ exp (t*(1+log 2))*r^t := by
  have h₂ : 0 < 2*r := by positivity
  have hN : (N:ℝ) ≤ -log (2*r) := by
    have h₀ := (Real.log_lt_iff_lt_exp h₂).mpr (show 2*r < exp (-(N:ℝ)) by linarith)
    linarith
  let n := ⌊-log (2*r)⌋₊
  have h₁ : (n:ℝ) ≤ -log (2*r) := Nat.floor_le ((Nat.cast_nonneg N).trans hN)
  refine ⟨n,Nat.le_floor hN,(Real.log_le_iff_le_exp h₂).mp (by linarith),?_⟩
  rw [Real.rpow_def_of_pos hr,← exp_add,exp_le_exp]
  have hF : -log (2*r) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [log_mul (by norm_num) hr.ne'] at hF
  linarith only [mul_le_mul_of_nonneg_left hF.le ht]

omit [SecondCountableTopology E] in
theorem good_ball (μ : Measure E) [IsProbabilityMeasure μ] (N : ℕ) (ht : 0 ≤ t)
    (x : E) (hr : 0 < r) (h : r < exp (-(N:ℝ))/2) :
    μ.restrict (good μ t N) (ball x r) ≤ ENNReal.ofReal (exp (t*(1+log 2))*r^t) := by
  rw [Measure.restrict_apply measurableSet_ball]
  rcases (ball x r ∩ good μ t N).eq_empty_or_nonempty with h0|⟨y,hy,hy'⟩
  · rw [h0,measure_empty]
    exact bot_le
  obtain ⟨n,hn,hn',hn''⟩ := choose_level ht hr h
  refine le_trans (measure_mono ?_) ((hy' n hn).trans (ENNReal.ofReal_le_ofReal hn''))
  intro z hz
  apply mem_ball.mpr
  have h₀ := mem_ball.mp hz.1
  have h₁ := mem_ball.mp hy
  linarith only [h₀,h₁,dist_triangle z x y, dist_comm x y,hn']

end Correlation

end PMix.Fixed
