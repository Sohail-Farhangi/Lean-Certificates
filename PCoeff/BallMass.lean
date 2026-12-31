module

public import PMix.Frostman
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # From close pairs to a uniform mass distribution -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Correlation
open Real Metric
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {d t C r : ℝ}


def near (E : Type*) [MetricSpace E] (r : ℝ) := {p : E × E | dist p.2 p.1 < r}

def collisions (μ : Measure E) (r : ℝ) : ℝ := (μ.prod μ).real (near E r)

omit [IsProbabilityMeasure μ] in
theorem near_meas (r : ℝ) : MeasurableSet (near E r) :=
  measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const

theorem measurable_ballmass (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable (fun x ↦ μ (ball x r)) :=
  measurable_measure_prodMk_left (near_meas r)

def fat (μ : Measure E) (r c : ℝ) : Set E :=
  {x | ENNReal.ofReal c ≤ μ (ball x r)}

theorem fat_bound (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (hc : 0 < C) :
    μ (fat μ r C) ≤ ENNReal.ofReal (collisions μ r / C) := by
  have h := mul_meas_ge_le_lintegral (μ := μ) (measurable_ballmass μ r) (ENNReal.ofReal C)
  have h₁ : ENNReal.ofReal C * μ (fat μ r C) ≤ (μ.prod μ) (near E r) := by
    rw [Measure.prod_apply (near_meas r)]
    exact h
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (fat μ r C))]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀' hc).mpr
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h₁
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] at ht
  exact ht

end Correlation

end PMix.Fixed
