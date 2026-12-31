module

public import PMix.PeriodHeight
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Uniform set bounds for a translated density -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}

theorem uniform_set (f g : X →₁[m] ℝ) (s : Set X) :
    |(∫ x in s, f x ∂m) - (∫ x in s, g x ∂m)| ≤ dist f g := by
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  rw [← integral_sub hf.integrableOn hg.integrableOn,← Real.norm_eq_abs,L1.dist_eq_integral_dist]
  simp_rw [dist_eq_norm]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.sub hg).norm)

variable [IsFiniteMeasure ν]

def density (ν m : Measure X) [IsFiniteMeasure ν] : X →₁[m] ℝ :=
  (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := m)).toL1 _

theorem density_set [SigmaFinite m] (h : ν ≪ m) (s : Set X) :
    ∫ x in s, density ν m x ∂m = ν.real s := by
  rw [← Measure.setIntegral_toReal_rnDeriv h s]
  exact integral_congr_ae (ae_restrict_of_ae
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := m)).coeFn_toL1)

end PMix.Variation
