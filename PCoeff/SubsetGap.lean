module

public import PCoeff.Fraction

/-! # Uniform distortion of an unnormalized finite slice -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Rare
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
  {f g : Z → ℝ} {b a : ℝ} {V : Set Z}


theorem gap_subset (hf : Integrable f ν) (hg : Integrable g ν)
    (hb : 0 ≤ b) (h : ∀ᵐ z ∂ν, |f z-g z| ≤ b) (V : Set Z) :
    |(∫ z in V, f z ∂ν) - ∫ z in V, g z ∂ν| ≤ b * ν.real Set.univ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hf.integrableOn.sub hg.integrableOn).abs
    (integrable_const b) (ae_restrict_of_ae h)).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hb

theorem mass_floor (hf : Integrable f ν) (h : ∀ᵐ z ∂ν, 1 ≤ f z) :
    ν.real Set.univ ≤ ∫ z, f z ∂ν := by
  have he := integral_mono_ae (integrable_const (1:ℝ)) hf h
  simpa only [integral_const,smul_eq_mul,mul_one] using he

end Sector
end PMix.Fixed
