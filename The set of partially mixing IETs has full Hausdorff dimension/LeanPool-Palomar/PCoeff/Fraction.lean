module

public import PCoeff.Ratio
public import PCoeff.MemoryTest

/-! # Oscillation of conditional probabilities from the pairing density -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
variable {m e : ℝ} {f g : Y → ℝ}

def fraction (ν : Measure Y) (f : Y → ℝ) (A : Set Y) :=
  (∫ y in A, f y ∂ν) / (∫ y, f y ∂ν)

theorem weight_gap (hf : Integrable f ν) (hg : Integrable g ν)
    (he : 0 ≤ e) (h : ∀ y, |f y - g y| ≤ e) (A : Set Y) :
    |(∫ y in A, f y ∂ν) - ∫ y in A, g y ∂ν| ≤ e := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hf.integrableOn.sub hg.integrableOn).abs
    (integrable_const e) h).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left he (real_one ν A)

theorem floor_integral (hf : Integrable f ν) (h : ∀ y, m ≤ f y) :
    m ≤ ∫ y, f y ∂ν := by
  have he := integral_mono (integrable_const m) hf h
  simpa using he

theorem fraction_gap (hm : 0 < m) (hf : Integrable f ν) (hg : Integrable g ν)
    (hl : ∀ y, m ≤ f y) (hr : ∀ y, m ≤ g y)
    (he : 0 ≤ e) (h : ∀ y, |f y - g y| ≤ e) (A : Set Y) :
    |fraction ν f A - fraction ν g A| ≤ 2*e/m := by
  have h0 : ∀ y, 0 ≤ g y := fun y ↦ hm.le.trans (hr y)
  exact ratio_error hm (floor_integral hf hl) (floor_integral hg hr)
    (integral_nonneg h0) (setIntegral_le_integral hg (Eventually.of_forall h0))
    (weight_gap hf hg he h A) (by simpa using weight_gap hf hg he h univ)

end Rare
end PMix.Fixed
